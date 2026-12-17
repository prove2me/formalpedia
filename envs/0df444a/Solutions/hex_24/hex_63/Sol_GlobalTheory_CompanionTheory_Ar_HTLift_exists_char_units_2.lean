-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.HTLift.exists_char_units
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:34:41.127414+00:00
-- url     : https://prove2.me/submissions/dd056349-d33a-4637-9fe3-f1271f92d701

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_79.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalAffineChartExistsStatement
import Definitions.hex_ae.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateWeilOpenChartStatement
import Definitions.hex_c3.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateWeilUniqueStatement
import Definitions.hex_84.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingGeometricPointsStatement
import Definitions.hex_63.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsHodgeTateFunctionalStatement
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_0f.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateWeilLocal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HTLift
theorem _root_.solution {R Ω T : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field Ω]
    (κ : FractionRing R ≃+* Ω) [CommGroup T] {n : ℕ} (hn : 1 ≤ n) (c : T →* Ωˣ) (hc : ∀ t, c t ^ n = 1) :
    ∃ χ : T →* Rˣ, ∀ t, κ (algebraMap R (FractionRing R) (χ t : R)) = (c t : Ω) := by
  have hint : ∀ y : FractionRing R, y ^ n = 1 → ∃ a : R, algebraMap R (FractionRing R) a = y := by
    intro y hy
    apply IsIntegrallyClosed.isIntegral_iff.1
    refine ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 (by omega), ?_⟩
    simp [hy]
  have key : ∀ t, ∃ w : Rˣ, κ (algebraMap R (FractionRing R) (w : R)) = (c t : Ω) := by
    intro t
    have hx : (κ.symm (c t : Ω)) ^ n = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, hc t, Units.val_one, map_one]
    obtain ⟨a, ha⟩ := hint _ hx
    obtain ⟨b, hb⟩ := hint (κ.symm (c t : Ω))⁻¹ (by rw [inv_pow, hx, inv_one])
    have hx0 : κ.symm (c t : Ω) ≠ 0 := by
      intro h0; rw [h0, zero_pow (by omega)] at hx; exact zero_ne_one hx
    have hab : a * b = 1 := IsFractionRing.injective R (FractionRing R)
      (by rw [map_mul, ha, hb, mul_inv_cancel₀ hx0, map_one])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, by simp [ha]⟩
  choose χ hχ using key
  have hinj : ∀ w w' : Rˣ, κ (algebraMap R (FractionRing R) (w : R)) =
      κ (algebraMap R (FractionRing R) (w' : R)) → w = w' := by
    intro w w' h
    ext
    exact IsFractionRing.injective R (FractionRing R) (κ.injective h)
  refine ⟨{ toFun := χ
            map_one' := hinj _ _ (by rw [hχ]; simp)
            map_mul' := fun s t => hinj _ _ (by rw [hχ]; simp [hχ]) }, hχ⟩
