-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.HT.TestPts.exists_unit_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:26:34.834178+00:00
-- url     : https://prove2.me/submissions/7996f1eb-d254-4f89-b622-fcf14483dc3e

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_1d.hex_60.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HTChartExists
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_ff.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateConstantDividesPSqStatement
import Definitions.hex_9c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompleteIntegersPropertiesStatement
import Definitions.hex_49.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateChartAdicStatement
import Definitions.hex_a9.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IntegralPointCompleteValuedFieldStatement
import Definitions.hex_78.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TateIsoTorsionTowerStatement
import Definitions.hex_09.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionTowerWeilPairingStatement
import Definitions.hex_eb.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingBaseChangeStatement
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_bd.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelRankEqGeneric
import Definitions.hex_db.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChangeStatement
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveStatement
import Definitions.hex_df.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateChartIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_60.hex_c6.Thm_GlobalTheory_TorsionIntegral_exists_unit_of_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.TestPts
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    (u : (FractionRing O)ˣ) (m : ℕ) (hm : 0 < m) (h : u ^ m = 1) :
    ∃ w : Oˣ, algebraMap O (FractionRing O) w = u := by
  have hint : ∀ v : (FractionRing O)ˣ, v ^ m = 1 → ∃ x : O, algebraMap O (FractionRing O) x = (v : FractionRing O) := by
    intro v hv
    apply IsIntegrallyClosed.isIntegral_iff.1
    refine ⟨Polynomial.X ^ m - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hm.ne', ?_⟩
    simp [← Units.val_pow_eq_pow_val, hv]
  obtain ⟨a, ha⟩ := hint u h
  obtain ⟨b, hb⟩ := hint u⁻¹ (by rw [inv_pow, h, inv_one])
  have hab : a * b = 1 := IsFractionRing.injective O (FractionRing O)
    (by rw [map_mul, ha, hb, Units.mul_inv, map_one])
  exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩
