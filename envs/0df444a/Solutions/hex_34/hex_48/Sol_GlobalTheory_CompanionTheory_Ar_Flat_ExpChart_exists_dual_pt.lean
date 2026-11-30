-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.exists_dual_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:03:37.670087+00:00
-- url     : https://prove2.me/submissions/58b0b6c7-a9f2-4a82-b76f-188d541df9f3

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_cf.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationVanishingConstants
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_fa.hex_3a.Thm_GlobalTheory_HolHom_point_ext
import Theorems.hex_40.hex_39.Thm_GlobalTheory_HolHom_valR_spMap
import Theorems.hex_d1.hex_82.Thm_GlobalTheory_TangentOrigin_exists_evalPt_eq
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
open GlobalTheory.HolHom
variable {g : ℕ}
variable {X : Scheme.{0}} {x : Sp ℂ ⟶ X} {V : X.Opens} {ξ : Sp (J1 g) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
theorem _root_.solution (hV : IsAffineOpen V) (hx : ⊤ ≤ x ⁻¹ᵁ V) (D : Γ(X, V) →+ ℂ) (h1 : D 1 = 0)
    (hD : ∀ f f', D (f * f') = valAt' x V f * D f' + valAt' x V f' * D f) :
    ∃ y : Sp (DualNumber ℂ) ⟶ X, ⊤ ≤ y ⁻¹ᵁ V ∧ spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ y = x ∧
      ∀ f, valR y V f = TrivSqZeroExt.inl (valAt' x V f) + TrivSqZeroExt.inr (D f) := by
  have hv : ∀ f, valAt' x V f = GlobalTheory.TangentOrigin.evalPt x V hx f := GlobalTheory.TangentOrigin.valAt'_eq_evalPt x V hx
  let χ : Γ(X, V) →+* DualNumber ℂ :=
    { toFun := fun f => TrivSqZeroExt.inl (valAt' x V f) + TrivSqZeroExt.inr (D f)
      map_one' := by
        ext <;> simp [hv, h1]
      map_mul' := fun a b => by
        ext <;> simp [hD, hv, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]
        ring
      map_zero' := by
        ext <;> simp [hv]
      map_add' := fun a b => by
        ext <;> simp [hv] }
  obtain ⟨y, hy, he⟩ := GlobalTheory.TangentOrigin.exists_evalPt_eq hV χ
  have hval : ∀ f, valR y V f = TrivSqZeroExt.inl (valAt' x V f) + TrivSqZeroExt.inr (D f) := fun f =>
    (valR_eq y V hy f).trans (RingHom.congr_fun he f)
  refine ⟨y, hy, ?_, hval⟩
  have hin : ⊤ ≤ (spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ y) ⁻¹ᵁ V := fun p _ => hy (x := spMap _ p) trivial
  refine point_ext hV hin hx fun f => ?_
  rw [valR_spMap _ y V hy, hval]
  simp [valAt'_eq_valR]
end GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
