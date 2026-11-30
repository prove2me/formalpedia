-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeChar0.htOm_eq_omLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:19.485284+00:00
-- url     : https://prove2.me/submissions/2e2140a6-7077-470a-86f5-d72d352bf954

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_04.hex_dc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RegularUnitPoints
import Definitions.hex_5e.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimes
import Theorems.hex_65.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_HodgeChar0_weilIs_one_left
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_f5.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_htOm_le
import Theorems.hex_b9.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_mem_lat_iff
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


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
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeChar0
attribute [local instance] Over.cartesianMonoidalCategory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.HodgeChar0
theorem _root_.solution (M : LieModel G ξ E) {L : LB G.left} (hL : L.IsLB) (n : ℕ) (q : Cpt ξ)
    (hn : unitAt ξ q (n : Ω)) : M.htOm L n q = M.omLat q := by
  refine le_antisymm (M.htOm_le L n q) fun w hw => Submodule.subset_span ⟨1, one_pow n, hw, ⊤, 1, trivial, ?_, ?_⟩
  · intro k _ _ i xk g c h hx _ hW
    have hx1 : xk = 1 := by
      refine Over.OverMorphism.ext (hx.trans ?_)
      exact congrArg (fun f => f.left)
        (comp_one (M := G) (Over.homMk (spMap i) rfl : Over.mk (spMap i ≫ ξ) ⟶ Over.mk ξ))
    subst hx1
    have hc : unitOn c = 1 := weilIs_one_left hL hW
    have hc1 : c = 1 := by
      apply Units.ext
      have := congrArg Units.val hc
      apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).1
      simpa [unitOn] using this
    rw [hc1]
    simp [secVal]
  · intro e v he h
    have hr : w e ∈ regAt ξ q :=
      (show ∀ e ∈ M.lat q, w e ∈ regAt ξ q from hw) e ((M.mem_lat_iff q e).2 ⟨v, he⟩)
    refine ⟨(n : Ω)⁻¹ * w e, mul_mem hn.2.2 hr, ?_⟩
    rw [mul_inv_cancel_left₀ hn.1]
    simp [secVal]
end GlobalTheory.CompanionTheory.Ar.HodgeChar0
