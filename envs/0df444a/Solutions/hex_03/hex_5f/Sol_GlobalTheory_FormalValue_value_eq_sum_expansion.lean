-- Prove2me | solution 1 for GlobalTheory.FormalValue.value_eq_sum_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:57:19.969478+00:00
-- url     : https://prove2.me/submissions/4fba2494-320c-40be-bf80-5a7d25caad6c

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_7c.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_WeightIndep
import Definitions.hex_06.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PGAppEqZeroIff
import Definitions.hex_aa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtOfSucc
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSub
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Theorems.hex_d9.hex_36.Thm_GlobalTheory_FormalValue_exists_cohCharts
import Theorems.hex_c8.hex_42.Thm_GlobalTheory_FormalValue_isTau_tau
import Theorems.hex_34.hex_7e.Thm_GlobalTheory_FormalValue_IsTau_unique
import Theorems.hex_32.hex_1d.Thm_GlobalTheory_FormalValue_tau_trans
import Theorems.hex_5b.hex_97.Thm_GlobalTheory_FormalValue_map_secVal_eq
import Theorems.hex_ff.hex_84.Thm_GlobalTheory_FormalValue_expansion_unique
import Theorems.hex_60.hex_42.Thm_GlobalTheory_ne_top_of_isHausdorff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalValue
namespace GlobalTheory.FormalValue
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} (hR : AdmBase R I)
    {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : Unif I D A G)
    {S : Type} [CommRing S] [Algebra R S] [IsLocalRing S] [IsAdicComplete (I.map (algebraMap R S)) S]
    (g : GtPt D.toPre (Over.mk (spMap (algebraMap R S)))) (x : Sp S ⟶ G.left)
    (hx : IsFormalPt U.toUnifPre (I.map (algebraMap R S)) g x) :
    (∀ jL jM, ⊤ ≤ x ⁻¹ᵁ U.LG.L.U jL → ⊤ ≤ basePt g ⁻¹ᵁ D.toPre.P.L.U jM →
      (∀ τ : S, IsTau U.toUnifPre (I.map (algebraMap R S)) x jL jM τ ↔
        τ = tau U.toUnifPre (I.map (algebraMap R S)) x jL jM) ∧
      (∀ jL' jM', ⊤ ≤ x ⁻¹ᵁ U.LG.L.U jL' → ⊤ ≤ basePt g ⁻¹ᵁ D.toPre.P.L.U jM' →
        (tau U.toUnifPre (I.map (algebraMap R S)) x jL jM).val * valR (basePt g) _ (D.toPre.P.L.g jM jM').val =
          valR x _ (U.LG.L.g jL jL').val * (tau U.toUnifPre (I.map (algebraMap R S)) x jL' jM').val) ∧
      ∀ α, ∃ jf jt, CohCharts g α jM jf jt) ∧
    ∀ (k : ℕ) (σ : H0 U.LG.L k) (f : ∀ α : D.toPre.X, D.toPre.SecB k α), (∀ e, U.ExpandsAt e k σ f) →
      (∀ e, ∃ F : Finset D.toPre.X,
        (∀ α ∉ F, ∀ jf, ⊤ ≤ basePt g ⁻¹ᵁ LB.wchart D.toPre.P.L (D.toPre.famφB α) jf →
          famVal g (f α) jf ∈ I.map (algebraMap R S) ^ (e + 1)) ∧
        ∀ (F' : Finset D.toPre.X) (jL : U.LG.L.ι) (jM : D.toPre.P.L.ι) (jf jt : D.toPre.X → Fin 4 → D.toPre.P.L.ι),
          F ⊆ F' → ⊤ ≤ x ⁻¹ᵁ U.LG.L.U jL → ⊤ ≤ basePt g ⁻¹ᵁ D.toPre.P.L.U jM →
          (∀ α ∈ F', CohCharts g α jM (jf α) (jt α)) →
          secVal U.toUnifPre σ x jL - (tau U.toUnifPre (I.map (algebraMap R S)) x jL jM).val ^ k *
            ∑ α ∈ F', famVal g (f α) (jf α) * coordVal g α (jt α) ∈ I.map (algebraMap R S) ^ (e + 1)) ∧
      ∀ f' : ∀ α : D.toPre.X, D.toPre.SecB k α, (∀ e, U.ExpandsAt e k σ f') → f = f' := by
  have := hR.1
  have := hR.2.2.2
  refine ⟨fun jL jM hL hM => ⟨fun τ => ⟨fun h => IsTau.unique hx h (isTau_tau hx hL hM),
    fun h => h ▸ isTau_tau hx hL hM⟩, fun jL' jM' hL' hM' => tau_trans hx hL hL' hM hM',
    exists_cohCharts g jM hM⟩, fun k σ f h => ⟨fun e => ?_, fun f' h' => expansion_unique U.toUnifPre h h'⟩⟩
  have := isLocalRing_quotient_pow (ne_top_of_isHausdorff (I.map (algebraMap R S))) e
  obtain ⟨F, hF⟩ := map_secVal_eq U.toUnifPre (h e)
  obtain ⟨h₀, h₁⟩ := hF S _ _ g x hx _ (Ideal.Quotient.mk (I.map (algebraMap R S) ^ (e + 1))) Ideal.mk_ker.ge
  exact ⟨F, fun α hα jf hj => Ideal.Quotient.eq_zero_iff_mem.1 (h₀ α hα jf hj),
    fun F' jL jM jf jt a b c d => Ideal.Quotient.eq.1 (h₁ F' jL jM jf jt a b c d)⟩
end GlobalTheory.FormalValue
