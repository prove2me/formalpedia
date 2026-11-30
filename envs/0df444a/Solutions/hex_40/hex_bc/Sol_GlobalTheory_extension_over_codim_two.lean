-- Prove2me | solution 1 for GlobalTheory.extension_over_codim_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:58:00.67317+00:00
-- url     : https://prove2.me/submissions/d790dd26-cdf6-43f8-b0f3-98ae4440a48e

import Mathlib
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueLbIsoPullEqOfCoheightLeOne
import Theorems.hex_51.hex_a7.Thm_GlobalTheory_bijective_app_of_coheight_le_one
import Theorems.hex_89.hex_2c.Thm_GlobalTheory_bijective_res_inf_of_coheight_le_one
import Theorems.hex_94.hex_32.Thm_GlobalTheory_bijective_lbSecPull
import Theorems.hex_54.hex_16.Thm_GlobalTheory_existsUnique_genPull_eq
import Theorems.hex_7b.hex_51.Thm_GlobalTheory_existsUnique_lbIsoPull_eq
import Theorems.hex_e3.hex_bc.Thm_GlobalTheory_existsUnique_secOn_of_coheight_le_one
import Theorems.hex_37.hex_7d.Thm_GlobalTheory_exists_sec_res_eq_iff
import Theorems.hex_a7.hex_11.Thm_GlobalTheory_lbSec_eq_of_res_eq
import Theorems.hex_5e.hex_0f.Thm_GlobalTheory_exists_lbSecPull_eq_iff
import Theorems.hex_48.hex_51.Thm_GlobalTheory_lbIso_pull_iff
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory
theorem _root_.solution (X : Scheme.{0}) [IsLocallyNoetherian X]
    (hX : Geo.Tor.IsNormalScheme X) :
    (∀ U : X.Opens, (∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ U) →
      (∀ V : X.Opens, Function.Bijective (resG X (inf_le_left : V ⊓ U ≤ V))) ∧
      (∀ (L : LB X) (r : (L.pull U.ι).Sec), ∃! t : L.Sec, lbSecPull L t U.ι = r) ∧
      (∀ (L : LB X) (V : X.Opens), ∀ s ∈ secOn L (V ⊓ U), ∃! t : ∀ i, Γ(X, V ⊓ L.U i),
        t ∈ secOn L V ∧ ∀ i, resG X (inf_le_inf_right _ inf_le_left) (t i) = s i) ∧
      (∀ (L : LB X) (r : (L.pull U.ι).Gen), r.IsGen →
        ∃! t : L.Gen, t.IsGen ∧ L.genPull t U.ι = r) ∧
      (∀ (L M : LB X) (w : LB.Iso (L.pull U.ι) (M.pull U.ι)), w.IsGen →
        ∃! v : LB.Iso L M, v.IsGen ∧
          LB.linCombIso v (K := PUnit) (fun _ ↦ U.ι) (fun _ ↦ 1) = w) ∧
      (∀ L M : LB X, LBIso (L.pull U.ι) (M.pull U.ι) ↔ LBIso L M)) ∧
    (∀ x : X, Order.coheight x = 1 →
      ∃ _ : IsDomain (X.presheaf.stalk x), IsDiscreteValuationRing (X.presheaf.stalk x)) ∧
    (∀ [IsIntegral X] (L : LB X), L.IsLB → ∀ (W : X.Opens) [Nonempty W],
      (∀ s ∈ secOn L W, (∃! t : L.Sec, ∀ i, resG X inf_le_right (t.f i) = s i) ↔
        ∀ x : X, Order.coheight x = 1 → x ∉ W →
          ∃ (i : L.ι) (_ : Nonempty (W ⊓ L.U i : X.Opens)), x ∈ L.U i ∧
            X.germToFunctionField (W ⊓ L.U i) (s i) ∈
              (algebraMap (X.presheaf.stalk x) X.functionField).range) ∧
      (∀ r : (L.pull W.ι).Sec, (∃ t : L.Sec, lbSecPull L t W.ι = r) ↔
        ∀ x : X, Order.coheight x = 1 → x ∉ W →
          ∃ (i : L.ι) (_ : Nonempty (W ⊓ L.U i : X.Opens)) (a : Γ(X, W ⊓ L.U i)), x ∈ L.U i ∧
            (W.ι.appLE (W ⊓ L.U i) _ (lb_pull_ι_U L W fun _ ↦ i).le).hom a = r.f (fun _ ↦ i) ∧
            X.germToFunctionField (W ⊓ L.U i) a ∈
              (algebraMap (X.presheaf.stalk x) X.functionField).range)) := by
  have := GlobalTheory.IsNormalScheme.of_pred hX
  refine ⟨fun U hU ↦ ?_, fun x hx ↦ ⟨inferInstance,
    GlobalTheory.IsNormalScheme.isDiscreteValuationRing_stalk hx⟩,
    fun L hL W _ ↦ ⟨fun s hs ↦ ?_, exists_lbSecPull_eq_iff hL⟩⟩
  · have hU' : ∀ x : X, Order.coheight x ≤ 1 → x ∈ U := fun x hx ↦
      hU x ((ringKrullDim_stalk_le_one_iff x).mpr hx)
    have hf := bijective_app_of_coheight_le_one U.ι fun x hx ↦ by simpa using hU' x hx
    exact ⟨bijective_res_inf_of_coheight_le_one hU',
      fun L ↦ (Function.bijective_iff_existsUnique _).mp (bijective_lbSecPull U.ι hf L),
      fun L V s hs ↦ existsUnique_secOn_of_coheight_le_one L inf_le_left
        (fun x hx h1 ↦ ⟨hx, hU' x h1⟩) hs,
      existsUnique_genPull_eq U.ι hf, existsUnique_lbIsoPull_eq U.ι hf, lbIso_pull_iff U.ι hf⟩
  · rw [← exists_sec_res_eq_iff hL hs]
    exact ⟨ExistsUnique.exists, fun ⟨t, ht⟩ ↦ ⟨t, ht, fun t' ht' ↦
      lbSec_eq_of_res_eq W fun i ↦ (ht' i).trans (ht i).symm⟩⟩
end GlobalTheory
