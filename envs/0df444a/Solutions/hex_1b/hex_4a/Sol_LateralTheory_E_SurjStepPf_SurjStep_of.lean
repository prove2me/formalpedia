-- Prove2me | solution 1 for LateralTheory.E.SurjStepPf.SurjStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:12:43.426942+00:00
-- url     : https://prove2.me/submissions/6f0bf02c-0923-442a-ac2f-eb1d29337acb

import Definitions.hex_9a.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_ZarIndPf
import Definitions.hex_cc.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_SurjStepPf
import Theorems.hex_94.hex_4f.Thm_LateralTheory_E_SurjStepPf_pc
import Theorems.hex_33.hex_2c.Thm_LateralTheory_E_SurjStepPf_resO_refl
import Theorems.hex_94.hex_89.Thm_LateralTheory_E_SurjStepPf_empty_over
import Theorems.hex_b9.hex_2e.Thm_LateralTheory_E_SurjStepPf_glue
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_f9.hex_14.Thm_LateralTheory_E_ZarIndPf_pull_bij_of_iso
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.ZarIndPf
open LateralTheory LateralTheory.E LateralTheory.E.SurjStepPf
set_option linter.unusedSimpArgs false
variable {X S : Scheme.{0}}
namespace LateralTheory.E.SurjStepPf
theorem _root_.solution : SurjStep := by
  intro hM hH q Y X S f p _ _ _ _ _ _ hq i n hg hb hinj U hU y
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  have hb' : ∀ U : S.Opens, IsCompact (U : Set S) → Bij q i m f p U := by simpa using hb
  let Good : S.Opens → Prop := fun V => ∃ h : V ≤ U, ∃ x : H (ZMod q) (sch.obj (overO p V)) (tw q i) (m + 1),
    pull _ (sch.map (fO f p V)) _ _ x = pull _ (sch.map (resO (f ≫ p) h)) _ _ y
  have mono : ∀ V V' : S.Opens, V' ≤ V → Good V → Good V' := by
    rintro V V' h ⟨hV, x, hx⟩
    refine ⟨h.trans hV, pull _ (sch.map (resO p h)) _ _ x, ?_⟩
    rw [← pc, ← fO_res, pc, hx, ← pc, resO_comp]
  have union : ∀ V W : S.Opens, IsCompact (V : Set S) → IsCompact (W : Set S) → Good V → Good W → Good (V ⊔ W) := by
    rintro V W hVc hWc ⟨hV, xV, hxV⟩ ⟨hW, xW, hxW⟩
    have hIc : IsCompact ((V ⊓ W : S.Opens) : Set S) :=
      QuasiSeparatedSpace.inter_isCompact _ _ V.isOpen hVc W.isOpen hWc
    obtain ⟨x, hx⟩ := glue hM hH q f p i m V W (hinj _ hIc) (hb' _ hIc).2
      (pull _ (sch.map (resO (f ≫ p) (sup_le hV hW))) _ _ y) xV xW
      (by rw [hxV]; first | rfl | rw [← pc, resO_comp]) (by rw [hxW]; first | rfl | rw [← pc, resO_comp])
    exact ⟨sup_le hV hW, x, by rw [hx]⟩
  have P : (U : Set S) = ∅ ∨ ∃ V : S.Opens, IsCompact (V : Set S) ∧ (U : Set S) ⊆ V ∧ Good V := by
    refine hU.induction_on (p := fun T : Set S => T = ∅ ∨ ∃ V : S.Opens, IsCompact (V : Set S) ∧ T ⊆ V ∧ Good V)
      (Or.inl rfl) ?_ ?_ ?_
    · rintro s t hst (h | ⟨V, hVc, htV, hV⟩)
      · exact Or.inl (Set.subset_eq_empty hst h)
      · exact Or.inr ⟨V, hVc, hst.trans htV, hV⟩
    · rintro s t (h | h1) (h' | h2)
      · left; rw [h, h', Set.empty_union]
      · right; rw [h, Set.empty_union]; exact h2
      · right; rw [h', Set.union_empty]; exact h1
      · obtain ⟨V, hVc, hsV, hV⟩ := h1
        obtain ⟨W, hWc, htW, hW⟩ := h2
        exact Or.inr ⟨V ⊔ W, by simpa using hVc.union hWc, Set.union_subset_union hsV htW, union V W hVc hWc hV hW⟩
    · intro s hs
      obtain ⟨V, hVU, hsV, x, hx⟩ := (hg s).2 U hs y
      obtain ⟨V', hV'aff, hsV', hV'V⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.1 (Scheme.isBasis_affineOpens S)) hsV
      exact ⟨V', mem_nhdsWithin_of_mem_nhds (V'.isOpen.mem_nhds hsV'),
        Or.inr ⟨V', hV'aff.isCompact, subset_rfl, mono V V' hV'V ⟨hVU, x, hx⟩⟩⟩
  rcases P with h | ⟨V, -, hUV, hVU, x, hx⟩
  · have := empty_over p U h
    exact (pull_bij_of_iso (sch.map (fO f p U)) (tw q i) _).2 y
  · obtain rfl : V = U := le_antisymm hVU hUV
    exact ⟨x, by rw [hx, resO_refl, CategoryTheory.Functor.map_id, pull_id]⟩
end LateralTheory.E.SurjStepPf
