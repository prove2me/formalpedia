-- Prove2me | solution 1 for PositivityTheory.ThKG.CayleyTransformDarboux.cyc_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:26:14.144273+00:00
-- url     : https://prove2.me/submissions/aba32bb8-f42f-4cb7-8abb-5a6839bc00e3

import Definitions.hex_19.hex_db.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreMain
import Definitions.hex_40.hex_1c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ShiftLow
import Theorems.hex_bc.hex_cc.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_gen_le
import Theorems.hex_6b.hex_0b.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_shift_eig
import Theorems.hex_7a.hex_62.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_shift_low
import Theorems.hex_16.hex_c4.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_alg_br
import Theorems.hex_f3.hex_b2.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_alg_mono
import Theorems.hex_a2.hex_74.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_alg_sup
import Theorems.hex_48.hex_fd.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_st_alg
import Theorems.hex_22.hex_dd.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_dg_br
import Theorems.hex_b3.hex_49.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_dg_hw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open FockH1Action PositivityTheory.KReal
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {ι I M : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] [AddCommGroup M] [Module ℂ M]
namespace PositivityTheory.ThKG.CayleyTransformDarboux
theorem _root_.solution {act : (ι → Matrix I I ℂ) →ₗ[ℂ] Module.End ℂ M} (hL : Lie act) {sb pos z : I → I → Prop}
    (sbt : ∀ a b c, sb a b → sb b c → sb a c) (sbr : ∀ a, sb a a) (psb : ∀ a b, pos a b → sb a b) (h : I → ℝ)
    (hp : ∀ a b, pos a b → h b ≤ h a) (hz : ∀ a b, z a b → sb a b ∧ h a = h b)
    (hc : ∀ a b, sb a b → h b ≤ h a → (a = b ∨ pos a b) ∨ z a b) {Λ : ι → I → ℂ} {f : M}
    (hf : ∀ w a, act (un w a a) f = Λ w a • f) (hf' : ∀ w a b, pos a b → act (un w a b) f = 0) {N : Submodule ℂ M}
    (hfN : f ∈ N) (hN : ∀ w a b, z a b → ∀ x ∈ N, act (un w a b) x ∈ N) :
    ∃ W, f ∈ W ∧ W ≤ N ⊔ low (act (dg ι h)) (∑ w, ∑ a, h a * Λ w a) ∧ St act (alg ι sb) W := by
  set lam : ℂ := ∑ w, ∑ a, h a * Λ w a
  obtain ⟨V, hV1, hV2, hV3⟩ := gen_le hL (g := alg ι fun a b => sb a b ∧ h b ≤ h a) (q := alg ι fun a b => a = b ∨ pos a b)
    (l := alg ι z) (alg_br fun a b c x y => ⟨sbt _ _ _ x.1 y.1, y.2.trans x.2⟩)
    (alg_mono fun a b e => e.elim (fun e => e ▸ ⟨sbr a, le_rfl⟩) fun e => ⟨psb _ _ e, hp _ _ e⟩)
    (alg_mono fun a b e => ⟨(hz _ _ e).1, (hz _ _ e).2.ge⟩) (alg_sup fun a b e => hc a b e.1 e.2)
    (V := Submodule.span ℂ {f}) (N := N ⊓ (act (dg ι h)).eigenspace lam)
    (st_alg fun w a b e x hx => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      rcases e with rfl | e
      · rw [hf]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f)
      · rw [hf' w a b e]; exact zero_mem _)
    ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨hfN, dg_hw h hf⟩)
    (st_alg fun w a b e x hx => ⟨hN w a b e x hx.1, by
      have := shift_eig hL (dg_br h w a b) hx.2
      rwa [(hz _ _ e).2, sub_self, Complex.ofReal_zero, add_zero] at this⟩)
  obtain ⟨W, hW1, hW2, hW3⟩ := gen_le hL (g := alg ι sb) (q := alg ι fun a b => sb a b ∧ h b ≤ h a)
    (l := alg ι fun a b => sb a b ∧ h a < h b) (alg_br sbt) (alg_mono fun a b e => e.1) (alg_mono fun a b e => e.1)
    (alg_sup fun a b e => (le_or_gt (h b) (h a)).imp (fun x => ⟨e, x⟩) fun x => ⟨e, x⟩) hV3
    (N := V ⊔ low (act (dg ι h)) lam) le_sup_left
    (st_alg fun w a b e => shift_low hL (k := h b - h a) (sub_pos.2 e.2)
      (by rw [dg_br]; congr 1; push_cast; ring) (hV2.trans inf_le_right))
  exact ⟨W, hW1 (hV1 (Submodule.mem_span_singleton_self f)), hW2.trans (sup_le_sup_right (hV2.trans inf_le_left) _), hW3⟩
end PositivityTheory.ThKG.CayleyTransformDarboux
