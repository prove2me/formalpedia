-- Prove2me | solution 1 for DualFramesAlt.FrameAbs.dual_frame_products
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:35:44.736477+00:00
-- url     : https://prove2.me/submissions/db5e9644-7314-4a6f-bb72-1131a0769ba2

import Mathlib
import Definitions.hex_db.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaO
import Definitions.hex_aa.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaJ
import Definitions.hex_88.hex_c4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaI
import Definitions.hex_bb.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaB
import Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs
import Theorems.hex_27.hex_38.Thm_DualFramesAlt_FrameAbs_MatIn_add
import Theorems.hex_35.hex_19.Thm_DualFramesAlt_FrameAbs_MatIn_neg
import Theorems.hex_93.hex_28.Thm_DualFramesAlt_FrameAbs_MatIn_mul_left
import Theorems.hex_fe.hex_61.Thm_DualFramesAlt_FrameAbs_MatIn_mul_right
import Theorems.hex_60.hex_d9.Thm_DualFramesAlt_FrameAbs_MatIn_smul
import Theorems.hex_ea.hex_98.Thm_DualFramesAlt_FrameAbs_matIn_sub_iff
import Theorems.hex_ac.hex_5b.Thm_DualFramesAlt_FrameAbs_rigid
import Theorems.hex_d4.hex_5c.Thm_DualFramesAlt_FrameAbs_mul_comm_of_mul_eq_smul
import Theorems.hex_8a.hex_eb.Thm_DualFramesAlt_FrameAbs_quot_sq_nzd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.FrameAbs
open Matrix
variable {A : Type*} [CommRing A] {d : ℕ}
variable {O : Type*} [CommRing O] [Algebra O A] {σ : A →+* A} {Γ : Matrix (Fin d) (Fin d) A}
  {π : A} {ev : ℕ → A}
namespace DualFramesAlt.FrameAbs
theorem _root_.solution (h : Hyp O σ Γ π ev) (M : ℕ) (hM : 1 ≤ M) (c : A)
    (hcO : ∃ o : O, c = algebraMap O A o) (H F : Matrix (Fin d) (Fin d) A)
    (hH : IsFrame σ Γ π c M H) (hF : IsDualFrame σ Γ π c M F)
    (hc : ∀ a : A, c * a ∈ (Ideal.span {π ^ M} : Ideal A) → a ∈ (Ideal.span {π ^ M} : Ideal A)) :
    MatIn (Ideal.span {π ^ M}) (F * H - c ^ 2 • (1 : Matrix (Fin d) (Fin d) A)) ∧
    MatIn (Ideal.span {π ^ M}) (H * F - c ^ 2 • (1 : Matrix (Fin d) (Fin d) A)) := by
  have hG1 : MatIn (Ideal.span {π ^ M}) ((F * H).map σ - F * H) := by
    have e : (F * H).map σ - F * H = -(F * Γ - F.map σ) * H.map σ + F * (Γ * H.map σ - H) := by
      rw [Matrix.map_mul, neg_sub]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [e]
    exact (MatIn.mul_right hF.2.neg).add (MatIn.mul_left hH.2)
  have hG2 : MatIn (Ideal.span {π}) (F * H - c ^ 2 • (1 : Matrix (Fin d) (Fin d) A)) := by
    have e : F * H - c ^ 2 • (1 : Matrix (Fin d) (Fin d) A) =
        (F - c • (1 : Matrix (Fin d) (Fin d) A)) * H + c • (H - c • (1 : Matrix (Fin d) (Fin d) A)) := by
      simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, smul_sub, smul_smul, pow_two]
      abel
    rw [e]
    exact (MatIn.mul_right hF.1).add (hH.1.smul c)
  obtain ⟨oc, hoc⟩ := hcO
  have hFH : MatIn (Ideal.span {π ^ M}) (F * H - c ^ 2 • (1 : Matrix (Fin d) (Fin d) A)) := by
    intro i j
    obtain ⟨o', ho'⟩ : ∃ o' : O, (c ^ 2 • (1 : Matrix (Fin d) (Fin d) A)) i j = algebraMap O A o' := by
      by_cases hij : i = j
      · refine ⟨oc ^ 2, ?_⟩
        subst hij
        rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hoc, map_pow]
      · refine ⟨0, ?_⟩
        rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, map_zero]
    rw [Matrix.sub_apply, ho']
    apply rigid h M hM
    · have := hG1 i j
      rwa [Matrix.sub_apply, Matrix.map_apply] at this
    · rw [← ho', ← Matrix.sub_apply]
      exact hG2 i j
  refine ⟨hFH, ?_⟩
  have h1 := matIn_sub_iff.mp hFH
  apply matIn_sub_iff.mpr
  have hsm : (c ^ 2 • (1 : Matrix (Fin d) (Fin d) A)).map (Ideal.Quotient.mk (Ideal.span {π ^ M})) =
      Ideal.Quotient.mk (Ideal.span {π ^ M}) (c ^ 2) • (1 : Matrix (Fin d) (Fin d) _) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [Matrix.map_mul, hsm] at h1 ⊢
  exact mul_comm_of_mul_eq_smul _ _ _ (quot_sq_nzd hc) h1
end DualFramesAlt.FrameAbs
