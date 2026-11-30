-- Prove2me | solution 1 for PositivityTheory.KReal.exists_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:35:48.783134+00:00
-- url     : https://prove2.me/submissions/e446d2f1-17ab-4c20-bbe4-5847fc074326

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_6c.hex_4c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CorePair
import Theorems.hex_82.hex_6e.Thm_PI_FJMF_hc_mem_hwSub1
import Theorems.hex_46.hex_2a.Thm_PI_FJMF_jset_hc
import Theorems.hex_1b.hex_cf.Thm_PI_FJMF_span_jset
import Theorems.hex_ae.hex_a0.Thm_PositivityTheory_KReal_scalar_of_hw
import Theorems.hex_4b.hex_91.Thm_fock_joint_multiplicity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
namespace PositivityTheory.KReal
theorem _root_.solution {p q r s : ℕ} (a b c d : List ℤ) (hd : PI.FJM.ShapeData p q r s a b c d) (u v : ℚ)
    (hu : ∀ i : Fin p, (pad a (p - a.length - b.length) b).getD i 0 = u)
    (hv : ∀ j : Fin q, (pad c (q - c.length - d.length) d).getD j 0 = v) :
    ∃ (x : Pol p q r s) (dx : ℕ), x ≠ 0 ∧ x ∈ homog (Ix p q × Ix r s) dx ∧ x ∈ Jset p q r s ∧
      ∀ a' b', sameBlock a' b' → fockAct1 p q r s (Eab a' b') x =
        (if a' = b' then (((Sum.elim (fun _ => u + cPair r s) (fun _ => v - cPair r s) a' : ℚ)) : ℂ) else 0) • x := by
  let μ : Ix p q → ℚ := Sum.elim (fun _ => u + cPair r s) (fun _ => v - cPair r s)
  have hS : JointShape p q r s μ (PI.FJM.wtOf2 p q r s a b c d) := by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := hd
    refine ⟨a, b, c, d, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, ?_, ?_⟩
    · funext i
      cases i with
      | inl i => simp only [shiftNu, ofBlocks, μ, Sum.elim_inl, hu]; ring
      | inr i => simp only [shiftNu, ofBlocks, μ, Sum.elim_inr, hv]; ring
    · funext i
      cases i with
      | inl i => simp only [shiftNu, PI.FJM.wtOf2, PI.FJM.sh2, Sum.elim_inl]; ring
      | inr i => simp only [shiftNu, PI.FJM.wtOf2, PI.FJM.sh2, Sum.elim_inr]; ring
  have h1 := (fock_joint_multiplicity p q r s μ _).1 hS
  have hne : hwSub (fockAct1 p q r s) μ ⊓ hwSub (fockAct2 p q r s) (PI.FJM.wtOf2 p q r s a b c d) ⊓
      Submodule.span ℂ (Jset p q r s) ≠ ⊥ := by
    intro h0
    rw [h0] at h1
    simp at h1
  obtain ⟨P, hP, hP0⟩ := (Submodule.ne_bot_iff _).1 hne
  have hPJ : P ∈ Jset p q r s := PI.FJMF.span_jset P (Submodule.mem_inf.1 hP).2
  have hP1 : P ∈ hwSub (fockAct1 p q r s) μ := (Submodule.mem_inf.1 (Submodule.mem_inf.1 hP).1).1
  have hex : ∃ e, homogeneousComponent e P ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hP0
    rw [← sum_homogeneousComponent P]
    exact Finset.sum_eq_zero fun e _ => hcon e
  obtain ⟨e, he⟩ := hex
  refine ⟨homogeneousComponent e P, e, he, homogeneousComponent_mem e P, PI.FJMF.jset_hc P hPJ e, ?_⟩
  intro a' b' hab
  refine scalar_of_hw (μ := μ) ?_ (PI.FJMF.hc_mem_hwSub1 μ P hP1 e) a' b' hab
  intro x y hxy
  cases x <;> cases y <;> simp_all [μ, sameBlock]
end PositivityTheory.KReal
