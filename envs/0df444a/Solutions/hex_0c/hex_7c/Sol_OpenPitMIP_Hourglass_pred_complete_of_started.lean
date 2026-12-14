-- Prove2me | solution 1 for OpenPitMIP.Hourglass.pred_complete_of_started
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:24.360018+00:00
-- url     : https://prove2.me/submissions/57be7b26-7d40-479e-b0b7-c3c04c2e6f29

import Mathlib
import Definitions.hex_56.hex_64.Def_OpenPitMIP_Hourglass_Setting

open OpenPitMIP.Hourglass

theorem solution {B D C : Type} [Fintype B] [Fintype D] [Fintype C] {T m : ℕ}
    (I : PCPSPC B D C T m) (hI : I.Standing) (κ : Integrality)
    (x : C → Fin T → ℝ) (y : B → D → Fin T → ℝ) (hxy : I.Feasible κ x y)
    (t : Fin T) (c cbar : C) (hc : I.cprec c cbar) (hpos : 0 < PCPSPC.cum x cbar t) :
    PCPSPC.cum x c t = 1 := by
  obtain ⟨_, htotal, hprec, _, _, hint⟩ := hxy
  have step (a b : C) (hab : I.arc a b) (ha : 0 < PCPSPC.cum x a t) :
      PCPSPC.cum x b t = 1 := by
    cases κ with
    | P => exact hint a b hab t ha
    | F =>
      have hnonneg (s : Fin T) : 0 ≤ x b s := by
        rcases hint b s with h | h <;> simp [h]
      have hb := ha.trans_le (hprec a b hab t)
      unfold PCPSPC.cum at hb ⊢
      obtain ⟨s, hs, hspos⟩ :=
        (Finset.sum_pos_iff_of_nonneg (fun i _ => hnonneg i)).mp hb
      have hsone := (hint b s).resolve_left (ne_of_gt hspos)
      exact le_antisymm ((Finset.sum_le_univ_sum_of_nonneg hnonneg).trans (htotal b))
        (hsone.symm.le.trans (Finset.single_le_sum (fun i _ => hnonneg i) hs))
  have : IsStrictOrder C I.cprec := hI.strictOrder
  have wf := Finite.wellFounded_of_trans_of_irrefl I.cprec
  have rev := Finite.wellFounded_of_trans_of_irrefl (Function.swap I.cprec)
  induction cbar using wf.induction with
  | h a ih =>
    by_cases hex : ∃ d, I.cprec c d ∧ I.cprec d a
    · obtain ⟨d, ⟨hcd, hda⟩, hmax⟩ :=
        rev.has_min {d | I.cprec c d ∧ I.cprec d a} hex
      have had : I.arc a d := by
        refine ⟨hda, ?_⟩
        rintro ⟨e, hde, hea⟩
        exact hmax e ⟨_root_.trans hcd hde, hea⟩ hde
      exact ih d hda hcd (by rw [step a d had hpos]; exact zero_lt_one)
    · exact step a c ⟨hc, hex⟩ hpos
