-- Prove2me | solution 1 for AutomaticSelfReduction.Lifting.canon_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:04:21.22005+00:00
-- url     : https://prove2.me/submissions/7be2ed2f-1ffb-40cd-9e21-2cbe81eadc57

import Definitions.hex_f7.hex_2c.Def_AutomaticSelfReduction_Lifting_Canon
import Definitions.hex_26.hex_3a.Def_AutomaticSelfReduction_Lifting_Discrepancy
open MeasureTheory
namespace AutomaticSelfReduction.Lifting.CK
open AutomaticSelfReduction.Lifting
instance instMSctreeCarrier (a p L : ℕ) : MeasurableSpace (ctreeSpace a p L).carrier := (ctreeSpace a p L).inst
instance instMSstateCarrier (a p t : ℕ) : MeasurableSpace (stateSpace a p t).carrier := (stateSpace a p t).inst
theorem ms_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : α → β} (hf : Measurable f) (m : β) : MeasurableSet {z | m = f z} := by
  have := hf (measurableSet_singleton m)
  convert this using 1
  ext z; simp [eq_comm]
theorem meas_mk {α : Type*} [MeasurableSpace α] {a p t : ℕ} {f : α → State a p t}
    {g : α → Fin a → Fin p × State p a t} (hf : Measurable f) (hg : ∀ m, Measurable fun x => g x m) :
    Measurable (β := State a p (t+1)) (fun x => ((f x, g x) : State a p (t+1))) :=
  hf.prodMk (measurable_pi_lambda _ hg)
theorem meas_trunc {a p : ℕ} : ∀ L : ℕ, Measurable (trunc (a := a) (p := p) L)
  | 0 => measurable_const
  | L + 1 => by
    have ih := @meas_trunc p a L
    have h1 : Measurable (fun R : (Tape × Fin a) × (Fin a → CTree p a (L + 1)) =>
        ((R.1, fun m => trunc L (R.2 m)) : (Tape × Fin a) × (Fin a → CTree p a L))) :=
      measurable_fst.prodMk (measurable_pi_lambda _ fun m => ih.comp ((measurable_pi_apply m).comp measurable_snd))
    exact h1
theorem meas_dsp : ∀ (t : ℕ) {a p : ℕ},
    Measurable (fun z : State p a t × Fin p × CTree a p (t + 2) => dsp t z.1 z.2.1 z.2.2)
  | 0, a, p => by
    have hR : Measurable (fun z : State p a 0 × Fin p × CTree a p 2 =>
        (z.2.2 : (Tape × Fin a) × (Fin a → CTree p a 1))) := measurable_snd.comp measurable_snd
    have h1 : Measurable (β := State a p 1) (fun z : State p a 0 × Fin p × CTree a p 2 =>
        (((z.2.2 : (Tape × Fin a) × (Fin a → CTree p a 1)).1.1, fun m =>
          if m = (z.2.2 : (Tape × Fin a) × (Fin a → CTree p a 1)).1.2 then (z.2.1, z.1) else
          ((((z.2.2 : (Tape × Fin a) × (Fin a → CTree p a 1)).2 m :
              (Tape × Fin p) × (Fin p → CTree a p 0)).1.2 : Fin p),
           (((z.2.2 : (Tape × Fin a) × (Fin a → CTree p a 1)).2 m :
              (Tape × Fin p) × (Fin p → CTree a p 0)).1.1 : State p a 0))) : State a p 1)) := by
      refine meas_mk (measurable_fst.comp (measurable_fst.comp hR)) (fun m => ?_)
      refine Measurable.ite (ms_eq (measurable_snd.comp (measurable_fst.comp hR)) m)
        ((measurable_fst.comp measurable_snd).prodMk measurable_fst) ?_
      have hc : Measurable (fun z : State p a 0 × Fin p × CTree a p 2 =>
          ((z.2.2 : (Tape × Fin a) × (Fin a → CTree p a 1)).2 m :
              (Tape × Fin p) × (Fin p → CTree a p 0))) :=
        (measurable_pi_apply m).comp (measurable_snd.comp hR)
      exact (measurable_snd.comp (measurable_fst.comp hc)).prodMk
        (measurable_fst.comp (measurable_fst.comp hc))
    exact h1
  | t + 1, a, p => by
    have ih1 := @meas_dsp t a p
    have ih2 := @meas_dsp t p a
    have hR : Measurable (fun z : State p a (t+1) × Fin p × CTree a p (t + 3) =>
        (z.2.2 : (Tape × Fin a) × (Fin a → CTree p a (t + 2)))) := measurable_snd.comp measurable_snd
    have hme : Measurable (fun z : State p a (t+1) × Fin p × CTree a p (t + 3) =>
        dsp t (z.1 : State p a t × (Fin p → Fin a × State a p t)).1 z.2.1 (trunc (t + 2) z.2.2)) :=
      ih1.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_snd).prodMk ((meas_trunc (t+2)).comp (measurable_snd.comp measurable_snd))))
    have h1 : Measurable (β := State a p (t+2)) (fun z : State p a (t+1) × Fin p × CTree a p (t + 3) =>
        ((dsp t (z.1 : State p a t × (Fin p → Fin a × State a p t)).1 z.2.1 (trunc (t + 2) z.2.2),
          fun m => if m = (z.2.2 : (Tape × Fin a) × (Fin a → CTree p a (t + 2))).1.2 then (z.2.1, z.1) else
            ((((z.2.2 : (Tape × Fin a) × (Fin a → CTree p a (t + 2))).2 m :
                (Tape × Fin p) × (Fin p → CTree a p (t + 1))).1.2 : Fin p),
             dsp t ((dsp t (z.1 : State p a t × (Fin p → Fin a × State a p t)).1 z.2.1 (trunc (t + 2) z.2.2)) :
                State a p t × (Fin a → Fin p × State p a t)).1 m
                ((z.2.2 : (Tape × Fin a) × (Fin a → CTree p a (t + 2))).2 m))) : State a p (t + 2))) := by
      refine meas_mk hme (fun m => ?_)
      refine Measurable.ite (ms_eq (measurable_snd.comp (measurable_fst.comp hR)) m)
        ((measurable_fst.comp measurable_snd).prodMk measurable_fst) ?_
      have hc : Measurable (fun z : State p a (t+1) × Fin p × CTree a p (t + 3) =>
          ((z.2.2 : (Tape × Fin a) × (Fin a → CTree p a (t + 2))).2 m)) :=
        (measurable_pi_apply m).comp (measurable_snd.comp hR)
      have hc' : Measurable (fun z : State p a (t+1) × Fin p × CTree a p (t + 3) =>
          ((z.2.2 : (Tape × Fin a) × (Fin a → CTree p a (t + 2))).2 m :
              (Tape × Fin p) × (Fin p → CTree a p (t + 1)))) := hc
      exact (measurable_snd.comp (measurable_fst.comp hc')).prodMk
        (ih2.comp ((measurable_fst.comp hme).prodMk (measurable_const.prodMk hc)))
    exact h1
theorem meas_rsp : ∀ (t : ℕ) {a p : ℕ},
    Measurable (fun z : Tape × (Fin a → CTree p a (t + 1)) => rsp t z.1 z.2)
  | 0, a, p => by
    have h1 : Measurable (β := State a p 1) (fun z : Tape × (Fin a → CTree p a 1) =>
        ((z.1, fun j => (((z.2 j : (Tape × Fin p) × (Fin p → CTree a p 0)).1.2 : Fin p),
          ((z.2 j : (Tape × Fin p) × (Fin p → CTree a p 0)).1.1 : State p a 0))) : State a p 1)) := by
      refine meas_mk measurable_fst (fun j => ?_)
      have hc : Measurable (fun z : Tape × (Fin a → CTree p a 1) =>
          (z.2 j : (Tape × Fin p) × (Fin p → CTree a p 0))) := (measurable_pi_apply j).comp measurable_snd
      exact (measurable_snd.comp (measurable_fst.comp hc)).prodMk (measurable_fst.comp (measurable_fst.comp hc))
    exact h1
  | t + 1, a, p => by
    have ih := @meas_rsp t a p
    have hme : Measurable (fun z : Tape × (Fin a → CTree p a (t + 2)) =>
        rsp t z.1 (fun j => trunc (t + 1) (z.2 j))) :=
      ih.comp (measurable_fst.prodMk (measurable_pi_lambda _ fun j =>
        (meas_trunc (t+1)).comp ((measurable_pi_apply j).comp measurable_snd)))
    have h1 : Measurable (β := State a p (t+2)) (fun z : Tape × (Fin a → CTree p a (t + 2)) =>
        ((rsp t z.1 (fun j => trunc (t + 1) (z.2 j)), fun j =>
          (((z.2 j : (Tape × Fin p) × (Fin p → CTree a p (t + 1))).1.2 : Fin p),
           dsp t ((rsp t z.1 (fun j => trunc (t + 1) (z.2 j))) :
              State a p t × (Fin a → Fin p × State p a t)).1 j (z.2 j))) : State a p (t + 2))) := by
      refine meas_mk hme (fun j => ?_)
      have hc : Measurable (fun z : Tape × (Fin a → CTree p a (t + 2)) => z.2 j) :=
        (measurable_pi_apply j).comp measurable_snd
      have hc' : Measurable (fun z : Tape × (Fin a → CTree p a (t + 2)) =>
          (z.2 j : (Tape × Fin p) × (Fin p → CTree a p (t + 1)))) := hc
      exact (measurable_snd.comp (measurable_fst.comp hc')).prodMk
        ((meas_dsp t).comp ((measurable_fst.comp hme).prodMk (measurable_const.prodMk hc)))
    exact h1
def rseen : (t : ℕ) → {a p : ℕ} → Tape → (Fin a → CTree p a t) → State a p t
  | 0, _, _, tp, _ => (tp : State _ _ 0)
  | t + 1, _, _, tp, se => rsp t tp se
theorem rstate_eq (t : ℕ) {a p : ℕ} (tp : Tape) (ch : Fin a → CTree p a (t + 2)) :
    rstate t tp ch = rseen t tp (fun j => trunc t (trunc (t + 1) (ch j))) := by
  cases t <;> rfl
theorem meas_rseen : ∀ (t : ℕ) {a p : ℕ},
    Measurable (fun z : Tape × (Fin a → CTree p a t) => rseen t z.1 z.2)
  | 0, _, _ => by
    show Measurable (fun z : Tape × _ => (z.1 : State _ _ 0))
    exact measurable_fst
  | t + 1, _, _ => meas_rsp t
theorem meas_rstate (t : ℕ) {a p : ℕ} :
    Measurable (fun z : Tape × (Fin a → CTree p a (t + 2)) => rstate t z.1 z.2) := by
  have : (fun z : Tape × (Fin a → CTree p a (t + 2)) => rstate t z.1 z.2) =
      (fun z : Tape × (Fin a → CTree p a t) => rseen t z.1 z.2) ∘
        (fun z : Tape × (Fin a → CTree p a (t + 2)) => (z.1, fun j => trunc t (trunc (t + 1) (z.2 j)))) := by
    funext z; exact rstate_eq t z.1 z.2
  rw [this]
  exact (meas_rseen t).comp (measurable_fst.prodMk (measurable_pi_lambda _ fun j =>
    (meas_trunc t).comp ((meas_trunc (t+1)).comp ((measurable_pi_apply j).comp measurable_snd))))
def tapeOf : (s : ℕ) → {a p : ℕ} → State a p s → Tape
  | 0, _, _, y => (y : Tape)
  | s + 1, a, p, y => tapeOf s (y : State a p s × (Fin a → Fin p × State p a s)).1
def decC : (s : ℕ) → {a p : ℕ} → Fin a → State a p s → CTree a p (s + 1)
  | 0, a, p, i, y => (((tapeOf 0 y, i), fun _ => ()) : (Tape × Fin a) × (Fin a → CTree p a 0))
  | s + 1, a, p, i, y =>
    (((tapeOf (s + 1) y, i), fun m =>
      decC s ((y : State a p s × (Fin a → Fin p × State p a s)).2 m).1
        ((y : State a p s × (Fin a → Fin p × State p a s)).2 m).2) :
      (Tape × Fin a) × (Fin a → CTree p a (s + 1)))
def dec : (t : ℕ) → {a p : ℕ} → State a p t → Fin a → CTree p a t
  | 0, _, _, _, _ => ()
  | t + 1, a, p, x, j =>
    decC t ((x : State a p t × (Fin a → Fin p × State p a t)).2 j).1
      ((x : State a p t × (Fin a → Fin p × State p a t)).2 j).2
theorem meas_tapeOf : ∀ (s : ℕ) {a p : ℕ}, Measurable (tapeOf s (a := a) (p := p))
  | 0, _, _ => measurable_id
  | s + 1, a, p => by
    have h : Measurable (fun y : State a p s × (Fin a → Fin p × State p a s) => tapeOf s y.1) :=
      (meas_tapeOf s).comp measurable_fst
    exact h
theorem meas_decC : ∀ (s : ℕ) {a p : ℕ},
    Measurable (fun z : Fin a × State a p s => decC s z.1 z.2)
  | 0, a, p => by
    have h : Measurable (fun z : Fin a × State a p 0 =>
        (((tapeOf 0 z.2, z.1), fun _ => ()) : (Tape × Fin a) × (Fin a → CTree p a 0))) :=
      (((meas_tapeOf 0).comp measurable_snd).prodMk measurable_fst).prodMk measurable_const
    exact h
  | s + 1, a, p => by
    have ih := @meas_decC s p a
    have h : Measurable (fun z : Fin a × State a p (s + 1) =>
        (((tapeOf (s + 1) z.2, z.1), fun m =>
          decC s ((z.2 : State a p s × (Fin a → Fin p × State p a s)).2 m).1
            ((z.2 : State a p s × (Fin a → Fin p × State p a s)).2 m).2) :
          (Tape × Fin a) × (Fin a → CTree p a (s + 1)))) := by
      refine (((meas_tapeOf (s+1)).comp measurable_snd).prodMk measurable_fst).prodMk
        (measurable_pi_lambda _ fun m => ih.comp ?_)
      have hy : Measurable (fun z : Fin a × State a p (s + 1) =>
          ((z.2 : State a p s × (Fin a → Fin p × State p a s)).2 m)) :=
        (measurable_pi_apply m).comp (measurable_snd.comp measurable_snd)
      exact (measurable_fst.comp hy).prodMk (measurable_snd.comp hy)
    exact h
theorem meas_dec (t : ℕ) {a p : ℕ} (j : Fin a) :
    Measurable (fun x : State a p t => dec t x j) := by
  cases t with
  | zero => exact measurable_const
  | succ t =>
    have hy : Measurable (fun x : State a p t × (Fin a → Fin p × State p a t) => x.2 j) :=
      (measurable_pi_apply j).comp measurable_snd
    have h : Measurable (fun x : State a p t × (Fin a → Fin p × State p a t) =>
        decC t (x.2 j).1 (x.2 j).2) :=
      (meas_decC t).comp ((measurable_fst.comp hy).prodMk (measurable_snd.comp hy))
    exact h
def Agree : (L : ℕ) → {a p : ℕ} → CTree a p L → CTree a p L → Prop
  | 0, _, _, _, _ => True
  | L + 1, a, p, R, R' =>
    (R : (Tape × Fin a) × (Fin a → CTree p a L)).1 = (R' : (Tape × Fin a) × (Fin a → CTree p a L)).1 ∧
      ∀ m, m ≠ (R : (Tape × Fin a) × (Fin a → CTree p a L)).1.2 →
        Agree L ((R : (Tape × Fin a) × (Fin a → CTree p a L)).2 m)
          ((R' : (Tape × Fin a) × (Fin a → CTree p a L)).2 m)
theorem agree_refl : ∀ (L : ℕ) {a p : ℕ} (R : CTree a p L), Agree L R R
  | 0, _, _, _ => trivial
  | L + 1, _, _, _ => ⟨rfl, fun _ _ => agree_refl L _⟩
theorem agree_trunc : ∀ (L : ℕ) {a p : ℕ} (R R' : CTree a p (L + 1)), Agree (L + 1) R R' →
    Agree L (trunc L R) (trunc L R')
  | 0, _, _, _, _, _ => trivial
  | L + 1, _, _, _, _, h => ⟨h.1, fun m hm => agree_trunc L _ _ (h.2 m hm)⟩
theorem agree_dsp : ∀ (t : ℕ) {a p : ℕ} (W : State p a t) (q : Fin p) (R R' : CTree a p (t + 2)),
    Agree (t + 2) R R' → dsp t W q R = dsp t W q R'
  | 0, a, p, W, q, R, R', h => by
    obtain ⟨h1, h2⟩ := h
    show ((((R : (Tape × Fin a) × (Fin a → CTree p a 1)).1.1, fun m =>
          if m = (R : (Tape × Fin a) × (Fin a → CTree p a 1)).1.2 then (q, W) else
          ((((R : (Tape × Fin a) × (Fin a → CTree p a 1)).2 m :
              (Tape × Fin p) × (Fin p → CTree a p 0)).1.2 : Fin p),
           (((R : (Tape × Fin a) × (Fin a → CTree p a 1)).2 m :
              (Tape × Fin p) × (Fin p → CTree a p 0)).1.1 : State p a 0))) : State a p 1)) =
        ((((R' : (Tape × Fin a) × (Fin a → CTree p a 1)).1.1, fun m =>
          if m = (R' : (Tape × Fin a) × (Fin a → CTree p a 1)).1.2 then (q, W) else
          ((((R' : (Tape × Fin a) × (Fin a → CTree p a 1)).2 m :
              (Tape × Fin p) × (Fin p → CTree a p 0)).1.2 : Fin p),
           (((R' : (Tape × Fin a) × (Fin a → CTree p a 1)).2 m :
              (Tape × Fin p) × (Fin p → CTree a p 0)).1.1 : State p a 0))) : State a p 1))
    rw [← h1]
    congr 1
    funext m
    by_cases hm : m = (R : (Tape × Fin a) × (Fin a → CTree p a 1)).1.2
    · rw [if_pos hm, if_pos hm]
    · rw [if_neg hm, if_neg hm]
      have := (h2 m hm).1
      rw [this]
  | t + 1, a, p, W, q, R, R', h => by
    have hme : dsp t (W : State p a t × (Fin p → Fin a × State a p t)).1 q (trunc (t + 2) R) =
        dsp t (W : State p a t × (Fin p → Fin a × State a p t)).1 q (trunc (t + 2) R') :=
      agree_dsp t _ q _ _ (agree_trunc (t + 2) R R' h)
    obtain ⟨h1, h2⟩ := h
    show (((dsp t (W : State p a t × (Fin p → Fin a × State a p t)).1 q (trunc (t + 2) R),
          fun m => if m = (R : (Tape × Fin a) × (Fin a → CTree p a (t + 2))).1.2 then (q, W) else
            ((((R : (Tape × Fin a) × (Fin a → CTree p a (t + 2))).2 m :
                (Tape × Fin p) × (Fin p → CTree a p (t + 1))).1.2 : Fin p),
             dsp t ((dsp t (W : State p a t × (Fin p → Fin a × State a p t)).1 q (trunc (t + 2) R)) :
                State a p t × (Fin a → Fin p × State p a t)).1 m
                ((R : (Tape × Fin a) × (Fin a → CTree p a (t + 2))).2 m))) : State a p (t + 2))) =
        (((dsp t (W : State p a t × (Fin p → Fin a × State a p t)).1 q (trunc (t + 2) R'),
          fun m => if m = (R' : (Tape × Fin a) × (Fin a → CTree p a (t + 2))).1.2 then (q, W) else
            ((((R' : (Tape × Fin a) × (Fin a → CTree p a (t + 2))).2 m :
                (Tape × Fin p) × (Fin p → CTree a p (t + 1))).1.2 : Fin p),
             dsp t ((dsp t (W : State p a t × (Fin p → Fin a × State a p t)).1 q (trunc (t + 2) R')) :
                State a p t × (Fin a → Fin p × State p a t)).1 m
                ((R' : (Tape × Fin a) × (Fin a → CTree p a (t + 2))).2 m))) : State a p (t + 2)))
    rw [← hme, ← h1]
    congr 1
    funext m
    by_cases hm : m = (R : (Tape × Fin a) × (Fin a → CTree p a (t + 2))).1.2
    · rw [if_pos hm, if_pos hm]
    · rw [if_neg hm, if_neg hm]
      have hc := h2 m hm
      rw [hc.1]
      exact Prod.ext rfl (agree_dsp t _ m _ _ hc)
theorem tape_dsp : ∀ (s : ℕ) {a p : ℕ} (W : State p a s) (q : Fin p) (R : CTree a p (s + 2)),
    tapeOf (s + 1) (dsp s W q R) = (R : (Tape × Fin a) × (Fin a → CTree p a (s + 1))).1.1
  | 0, _, _, _, _, _ => rfl
  | s + 1, a, p, W, q, R => tape_dsp s (W : State p a s × (Fin p → Fin a × State a p s)).1 q (trunc (s + 2) R)
theorem dsp0_snd {a p : ℕ} (W : State p a 0) (q : Fin p) (R : CTree a p 2) (m : Fin a)
    (h : m ≠ (R : (Tape × Fin a) × (Fin a → CTree p a 1)).1.2) :
    (dsp 0 W q R : State a p 0 × (Fin a → Fin p × State p a 0)).2 m =
      ((((R : (Tape × Fin a) × (Fin a → CTree p a 1)).2 m : (Tape × Fin p) × (Fin p → CTree a p 0)).1.2 : Fin p),
       (((R : (Tape × Fin a) × (Fin a → CTree p a 1)).2 m : (Tape × Fin p) × (Fin p → CTree a p 0)).1.1 : State p a 0)) := by
  show (if m = (R : (Tape × Fin a) × (Fin a → CTree p a 1)).1.2 then (q, W) else _) = _
  exact if_neg h
theorem dspS_snd (s : ℕ) {a p : ℕ} (W : State p a (s + 1)) (q : Fin p) (R : CTree a p (s + 3)) (m : Fin a)
    (h : m ≠ (R : (Tape × Fin a) × (Fin a → CTree p a (s + 2))).1.2) :
    (dsp (s + 1) W q R : State a p (s + 1) × (Fin a → Fin p × State p a (s + 1))).2 m =
      ((((R : (Tape × Fin a) × (Fin a → CTree p a (s + 2))).2 m :
          (Tape × Fin p) × (Fin p → CTree a p (s + 1))).1.2 : Fin p),
       dsp s ((dsp s (W : State p a s × (Fin p → Fin a × State a p s)).1 q (trunc (s + 2) R)) :
          State a p s × (Fin a → Fin p × State p a s)).1 m
          ((R : (Tape × Fin a) × (Fin a → CTree p a (s + 2))).2 m)) := by
  show (if m = (R : (Tape × Fin a) × (Fin a → CTree p a (s + 2))).1.2 then (q, W) else _) = _
  exact if_neg h
theorem dec0 {a p : ℕ} (R : CTree a p 1) :
    Agree 1 (decC 0 (R : (Tape × Fin a) × (Fin a → CTree p a 0)).1.2
      ((R : (Tape × Fin a) × (Fin a → CTree p a 0)).1.1 : State a p 0)) R :=
  ⟨rfl, fun _ _ => trivial⟩
theorem dec_dsp : ∀ (s : ℕ) {a p : ℕ} (W : State p a s) (q : Fin p) (R : CTree a p (s + 2)),
    Agree (s + 2) (decC (s + 1) (R : (Tape × Fin a) × (Fin a → CTree p a (s + 1))).1.2 (dsp s W q R)) R
  | 0, a, p, W, q, R => by
    refine ⟨Prod.ext (tape_dsp 0 W q R) rfl, fun m hm => ?_⟩
    have hm' : m ≠ (R : (Tape × Fin a) × (Fin a → CTree p a 1)).1.2 := hm
    show Agree 1 (decC 0 ((dsp 0 W q R : State a p 0 × (Fin a → Fin p × State p a 0)).2 m).1
      ((dsp 0 W q R : State a p 0 × (Fin a → Fin p × State p a 0)).2 m).2) _
    rw [dsp0_snd W q R m hm']
    exact dec0 _
  | s + 1, a, p, W, q, R => by
    refine ⟨Prod.ext (tape_dsp (s + 1) W q R) rfl, fun m hm => ?_⟩
    have hm' : m ≠ (R : (Tape × Fin a) × (Fin a → CTree p a (s + 2))).1.2 := hm
    show Agree (s + 2) (decC (s + 1) ((dsp (s + 1) W q R : State a p (s + 1) × (Fin a → Fin p × State p a (s + 1))).2 m).1
      ((dsp (s + 1) W q R : State a p (s + 1) × (Fin a → Fin p × State p a (s + 1))).2 m).2) _
    rw [dspS_snd s W q R m hm']
    exact dec_dsp s _ m _
theorem agree_dec : ∀ (t : ℕ) {a p : ℕ} (tp : Tape) (se : Fin a → CTree p a t) (j : Fin a),
    Agree t (dec t (rseen t tp se) j) (se j)
  | 0, _, _, _, _, _ => trivial
  | 1, _, _, _, se, j => dec0 (se j)
  | t + 2, a, p, tp, se, j => dec_dsp t _ j (se j)
def deepSpace : ℕ → ℕ → ℕ → MType
  | a, p, 0 => ⟨CTree a p 2, inferInstance⟩
  | a, p, k + 1 =>
    letI := (deepSpace p a k).inst
    ⟨Fin a → (deepSpace p a k).carrier, inferInstance⟩
def Deep2 (a p k : ℕ) : Type := (deepSpace a p k).carrier
instance (a p k : ℕ) : MeasurableSpace (Deep2 a p k) := (deepSpace a p k).inst
instance instMSdeepCarrier (a p k : ℕ) : MeasurableSpace (deepSpace a p k).carrier := (deepSpace a p k).inst
noncomputable def deepM : (a p k : ℕ) → Measure (Deep2 a p k)
  | a, p, 0 => (ctreeMeasure a p 2 : Measure (CTree a p 2))
  | a, p, k + 1 => (Measure.pi fun _ : Fin a => deepM p a k : Measure (Fin a → Deep2 p a k))
def merge2 : (k : ℕ) → {a p : ℕ} → CTree a p k → Deep2 a p k → CTree a p (k + 2)
  | 0, _, _, _, D => (D : CTree _ _ 2)
  | k + 1, a, p, S, D =>
    ((((S : (Tape × Fin a) × (Fin a → CTree p a k)).1,
      fun m => merge2 k ((S : (Tape × Fin a) × (Fin a → CTree p a k)).2 m) ((D : Fin a → Deep2 p a k) m)) :
      (Tape × Fin a) × (Fin a → CTree p a (k + 2))) : CTree a p (k + 3))
def split2 : (k : ℕ) → {a p : ℕ} → CTree a p (k + 2) → CTree a p k × Deep2 a p k
  | 0, _, _, R => ((() : CTree _ _ 0), (R : Deep2 _ _ 0))
  | k + 1, a, p, R =>
    (((((R : (Tape × Fin a) × (Fin a → CTree p a (k + 2))).1,
        fun m => (split2 k ((R : (Tape × Fin a) × (Fin a → CTree p a (k + 2))).2 m)).1) :
        (Tape × Fin a) × (Fin a → CTree p a k)) : CTree a p (k + 1)),
     ((fun m => (split2 k ((R : (Tape × Fin a) × (Fin a → CTree p a (k + 2))).2 m)).2 :
        Fin a → Deep2 p a k) : Deep2 a p (k + 1)))
theorem merge_split : ∀ (k : ℕ) {a p : ℕ} (R : CTree a p (k + 2)),
    merge2 k (split2 k R).1 (split2 k R).2 = R
  | 0, _, _, _ => rfl
  | k + 1, a, p, R => by
    show (((((R : (Tape × Fin a) × (Fin a → CTree p a (k + 2))).1,
      fun m => merge2 k (split2 k ((R : (Tape × Fin a) × (Fin a → CTree p a (k + 2))).2 m)).1
        (split2 k ((R : (Tape × Fin a) × (Fin a → CTree p a (k + 2))).2 m)).2) :
        (Tape × Fin a) × (Fin a → CTree p a (k + 2))) : CTree a p (k + 3))) = R
    have : (fun m => merge2 k (split2 k ((R : (Tape × Fin a) × (Fin a → CTree p a (k + 2))).2 m)).1
        (split2 k ((R : (Tape × Fin a) × (Fin a → CTree p a (k + 2))).2 m)).2) =
        (R : (Tape × Fin a) × (Fin a → CTree p a (k + 2))).2 := funext fun m => merge_split k _
    rw [this]; rfl
theorem split_merge : ∀ (k : ℕ) {a p : ℕ} (S : CTree a p k) (D : Deep2 a p k),
    split2 k (merge2 k S D) = (S, D)
  | 0, _, _, _, _ => rfl
  | k + 1, a, p, S, D => by
    have h : ∀ m, split2 k (merge2 k ((S : (Tape × Fin a) × (Fin a → CTree p a k)).2 m)
        ((D : Fin a → Deep2 p a k) m)) = (((S : (Tape × Fin a) × (Fin a → CTree p a k)).2 m),
        ((D : Fin a → Deep2 p a k) m)) := fun m => split_merge k _ _
    show ((((((S : (Tape × Fin a) × (Fin a → CTree p a k)).1,
        fun m => (split2 k (merge2 k ((S : (Tape × Fin a) × (Fin a → CTree p a k)).2 m)
          ((D : Fin a → Deep2 p a k) m))).1) : (Tape × Fin a) × (Fin a → CTree p a k)) : CTree a p (k + 1)),
      ((fun m => (split2 k (merge2 k ((S : (Tape × Fin a) × (Fin a → CTree p a k)).2 m)
          ((D : Fin a → Deep2 p a k) m))).2 : Fin a → Deep2 p a k) : Deep2 a p (k + 1))) = (S, D))
    simp only [h]; rfl
theorem trunc_merge : ∀ (k : ℕ) {a p : ℕ} (S : CTree a p k) (D : Deep2 a p k),
    trunc k (trunc (k + 1) (merge2 k S D)) = S
  | 0, _, _, _, _ => rfl
  | k + 1, a, p, S, D => by
    have h : ∀ m, trunc k (trunc (k + 1) (merge2 k ((S : (Tape × Fin a) × (Fin a → CTree p a k)).2 m)
        ((D : Fin a → Deep2 p a k) m))) = (S : (Tape × Fin a) × (Fin a → CTree p a k)).2 m :=
      fun m => trunc_merge k _ _
    show ((((S : (Tape × Fin a) × (Fin a → CTree p a k)).1,
        fun m => trunc k (trunc (k + 1) (merge2 k ((S : (Tape × Fin a) × (Fin a → CTree p a k)).2 m)
          ((D : Fin a → Deep2 p a k) m)))) : (Tape × Fin a) × (Fin a → CTree p a k)) : CTree a p (k + 1)) = S
    simp only [h]
    rfl
theorem agree_merge : ∀ (k : ℕ) {a p : ℕ} (S S' : CTree a p k) (D : Deep2 a p k),
    Agree k S S' → Agree (k + 2) (merge2 k S D) (merge2 k S' D)
  | 0, _, _, _, _, D, _ => agree_refl 2 D
  | k + 1, _, _, _, _, _, h => ⟨h.1, fun m hm => agree_merge k _ _ _ (h.2 m hm)⟩
theorem meas_merge : ∀ (k : ℕ) {a p : ℕ},
    Measurable (fun z : CTree a p k × Deep2 a p k => merge2 k z.1 z.2)
  | 0, _, _ => measurable_snd
  | k + 1, a, p => by
    have ih := @meas_merge k p a
    have h : Measurable (fun z : ((Tape × Fin a) × (Fin a → CTree p a k)) × (Fin a → Deep2 p a k) =>
        ((z.1.1, fun m => merge2 k (z.1.2 m) (z.2 m)) : (Tape × Fin a) × (Fin a → CTree p a (k + 2)))) :=
      (measurable_fst.comp measurable_fst).prodMk (measurable_pi_lambda _ fun m =>
        Measurable.comp (g := fun z : CTree p a k × Deep2 p a k => merge2 k z.1 z.2)
          (f := fun c : ((Tape × Fin a) × (Fin a → CTree p a k)) × (Fin a → Deep2 p a k) =>
            ((c.1.2 m : CTree p a k), (c.2 m : Deep2 p a k))) ih
          (((measurable_pi_apply m).comp (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_pi_apply m).comp measurable_snd)))
    exact h
theorem meas_split : ∀ (k : ℕ) {a p : ℕ},
    Measurable (fun R : CTree a p (k + 2) => split2 k R)
  | 0, _, _ => measurable_const.prodMk measurable_id
  | k + 1, a, p => by
    have ih := @meas_split k p a
    have hc : ∀ m, Measurable (fun R : (Tape × Fin a) × (Fin a → CTree p a (k + 2)) => split2 k (R.2 m)) :=
      fun m => ih.comp ((measurable_pi_apply m).comp measurable_snd)
    have h : Measurable (fun R : (Tape × Fin a) × (Fin a → CTree p a (k + 2)) =>
        (((R.1, fun m => (split2 k (R.2 m)).1) : (Tape × Fin a) × (Fin a → CTree p a k)),
         (fun m => (split2 k (R.2 m)).2 : Fin a → Deep2 p a k))) :=
      (measurable_fst.prodMk (measurable_pi_lambda _ fun m => measurable_fst.comp (hc m))).prodMk
        (measurable_pi_lambda _ fun m => measurable_snd.comp (hc m))
    exact h
def splitE (k : ℕ) {a p : ℕ} : CTree a p (k + 2) ≃ᵐ CTree a p k × Deep2 a p k where
  toFun := split2 k
  invFun z := merge2 k z.1 z.2
  left_inv R := merge_split k R
  right_inv z := split_merge k z.1 z.2
  measurable_toFun := meas_split k
  measurable_invFun := meas_merge k
theorem finUnif_univ (a : ℕ) : finUnif a Set.univ = if a = 0 then 0 else 1 := by
  unfold finUnif
  rw [Measure.smul_apply, Measure.count_univ]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe, smul_eq_mul]
  split_ifs with h
  · subst h; simp
  · exact ENNReal.inv_mul_cancel (by exact_mod_cast h) (ENNReal.natCast_ne_top a)
instance finUnif_fin (a : ℕ) : IsFiniteMeasure (finUnif a) :=
  ⟨by rw [finUnif_univ]; split_ifs <;> simp⟩
theorem finUnif_prob {a : ℕ} (ha : 0 < a) : IsProbabilityMeasure (finUnif a) :=
  ⟨by rw [finUnif_univ, if_neg (Nat.pos_iff_ne_zero.mp ha)]⟩
theorem ctree_fin : ∀ (a p L : ℕ), IsFiniteMeasure (ctreeMeasure a p L)
  | _, _, 0 => by
    show IsFiniteMeasure (Measure.dirac ())
    infer_instance
  | a, p, L + 1 => by
    haveI := ctree_fin p a L
    show IsFiniteMeasure ((tapeMeasure.prod (finUnif a)).prod (Measure.pi fun _ : Fin a => ctreeMeasure p a L))
    infer_instance
instance (a p L : ℕ) : IsFiniteMeasure (ctreeMeasure a p L) := ctree_fin a p L
theorem ctree_prob : ∀ (L a p : ℕ), 0 < a → 0 < p → IsProbabilityMeasure (ctreeMeasure a p L)
  | 0, _, _, _, _ => by
    show IsProbabilityMeasure (Measure.dirac ())
    infer_instance
  | L + 1, a, p, ha, hp => by
    haveI := ctree_prob L p a hp ha
    haveI := finUnif_prob ha
    show IsProbabilityMeasure ((tapeMeasure.prod (finUnif a)).prod (Measure.pi fun _ : Fin a => ctreeMeasure p a L))
    infer_instance
theorem deep_fin : ∀ (a p k : ℕ), IsFiniteMeasure (deepM a p k)
  | a, p, 0 => by
    show IsFiniteMeasure (ctreeMeasure a p 2)
    infer_instance
  | a, p, k + 1 => by
    haveI := deep_fin p a k
    show IsFiniteMeasure (Measure.pi fun _ : Fin a => deepM p a k)
    infer_instance
instance (a p k : ℕ) : IsFiniteMeasure (deepM a p k) := deep_fin a p k
theorem deep_prob : ∀ (k a p : ℕ), 0 < a → 0 < p → IsProbabilityMeasure (deepM a p k)
  | 0, a, p, ha, hp => by
    show IsProbabilityMeasure (ctreeMeasure a p 2)
    exact ctree_prob 2 a p ha hp
  | k + 1, a, p, ha, hp => by
    haveI := deep_prob k p a hp ha
    show IsProbabilityMeasure (Measure.pi fun _ : Fin a => deepM p a k)
    infer_instance
theorem mp_split : ∀ (k : ℕ) {a p : ℕ},
    MeasurePreserving (split2 (a := a) (p := p) k) (ctreeMeasure a p (k + 2))
      ((ctreeMeasure a p k).prod (deepM a p k))
  | 0, a, p => by
    refine ⟨meas_split 0, ?_⟩
    show Measure.map (fun R : CTree a p 2 => ((() : CTree a p 0), (R : Deep2 a p 0))) (ctreeMeasure a p 2) =
      (Measure.dirac ()).prod (ctreeMeasure a p 2)
    rw [Measure.dirac_prod]
  | k + 1, a, p => by
    have ih := @mp_split k p a
    have h1 : MeasurePreserving
        (fun R : (Tape × Fin a) × (Fin a → CTree p a (k + 2)) => (R.1, fun m => split2 k (R.2 m)))
        ((tapeMeasure.prod (finUnif a)).prod (Measure.pi fun _ : Fin a => ctreeMeasure p a (k + 2)))
        ((tapeMeasure.prod (finUnif a)).prod (Measure.pi fun _ : Fin a =>
          (ctreeMeasure p a k).prod (deepM p a k))) :=
      (MeasurePreserving.id _).prod (measurePreserving_pi _ _ fun _ => ih)
    have h2 := (MeasurePreserving.id (tapeMeasure.prod (finUnif a))).prod
      (measurePreserving_arrowProdEquivProdArrow (CTree p a k) (Deep2 p a k) (Fin a)
        (fun _ => ctreeMeasure p a k) (fun _ => deepM p a k))
    have h3 := (measurePreserving_prodAssoc (tapeMeasure.prod (finUnif a))
      (Measure.pi fun _ : Fin a => ctreeMeasure p a k) (Measure.pi fun _ : Fin a => deepM p a k)).symm
    have h := h3.comp (h2.comp h1)
    exact h
noncomputable def thetaInv {S : Type} (t : ℕ) {a p : ℕ} :
    (S × (Tape × (Fin a → CTree p a t))) × (Fin a → Deep2 p a t) → S × (Tape × (Fin a → CTree p a (t + 2))) :=
  fun w => (w.1.1, (w.1.2.1, fun j => merge2 t (w.1.2.2 j) (w.2 j)))
noncomputable def thetaE {S : Type} [MeasurableSpace S] (t : ℕ) {a p : ℕ} :
    (S × (Tape × (Fin a → CTree p a t))) × (Fin a → Deep2 p a t) ≃ᵐ S × (Tape × (Fin a → CTree p a (t + 2))) :=
  MeasurableEquiv.prodAssoc.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl S)
      (MeasurableEquiv.prodAssoc.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Tape)
        ((MeasurableEquiv.arrowProdEquivProdArrow (CTree p a t) (Deep2 p a t) (Fin a)).symm.trans
          (MeasurableEquiv.piCongrRight fun _ => (splitE t).symm)))))
theorem thetaE_apply {S : Type} [MeasurableSpace S] (t : ℕ) {a p : ℕ}
    (w : (S × (Tape × (Fin a → CTree p a t))) × (Fin a → Deep2 p a t)) :
    thetaE t w = thetaInv t w := rfl
theorem mp_theta {S : Type} [MeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ] (t : ℕ) {a p : ℕ} :
    MeasurePreserving (thetaE (S := S) t (a := a) (p := p))
      ((μ.prod (tapeMeasure.prod (Measure.pi fun _ : Fin a => ctreeMeasure p a t))).prod
        (Measure.pi fun _ : Fin a => deepM p a t))
      (μ.prod (rootMeasure a p t)) := by
  have hs : MeasurePreserving (fun z : Fin a → CTree p a t × Deep2 p a t => fun j => merge2 t (z j).1 (z j).2)
      (Measure.pi fun _ => (ctreeMeasure p a t).prod (deepM p a t))
      (Measure.pi fun _ => ctreeMeasure p a (t + 2)) :=
    measurePreserving_pi _ _ fun _ => (mp_split t).symm (splitE t)
  have h4 := (measurePreserving_arrowProdEquivProdArrow (CTree p a t) (Deep2 p a t) (Fin a)
        (fun _ => ctreeMeasure p a t) (fun _ => deepM p a t)).symm
  have h5 := (MeasurePreserving.id tapeMeasure).prod (hs.comp h4)
  have h6 := h5.comp (measurePreserving_prodAssoc tapeMeasure
    (Measure.pi fun _ : Fin a => ctreeMeasure p a t) (Measure.pi fun _ : Fin a => deepM p a t))
  have h7 := ((MeasurePreserving.id μ).prod h6).comp (measurePreserving_prodAssoc μ
    (tapeMeasure.prod (Measure.pi fun _ : Fin a => ctreeMeasure p a t)) (Measure.pi fun _ : Fin a => deepM p a t))
  exact h7
end AutomaticSelfReduction.Lifting.CK
open MeasureTheory
namespace AutomaticSelfReduction.Lifting.CK
open AutomaticSelfReduction.Lifting
theorem meas_rule_set {S : Type} [MeasurableSpace S] {L : Type} {Δ δ T : ℕ}
    (A : Algorithm S L Δ δ T) {α : Type*} [MeasurableSpace α] {f : α → S} {g : α → State Δ δ T}
    {h : α → Fin Δ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) (ℓ : L) :
    MeasurableSet {x | A.rule (f x) (g x) (h x) = ℓ} := by
  have : {x | A.rule (f x) (g x) (h x) = ℓ} =
      ⋃ i : Fin Δ, h ⁻¹' {i} ∩ (fun x => (f x, g x)) ⁻¹' {y : S × State Δ δ T | A.rule y.1 y.2 i = ℓ} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro hx; exact ⟨h x, rfl, hx⟩
    · rintro ⟨i, hi, hx⟩; rw [hi]; exact hx
  rw [this]
  exact MeasurableSet.iUnion fun i =>
    (hh (measurableSet_singleton i)).inter ((hf.prodMk hg) (A.measurable_rule i ℓ))
section
variable {S : Type} [MeasurableSpace S] {L : Type} {Δ δ t : ℕ}
def lam (A : Algorithm S L Δ δ (t + 1)) (j : Fin δ) (sx : S × State δ Δ t) (d : Deep2 Δ δ t) : L :=
  A.rule sx.1 (dsp t sx.2 j (merge2 t (dec t sx.2 j) d))
    ((merge2 t (dec t sx.2 j) d : (Tape × Fin Δ) × (Fin Δ → CTree δ Δ (t + 1))).1.2)
theorem meas_lam (A : Algorithm S L Δ δ (t + 1)) (j : Fin δ) (ℓ : L) :
    MeasurableSet {w : (S × State δ Δ t) × Deep2 Δ δ t | lam A j w.1 w.2 = ℓ} := by
  have hM : Measurable (fun w : (S × State δ Δ t) × Deep2 Δ δ t => merge2 t (dec t w.1.2 j) w.2) :=
    (meas_merge t).comp (((meas_dec t j).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hM' : Measurable (fun w : (S × State δ Δ t) × Deep2 Δ δ t =>
      (merge2 t (dec t w.1.2 j) w.2 : (Tape × Fin Δ) × (Fin Δ → CTree δ Δ (t + 1)))) := hM
  exact meas_rule_set A (measurable_fst.comp measurable_fst)
    ((meas_dsp t).comp ((measurable_snd.comp measurable_fst).prodMk (measurable_const.prodMk hM)))
    (measurable_snd.comp (measurable_fst.comp hM')) ℓ
noncomputable def pK (A : Algorithm S L Δ δ (t + 1)) (sx : S × State δ Δ t) (j : Fin δ) (ℓ : L) : ℝ :=
  (deepM Δ δ t {d | lam A j sx d = ℓ}).toReal
theorem meas_pK (A : Algorithm S L Δ δ (t + 1)) (j : Fin δ) (ℓ : L) :
    Measurable (fun z : S × State δ Δ t => pK A z j ℓ) :=
  ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left (meas_lam A j ℓ))
theorem pK_prob [Fintype L] [DecidableEq L] (hdeg : δ = 0 ∨ 0 < Δ) (A : Algorithm S L Δ δ (t + 1))
    (sx : S × State δ Δ t) : IsProbVectors (pK A sx) := by
  refine ⟨fun _ _ => ENNReal.toReal_nonneg, fun j => ?_⟩
  have hδ : 0 < δ := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hΔ : 0 < Δ := hdeg.resolve_left (Nat.pos_iff_ne_zero.mp hδ)
  haveI := deep_prob t Δ δ hΔ hδ
  unfold pK
  rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  have hm : ∀ ℓ ∈ (Finset.univ : Finset L),
      MeasurableSet ((fun d => lam A j sx d) ⁻¹' {ℓ}) := fun ℓ _ =>
    measurable_prodMk_left (meas_lam A j ℓ)
  have := sum_measure_preimage_singleton (μ := deepM Δ δ t) Finset.univ hm
  simp only [Finset.coe_univ, Set.preimage_univ, measure_univ] at this
  have e : ∀ ℓ, {d | lam A j sx d = ℓ} = (fun d => lam A j sx d) ⁻¹' {ℓ} := fun ℓ => rfl
  simp only [e, this, ENNReal.toReal_one]
end
section
variable {S : Type} [MeasurableSpace S] {L : Type} [Fintype L] [DecidableEq L] {Δ δ t : ℕ}
theorem clabel_merge (A : Algorithm S L Δ δ (t + 1)) (s : S) (tp : Tape)
    (se : Fin δ → CTree Δ δ t) (d : Fin δ → Deep2 Δ δ t) (j : Fin δ) :
    clabel A s tp (fun j => merge2 t (se j) (d j)) j = lam A j (s, rseen t tp se) (d j) := by
  have hx : rstate t tp (fun j => merge2 t (se j) (d j)) = rseen t tp se := by
    rw [rstate_eq]; congr 1; funext j; exact trunc_merge t _ _
  have hag : Agree (t + 2) (merge2 t (dec t (rseen t tp se) j) (d j)) (merge2 t (se j) (d j)) :=
    agree_merge t _ _ _ (agree_dec t tp se j)
  unfold clabel lam
  rw [hx]
  simp only
  rw [agree_dsp t _ j _ _ hag]
  have h1 := hag.1
  rw [h1]
theorem inner_eq (hdeg : δ = 0 ∨ 0 < Δ) (A : Algorithm S L Δ δ (t + 1)) (sx : S × State δ Δ t)
    (G : (Fin δ → L) → ENNReal) :
    ∫⁻ d, G (fun j => lam A j sx (d j)) ∂(Measure.pi fun _ : Fin δ => deepM Δ δ t) =
      ∑ Z : Fin δ → L, ENNReal.ofReal (tupleProb (pK A sx) Z) * G Z := by
  have hset : ∀ Z : Fin δ → L, MeasurableSet (Set.pi Set.univ fun j => {dd | lam A j sx dd = Z j}) :=
    fun Z => MeasurableSet.univ_pi fun j => measurable_prodMk_left (meas_lam A j (Z j))
  have hpt : ∀ d : Fin δ → Deep2 Δ δ t, G (fun j => lam A j sx (d j)) =
      ∑ Z : Fin δ → L, (Set.pi Set.univ fun j => {dd | lam A j sx dd = Z j}).indicator (fun _ => G Z) d := by
    intro d
    rw [Finset.sum_eq_single (fun j => lam A j sx (d j))]
    · rw [Set.indicator_of_mem]
      intro j _; rfl
    · intro Z _ hZ
      rw [Set.indicator_of_notMem]
      intro hd; apply hZ; funext j; exact (hd j (Set.mem_univ j)).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hpt]
  rw [lintegral_finset_sum _ (fun Z _ => measurable_const.indicator (hset Z))]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [lintegral_indicator_const (hset Z), Measure.pi_pi, mul_comm]
  congr 1
  unfold tupleProb pK
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
theorem mD_univ (hdeg : δ = 0 ∨ 0 < Δ) :
    (Measure.pi fun _ : Fin δ => deepM Δ δ t) Set.univ = 1 := by
  rw [← Set.pi_univ, Measure.pi_pi]
  refine Finset.prod_eq_one fun j _ => ?_
  have hδ : 0 < δ := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hΔ : 0 < Δ := hdeg.resolve_left (Nat.pos_iff_ne_zero.mp hδ)
  haveI := deep_prob t Δ δ hΔ hδ
  exact measure_univ
theorem canon_kernel_main (μ : Measure S) [IsProbabilityMeasure μ] (hdeg : δ = 0 ∨ 0 < Δ)
    (A : Algorithm S L Δ δ (t + 1)) :
    ∃ p : S → State δ Δ t → Fin δ → L → ℝ,
      (∀ s x, IsProbVectors (p s x)) ∧
      (∀ j ℓ, Measurable (fun z : S × State δ Δ t => p z.1 z.2 j ℓ)) ∧
      ∀ F : S → State δ Δ t → (Fin δ → L) → ENNReal,
        (∀ Z, Measurable (fun z : S × State δ Δ t => F z.1 z.2 Z)) →
        ∫⁻ z, F z.1 (rstate t z.2.1 z.2.2) (fun j => clabel A z.1 z.2.1 z.2.2 j)
            ∂(μ.prod (rootMeasure δ Δ t)) =
        ∫⁻ z, ∑ Z : Fin δ → L, ENNReal.ofReal (tupleProb (p z.1 (rstate t z.2.1 z.2.2)) Z) *
            F z.1 (rstate t z.2.1 z.2.2) Z ∂(μ.prod (rootMeasure δ Δ t)) := by
  refine ⟨fun s x => pK A (s, x), fun s x => pK_prob hdeg A (s, x), fun j ℓ => meas_pK A j ℓ, ?_⟩
  intro F hF
  have hmp := mp_theta (S := S) μ t (a := δ) (p := Δ)
  set mU := μ.prod (tapeMeasure.prod (Measure.pi fun _ : Fin δ => ctreeMeasure Δ δ t))
  set mD := Measure.pi fun _ : Fin δ => deepM Δ δ t
  have hxU : Measurable (fun u : S × (Tape × (Fin δ → CTree Δ δ t)) => (u.1, rseen t u.2.1 u.2.2)) :=
    measurable_fst.prodMk ((meas_rseen t).comp measurable_snd)
  set G : S × (Tape × (Fin δ → CTree Δ δ t)) → ENNReal := fun u =>
    ∑ Z : Fin δ → L, ENNReal.ofReal (tupleProb (pK A (u.1, rseen t u.2.1 u.2.2)) Z) *
      F u.1 (rseen t u.2.1 u.2.2) Z with hGdef
  have hGm : Measurable G := by
    refine Finset.measurable_sum _ fun Z _ => ?_
    refine Measurable.mul ?_ ((hF Z).comp hxU)
    refine ENNReal.measurable_ofReal.comp ?_
    unfold tupleProb
    exact Finset.measurable_prod _ fun j _ => (meas_pK A j (Z j)).comp hxU
  rw [← hmp.lintegral_comp_emb (thetaE t).measurableEmbedding,
    ← hmp.lintegral_comp_emb (thetaE t).measurableEmbedding]
  have hL : ∀ w : (S × (Tape × (Fin δ → CTree Δ δ t))) × (Fin δ → Deep2 Δ δ t),
      (fun z : S × (Tape × (Fin δ → CTree Δ δ (t + 2))) =>
        F z.1 (rstate t z.2.1 z.2.2) (fun j => clabel A z.1 z.2.1 z.2.2 j)) (thetaE t w) =
      F w.1.1 (rseen t w.1.2.1 w.1.2.2) (fun j => lam A j (w.1.1, rseen t w.1.2.1 w.1.2.2) (w.2 j)) := by
    intro w
    rw [thetaE_apply]
    simp only [thetaInv]
    have hx : rstate t w.1.2.1 (fun j => merge2 t (w.1.2.2 j) (w.2 j)) = rseen t w.1.2.1 w.1.2.2 := by
      rw [rstate_eq]; congr 1; funext j; exact trunc_merge t _ _
    rw [hx]
    congr 1
    funext j
    exact clabel_merge A w.1.1 w.1.2.1 w.1.2.2 w.2 j
  have hR : ∀ w : (S × (Tape × (Fin δ → CTree Δ δ t))) × (Fin δ → Deep2 Δ δ t),
      (fun z : S × (Tape × (Fin δ → CTree Δ δ (t + 2))) =>
        ∑ Z : Fin δ → L, ENNReal.ofReal (tupleProb (pK A (z.1, rstate t z.2.1 z.2.2)) Z) *
            F z.1 (rstate t z.2.1 z.2.2) Z) (thetaE t w) = G w.1 := by
    intro w
    rw [thetaE_apply]
    simp only [thetaInv, hGdef]
    have hx : rstate t w.1.2.1 (fun j => merge2 t (w.1.2.2 j) (w.2 j)) = rseen t w.1.2.1 w.1.2.2 := by
      rw [rstate_eq]; congr 1; funext j; exact trunc_merge t _ _
    rw [hx]
  simp_rw [hL, hR]
  have hHm : Measurable (fun w : (S × (Tape × (Fin δ → CTree Δ δ t))) × (Fin δ → Deep2 Δ δ t) =>
      F w.1.1 (rseen t w.1.2.1 w.1.2.2) (fun j => lam A j (w.1.1, rseen t w.1.2.1 w.1.2.2) (w.2 j))) := by
    have hrep : (fun w : (S × (Tape × (Fin δ → CTree Δ δ t))) × (Fin δ → Deep2 Δ δ t) =>
        F w.1.1 (rseen t w.1.2.1 w.1.2.2) (fun j => lam A j (w.1.1, rseen t w.1.2.1 w.1.2.2) (w.2 j))) =
        fun w => ∑ Z : Fin δ → L, {w : (S × (Tape × (Fin δ → CTree Δ δ t))) × (Fin δ → Deep2 Δ δ t) |
          ∀ j, lam A j (w.1.1, rseen t w.1.2.1 w.1.2.2) (w.2 j) = Z j}.indicator
          (fun w => F w.1.1 (rseen t w.1.2.1 w.1.2.2) Z) w := by
      funext w
      rw [Finset.sum_eq_single (fun j => lam A j (w.1.1, rseen t w.1.2.1 w.1.2.2) (w.2 j))]
      · rw [Set.indicator_of_mem]; intro j; rfl
      · intro Z _ hZ
        rw [Set.indicator_of_notMem]
        intro hd; apply hZ; funext j; exact (hd j).symm
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrep]
    refine Finset.measurable_sum _ fun Z _ => Measurable.indicator ((hF Z).comp (hxU.comp measurable_fst)) ?_
    have : {w : (S × (Tape × (Fin δ → CTree Δ δ t))) × (Fin δ → Deep2 Δ δ t) |
          ∀ j, lam A j (w.1.1, rseen t w.1.2.1 w.1.2.2) (w.2 j) = Z j} =
        ⋂ j, (fun w : (S × (Tape × (Fin δ → CTree Δ δ t))) × (Fin δ → Deep2 Δ δ t) =>
          ((w.1.1, rseen t w.1.2.1 w.1.2.2), w.2 j)) ⁻¹'
          {w : (S × State δ Δ t) × Deep2 Δ δ t | lam A j w.1 w.2 = Z j} := by
      ext w; simp
    rw [this]
    exact MeasurableSet.iInter fun j =>
      ((hxU.comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)) (meas_lam A j (Z j))
  rw [lintegral_prod _ hHm.aemeasurable, lintegral_prod (fun a => G a.1) (hGm.comp measurable_fst).aemeasurable]
  refine lintegral_congr fun u => ?_
  simp only
  rw [inner_eq hdeg A (u.1, rseen t u.2.1 u.2.2) (fun Y => F u.1 (rseen t u.2.1 u.2.2) Y),
    lintegral_const, mD_univ hdeg, mul_one]
end
end AutomaticSelfReduction.Lifting.CK
open AutomaticSelfReduction.Lifting AutomaticSelfReduction.Lifting.CK in
theorem solution {S : Type} [MeasurableSpace S] {L : Type} {Δ δ t : ℕ}
    (A : Algorithm S L Δ δ (t + 1)) :
    Measurable (fun R : Tape × (Fin δ → CTree Δ δ (t + 2)) => rstate t R.1 R.2) ∧
    ∀ (j : Fin δ) (ℓ : L),
      MeasurableSet {z : S × (Tape × (Fin δ → CTree Δ δ (t + 2))) | clabel A z.1 z.2.1 z.2.2 j = ℓ} := by
  refine ⟨meas_rstate t, fun j ℓ => ?_⟩
  have hc : Measurable (fun z : S × (Tape × (Fin δ → CTree Δ δ (t + 2))) => z.2.2 j) :=
    (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  have hc' : Measurable (fun z : S × (Tape × (Fin δ → CTree Δ δ (t + 2))) =>
      (z.2.2 j : (Tape × Fin Δ) × (Fin Δ → CTree δ Δ (t + 1)))) := hc
  exact meas_rule_set A measurable_fst
    ((meas_dsp t).comp (((meas_rstate t).comp measurable_snd).prodMk (measurable_const.prodMk hc)))
    (measurable_snd.comp (measurable_fst.comp hc')) ℓ
