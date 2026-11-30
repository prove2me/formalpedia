-- Prove2me | Definitions.hex_25.hex_3d.Def_ZLIPPadding_Padding_Red_B
-- name    : ZLIPPadding_Padding_Red_B
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:58:12.620056+00:00
-- url     : https://prove2.me/theorems/253d4826-31b1-5ed5-81e8-4fd7fd57ded8
-- title:
--   Dimension padding (Thm 7.1): correctness of the event-loop program
-- statement:
--   Correctness of the event-loop bit-machine program used for the three reductions of Theorem 7.1. A polynomial-time controller $c:\{0,1\}^*\to\{0,1\}^*$, compiled from a TM2 machine, is run repeatedly; each output is dispatched as a halt, an oracle query, an inlined call of the randomizer or of the dimension selector, a fair coin, or a binary-to-unary conversion, and the result is appended to the framed state for the next invocation. The main results state that, for every oracle, the output law of the program after $T$ steps equals the law of the abstract event loop, every run halts within $T=1+e\cdot c\,(t(S)+S+F+1)(S+1)$ steps (with $e$ events, sizes at most $S$, foreign fuel at most $F$), and the structural bit cost obeys the trace bound.
--
--   **Formalization Note** Supporting library module (definitions together with their proofs), one of five units whose union proves Theorem 7.1 (`ZLIPPadding.Padding.dimension_padding_reduction`) in the platform's bit-machine model.
-- source:
--   S. Jiang, On ZLIP: Combinatorial Structures and Reduction to sqrt(n)-ZSVP, Section 7 (dimension padding), Theorem 7.1 and its proof (Sections 7.1-7.6); this unit is part of the machine-checked proof of the platform theorem ZLIPPadding.Padding.dimension_padding_reduction.

import Definitions.hex_19.hex_bd.Def_ZLIPPadding_Padding_Red_A
section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ZLIPPadding.Padding.ZL
open ZLIPPadding.Padding
noncomputable section
open Classical
variable {P : Program} {A : Oracle}
def RunsTo (P : Program) (A : Oracle) (R : Set LV) (v : LV) (T : ℕ) (μ : PMF LV) : Prop :=
  (∀ t, T ≤ t → kexec (lstep P A) R t v = μ) ∧ ∀ v' ∈ μ.support, KStopped (lstep P A) R v'
theorem RunsTo.mono {R : Set LV} {v : LV} {T T' : ℕ} {μ : PMF LV} (h : RunsTo P A R v T μ)
    (hT : T ≤ T') : RunsTo P A R v T' μ :=
  ⟨fun t ht => h.1 t (le_trans hT ht), h.2⟩
theorem RunsTo.ofReaches {R : Set LV} {v v' : LV} {T : ℕ} (h : Reaches P A R v T v') :
    RunsTo P A R v T (PMF.pure v') :=
  ⟨h.1, fun x hx => by rw [PMF.support_pure] at hx; subst hx; exact h.2⟩
theorem RunsTo.stop {R : Set LV} {v : LV} (h : KStopped (lstep P A) R v) :
    RunsTo P A R v 0 (PMF.pure v) := RunsTo.ofReaches (Reaches.stop h)
theorem RunsTo.seq {R R1 : Set LV} {v : LV} {T1 T2 : ℕ} {μ : PMF LV} {κ : LV → PMF LV}
    (hR : R ⊆ R1) (h1 : RunsTo P A R1 v T1 μ) (h2 : ∀ v' ∈ μ.support, RunsTo P A R v' T2 (κ v')) :
    RunsTo P A R v (T1 + T2) (μ.bind κ) := by
  refine ⟨fun t ht => ?_, fun x hx => ?_⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [show T1 + T2 + d = T1 + (T2 + d) by omega]
    rw [kexec_split hR T1 (T2 + d) v (by unfold KAllStopped; rw [h1.1 T1 le_rfl]; exact h1.2)
      (by
        rw [h1.1 T1 le_rfl]
        intro a' ha'
        unfold KAllStopped
        rw [(h2 a' ha').1 (T2 + d) (by omega)]
        exact (h2 a' ha').2)]
    rw [h1.1 T1 le_rfl]
    exact pmf_bind_congr _ _ _ fun a' ha' => (h2 a' ha').1 (T2 + d) (by omega)
  · rw [PMF.mem_support_bind_iff] at hx
    obtain ⟨a', ha', hx⟩ := hx
    exact (h2 a' ha').2 x hx
theorem RunsTo.widen {R R1 : Set LV} {v : LV} {T : ℕ} {μ : PMF LV} (hR : R ⊆ R1)
    (h : RunsTo P A R1 v T μ) (hst : ∀ v' ∈ μ.support, KStopped (lstep P A) R v') :
    RunsTo P A R v T μ := by
  refine ⟨fun t ht => ?_, hst⟩
  rw [kexec_shrink hR t v (by rw [h.1 t ht]; exact hst)]
  exact h.1 t ht
theorem RunsTo.step {R : Set LV} {v : LV} {T : ℕ} {μ0 : PMF LV} {κ : LV → PMF LV} (hv : v ∉ R)
    (h0 : lstep P A v = μ0) (h : ∀ v' ∈ μ0.support, RunsTo P A R v' T (κ v')) :
    RunsTo P A R v (T + 1) (μ0.bind κ) := by
  refine ⟨fun t ht => ?_, fun x hx => ?_⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [show T + 1 + d = (T + d) + 1 by omega, kexec_succ, kstep_of_not_mem hv, h0]
    exact pmf_bind_congr _ _ _ fun a' ha' => (h a' ha').1 (T + d) (by omega)
  · rw [PMF.mem_support_bind_iff] at hx
    obtain ⟨a', ha', hx⟩ := hx
    exact (h a' ha').2 x hx
theorem RunsTo.congr {R : Set LV} {v : LV} {T : ℕ} {μ μ' : PMF LV} (h : RunsTo P A R v T μ)
    (he : μ = μ') : RunsTo P A R v T μ' := he ▸ h
theorem eval_mono : ∀ (f : ℕ) (s : Stmt) (T : Tapes) (r : Out × ℕ),
    s.eval f T = some r → s.eval (f + 1) T = some r := by
  intro f
  induction f using Nat.strong_induction_on with
  | _ f IHf =>
  intro s
  induction s with
  | skip => intro T r h; simpa [Stmt.eval] using h
  | push => intro T r h; simpa [Stmt.eval] using h
  | goto => intro T r h; simpa [Stmt.eval] using h
  | halt => intro T r h; simpa [Stmt.eval] using h
  | br r se s0 s1 ihe ih0 ih1 =>
    intro T o h
    simp only [Stmt.eval] at h ⊢
    rcases hT : T r with _ | ⟨b, w⟩
    · simp only [hT] at h ⊢
      rcases he : se.eval f T with _ | r1
      · rw [he] at h; simp at h
      · rw [he] at h; rw [ihe T r1 he]; exact h
    · cases b
      · simp only [hT] at h ⊢
        rcases he : s0.eval f (Function.update T r w) with _ | r1
        · rw [he] at h; simp at h
        · rw [he] at h; rw [ih0 _ r1 he]; exact h
      · simp only [hT] at h ⊢
        rcases he : s1.eval f (Function.update T r w) with _ | r1
        · rw [he] at h; simp at h
        · rw [he] at h; rw [ih1 _ r1 he]; exact h
  | seq s t ihs iht =>
    intro T o h
    simp only [Stmt.eval] at h ⊢
    rcases hs : s.eval f T with _ | ⟨o1, k1⟩
    · rw [hs] at h; simp at h
    · rw [hs] at h; rw [ihs T _ hs]
      cases o1 with
      | next T' =>
        simp only at h ⊢
        rcases ht : t.eval f T' with _ | r2
        · rw [ht] at h; simp at h
        · rw [ht] at h; rw [iht T' r2 ht]; exact h
      | jump => exact h
      | halted => exact h
  | loop r x0 x1 s0 s1 ih0 ih1 =>
    intro T o h
    cases f with
    | zero => simp [Stmt.eval] at h
    | succ f =>
    have IH := IHf f (Nat.lt_succ_self f)
    simp only [Stmt.eval] at h ⊢
    rcases hT : T r with _ | ⟨b, w⟩
    · rw [hT] at h; exact h
    · rw [hT] at h
      by_cases hx : (if b then x1 else x0) = true
      · simp only [hx, ↓reduceIte] at h ⊢; exact h
      · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rcases hb : (if b then s1 else s0).eval f (Function.update T r w) with _ | ⟨o1, k1⟩
        · rw [hb] at h; simp at h
        · rw [hb] at h; rw [IH _ _ _ hb]
          cases o1 with
          | next T' =>
            simp only at h ⊢
            rcases hl : (Stmt.loop r x0 x1 s0 s1).eval f T' with _ | r2
            · rw [hl] at h; simp at h
            · rw [hl] at h
              have h3 := IH _ _ r2 hl
              simp only [Stmt.eval] at h3
              rw [h3]; exact h
          | jump => exact h
          | halted => exact h
theorem eval_mono' {f f' : ℕ} {s : Stmt} {T : Tapes} {r : Out × ℕ} (h : s.eval f T = some r)
    (hf : f ≤ f') : s.eval f' T = some r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hf
  clear hf
  induction d with
  | zero => exact h
  | succ d ih => exact eval_mono _ _ _ _ ih
def Evals (s : Stmt) (T : Tapes) (o : Out) (k : ℕ) : Prop := ∃ f, s.eval f T = some (o, k)
theorem Evals.seq_next {s t : Stmt} {T T' : Tapes} {o : Out} {k1 k2 : ℕ}
    (h1 : Evals s T (.next T') k1) (h2 : Evals t T' o k2) :
    Evals (.seq s t) T (o.shift s.len) (k2 + k1) := by
  obtain ⟨f1, h1⟩ := h1; obtain ⟨f2, h2⟩ := h2
  refine ⟨max f1 f2, ?_⟩
  simp only [Stmt.eval]
  rw [eval_mono' h1 (le_max_left _ _)]
  simp only
  rw [eval_mono' h2 (le_max_right _ _)]
  rfl
theorem Evals.seq_jump {s t : Stmt} {T : Tapes} {j : ℕ} {T' : Tapes} {k1 : ℕ}
    (h1 : Evals s T (.jump j T') k1) : Evals (.seq s t) T (.jump j T') k1 := by
  obtain ⟨f1, h1⟩ := h1
  exact ⟨f1, by simp only [Stmt.eval]; rw [h1]⟩
theorem Evals.seq_halted {s t : Stmt} {T : Tapes} {r off : ℕ} {T' : Tapes} {k1 : ℕ}
    (h1 : Evals s T (.halted r off T') k1) : Evals (.seq s t) T (.halted r off T') k1 := by
  obtain ⟨f1, h1⟩ := h1
  exact ⟨f1, by simp only [Stmt.eval]; rw [h1]⟩
def mvRev (s d : ℕ) : Stmt := .loop s false false (.push d false) (.push d true)
theorem mvRev_evals {s d : ℕ} (hsd : s ≠ d) : ∀ (w : Bits) (T : Tapes), T s = w →
    Evals (mvRev s d) T
      (.next (Function.update (Function.update T s []) d (w.reverse ++ T d))) (3 * w.length + 1) := by
  intro w
  induction w with
  | nil =>
    intro T hT
    refine ⟨1, ?_⟩
    simp only [mvRev, Stmt.eval, hT]
    congr 3
    funext i
    by_cases hi : i = d
    · subst hi; simp
    · rw [Function.update_of_ne hi]
      by_cases hi' : i = s
      · subst hi'; simp [hT]
      · rw [Function.update_of_ne hi']
  | cons b w ih =>
    intro T hT
    set T1 := Function.update (Function.update T s w) d (b :: T d) with hT1
    have h1 : T1 s = w := by rw [hT1, Function.update_of_ne hsd]; simp
    obtain ⟨f, hf⟩ := ih T1 h1
    refine ⟨f + 1, ?_⟩
    have hd : Function.update T s w d = T d := Function.update_of_ne (Ne.symm hsd) _ _
    cases b <;>
    · simp only [mvRev, Stmt.eval, hT, Bool.false_eq_true, ↓reduceIte, hd]
      simp only [mvRev] at hf
      rw [show Function.update (Function.update T s w) d _ = T1 from rfl, hf]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      refine ⟨?_, by simp; ring⟩
      congr 1
      funext i
      by_cases hi : i = d
      · subst hi; simp [hT1]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
        by_cases hi' : i = s
        · subst hi'; simp
        · rw [Function.update_of_ne hi', Function.update_of_ne hi', hT1,
            Function.update_of_ne hi, Function.update_of_ne hi']
def clr (r : ℕ) : Stmt := .loop r false false .skip .skip
theorem clr_evals (r : ℕ) : ∀ (w : Bits) (T : Tapes), T r = w →
    Evals (clr r) T (.next (Function.update T r [])) (2 * w.length + 1) := by
  intro w
  induction w with
  | nil =>
    intro T hT
    refine ⟨1, ?_⟩
    simp only [clr, Stmt.eval, hT]
    congr 3
    funext i
    by_cases hi : i = r
    · subst hi; simp [hT]
    · rw [Function.update_of_ne hi]
  | cons b w ih =>
    intro T hT
    obtain ⟨f, hf⟩ := ih (Function.update T r w) (by simp)
    refine ⟨f + 1, ?_⟩
    cases b <;>
    · simp only [clr, Stmt.eval, hT, Bool.false_eq_true, ↓reduceIte]
      simp only [clr] at hf
      rw [hf]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Function.update_idem]
      refine ⟨trivial, by simp; ring⟩
theorem Evals.skip (T : Tapes) : Evals .skip T (.next T) 0 := ⟨0, by simp [Stmt.eval]⟩
theorem Evals.push (r : ℕ) (b : Bool) (T : Tapes) :
    Evals (.push r b) T (.next (Function.update T r (b :: T r))) 1 := ⟨0, by simp [Stmt.eval]⟩
theorem Evals.halt (r : ℕ) (T : Tapes) : Evals (.halt r) T (.halted r 0 T) 1 := ⟨0, by simp [Stmt.eval]⟩
theorem Evals.goto (j : ℕ) (T : Tapes) : Evals (.goto j) T (.jump j T) 1 := ⟨0, by simp [Stmt.eval]⟩
theorem Evals.br_nil {r : ℕ} {se s0 s1 : Stmt} {T : Tapes} (hT : T r = []) {o : Out} {k : ℕ}
    (h : Evals se T o k) :
    Evals (.br r se s0 s1) T (match o with | .next T' => .next T' | o => o.shift 1)
      (match o with | .next _ => k + 2 | _ => k + 1) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, ?_⟩
  simp only [Stmt.eval, hT, hf, Option.map_some]
  cases o <;> rfl
theorem Evals.br_zero {r : ℕ} {se s0 s1 : Stmt} {T : Tapes} {w : Bits} (hT : T r = false :: w)
    {o : Out} {k : ℕ} (h : Evals s0 (Function.update T r w) o k) :
    Evals (.br r se s0 s1) T (match o with | .next T' => .next T' | o => o.shift (2 + se.len))
      (match o with | .next _ => k + 2 | _ => k + 1) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, ?_⟩
  simp only [Stmt.eval, hT, hf, Option.map_some]
  cases o <;> rfl
theorem Evals.br_one {r : ℕ} {se s0 s1 : Stmt} {T : Tapes} {w : Bits} (hT : T r = true :: w)
    {o : Out} {k : ℕ} (h : Evals s1 (Function.update T r w) o k) :
    Evals (.br r se s0 s1) T (o.shift (3 + se.len + s0.len)) (k + 1) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, ?_⟩
  simp only [Stmt.eval, hT, hf, Option.map_some]
theorem Evals.loop_nil {r : ℕ} {x0 x1 : Bool} {s0 s1 : Stmt} {T : Tapes} (hT : T r = []) :
    Evals (.loop r x0 x1 s0 s1) T (.next T) 1 := ⟨1, by simp only [Stmt.eval, hT]⟩
theorem Evals.loop_exit {r : ℕ} {x0 x1 : Bool} {s0 s1 : Stmt} {T : Tapes} {b : Bool} {w : Bits}
    (hT : T r = b :: w) (hx : (if b then x1 else x0) = true) :
    Evals (.loop r x0 x1 s0 s1) T (.next (Function.update T r w)) 1 :=
  ⟨1, by simp only [Stmt.eval, hT, hx, ↓reduceIte]⟩
theorem Evals.loop_next {r : ℕ} {x0 x1 : Bool} {s0 s1 : Stmt} {T : Tapes} {b : Bool} {w : Bits}
    (hT : T r = b :: w) (hx : (if b then x1 else x0) = false) {T' : Tapes} {k k' : ℕ} {o : Out}
    (hb : Evals (if b then s1 else s0) (Function.update T r w) (.next T') k)
    (hl : Evals (.loop r x0 x1 s0 s1) T' o k') :
    Evals (.loop r x0 x1 s0 s1) T o (k' + k + 2) := by
  obtain ⟨f1, h1⟩ := hb; obtain ⟨f2, h2⟩ := hl
  refine ⟨max f1 f2 + 1, ?_⟩
  have h1' := eval_mono' h1 (le_max_left f1 f2)
  have h2' := eval_mono' h2 (le_max_right f1 f2)
  rw [Stmt.eval]
  simp only [hT, hx, Bool.false_eq_true, ↓reduceIte]
  rw [h1']
  simp only
  rw [h2']
  rfl
theorem Evals.loop_other {r : ℕ} {x0 x1 : Bool} {s0 s1 : Stmt} {T : Tapes} {b : Bool} {w : Bits}
    (hT : T r = b :: w) (hx : (if b then x1 else x0) = false) {k : ℕ} {o : Out}
    (hno : ∀ T', o ≠ .next T')
    (hb : Evals (if b then s1 else s0) (Function.update T r w) o k) :
    Evals (.loop r x0 x1 s0 s1) T (o.shift (if b then 2 + s0.len else 1)) (k + 1) := by
  obtain ⟨f1, h1⟩ := hb
  refine ⟨f1 + 1, ?_⟩
  rw [Stmt.eval]
  simp only [hT, hx, Bool.false_eq_true, ↓reduceIte]
  rw [h1]
  cases o with
  | next T' => exact absurd rfl (hno T')
  | jump => rfl
  | halted => rfl
theorem Evals.congr {s : Stmt} {T : Tapes} {o o' : Out} {k k' : ℕ} (h : Evals s T o k)
    (ho : o = o') (hk : k = k') : Evals s T o' k' := ho ▸ hk ▸ h
def unfBody (y s q : ℕ) : Stmt :=
  .br y (.halt Zr) .skip
    (.br y (.halt Zr) (.seq (.push s false) (.push q true)) (.seq (.push s true) (.push q true)))
def unfLoop (y s q : ℕ) : Stmt := .loop q false false .skip (unfBody y s q)
def unframeS (y s q : ℕ) : Stmt := .seq (.push q true) (unfLoop y s q)
theorem unfLoop_some {y s q : ℕ} (hys : y ≠ s) (hyq : y ≠ q) (hsq : s ≠ q) :
    ∀ (w st p : Bits), unframe w = some (st, p) → ∀ T : Tapes, T y = w → T q = [true] →
    ∃ k ≤ 7 * st.length + 5, Evals (unfLoop y s q) T
      (.next (Function.update (Function.update (Function.update T q []) y p) s
        (st.reverse ++ T s))) k := by
  have hsy := hys.symm; have hqy := hyq.symm; have hqs := hsq.symm
  intro w
  induction w using unframe.induct with
  | case1 => intro st p h; simp [unframe] at h
  | case2 r =>
    intro st p h T hTy hTq
    simp only [unframe, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hb := Evals.br_zero (r := y) (se := .halt Zr) (s0 := .skip)
      (s1 := .br y (.halt Zr) (.seq (.push s false) (.push q true)) (.seq (.push s true) (.push q true)))
      (T := Function.update T q []) (w := r) (by simp [Function.update_apply, hyq, hTy])
      (Evals.skip _)
    have hl := Evals.loop_nil (r := q) (x0 := false) (x1 := false) (s0 := .skip) (s1 := unfBody y s q)
      (T := Function.update (Function.update T q []) y r) (by simp [Function.update_apply, hqy])
    refine ⟨_, le_refl _, (Evals.loop_next (b := true) (w := []) hTq rfl hb hl).congr ?_ rfl⟩
    congr 1
    funext i
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  | case3 => intro st p h; simp [unframe] at h
  | case4 b r ih =>
    intro st p h T hTy hTq
    simp only [unframe] at h
    rcases hr : unframe r with _ | ⟨st', p'⟩
    · rw [hr] at h; simp at h
    rw [hr] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    set T1 := Function.update T q [] with hT1
    set T2 := Function.update T1 y (b :: r) with hT2
    set T3 := Function.update T2 y r with hT3
    set T4 := Function.update (Function.update T3 s (b :: T3 s)) q (true :: (Function.update T3 s (b :: T3 s)) q) with hT4
    have h4y : T4 y = r := by simp [hT4, hT3, Function.update_apply, hyq, hys]
    have h4q : T4 q = [true] := by simp [hT4, hT3, hT2, hT1, Function.update_apply, hqs, hqy]
    have hsub : Evals (.seq (.push s b) (.push q true)) T3 (.next T4) 2 :=
      (Evals.seq_next (Evals.push s b T3) (Evals.push q true _)).congr rfl rfl
    have hinner : ∃ ki ≤ 4, Evals (.br y (.halt Zr) (.seq (.push s false) (.push q true))
        (.seq (.push s true) (.push q true))) T2 (.next T4) ki := by
      cases b
      · exact ⟨_, le_refl _, (Evals.br_zero (by simp [hT2]) hsub).congr rfl rfl⟩
      · exact ⟨_, by norm_num, (Evals.br_one (by simp [hT2]) hsub).congr rfl rfl⟩
    obtain ⟨ki, hki, hinner⟩ := hinner
    have hbody : Evals (unfBody y s q) T1 (.next T4) (ki + 1) :=
      (Evals.br_one (w := b :: r) (by simp [hT1, Function.update_apply, hyq, hTy]) hinner).congr rfl rfl
    obtain ⟨k', hk', hrec⟩ := ih st' p' hr T4 h4y h4q
    refine ⟨_, ?_, (Evals.loop_next (b := true) (w := []) hTq rfl hbody hrec).congr ?_ rfl⟩
    · simp; omega
    congr 1
    funext i
    simp only [hT4, hT3, hT2, hT1, Function.update_apply]
    split_ifs <;> simp_all
theorem unfLoop_none {y s q : ℕ} (hys : y ≠ s) (hyq : y ≠ q) (hsq : s ≠ q) (hyZ : y ≠ Zr)
    (hsZ : s ≠ Zr) (hqZ : q ≠ Zr) :
    ∀ (w : Bits), unframe w = none → ∀ T : Tapes, T y = w → T q = [true] →
    ∃ off T' k, Evals (unfLoop y s q) T (.halted Zr off T') k ∧ T' Zr = T Zr ∧
      k ≤ 7 * w.length + 5 := by
  have hsy := hys.symm; have hqy := hyq.symm; have hqs := hsq.symm
  have hZy := hyZ.symm; have hZs := hsZ.symm; have hZq := hqZ.symm
  intro w
  induction w using unframe.induct with
  | case1 =>
    intro _ T hTy hTq
    have hb := Evals.br_nil (r := y) (se := .halt Zr) (s0 := .skip)
      (s1 := .br y (.halt Zr) (.seq (.push s false) (.push q true)) (.seq (.push s true) (.push q true)))
      (T := Function.update T q []) (by simp [Function.update_apply, hyq, hTy]) (Evals.halt Zr _)
    refine ⟨_, _, _, Evals.loop_other (b := true) (w := []) hTq rfl (fun T' h => by cases h) hb, ?_, ?_⟩
    · simp [Function.update_apply, hZq]
    · simp
  | case2 r => intro h; simp [unframe] at h
  | case3 =>
    intro _ T hTy hTq
    have hin := Evals.br_nil (r := y) (se := .halt Zr) (s0 := .seq (.push s false) (.push q true))
      (s1 := .seq (.push s true) (.push q true))
      (T := Function.update (Function.update T q []) y []) (by simp) (Evals.halt Zr _)
    have hb := Evals.br_one (r := y) (se := .halt Zr) (s0 := .skip) (w := [])
      (T := Function.update T q []) (by simp [Function.update_apply, hyq, hTy]) hin
    refine ⟨_, _, _, Evals.loop_other (b := true) (w := []) hTq rfl (fun T' h => by cases h) hb, ?_, ?_⟩
    · simp [Function.update_apply, hZq, hZy]
    · simp
  | case4 b r ih =>
    intro h T hTy hTq
    simp only [unframe] at h
    rcases hr : unframe r with _ | ⟨st', p'⟩
    swap
    · rw [hr] at h; simp at h
    set T1 := Function.update T q [] with hT1
    set T2 := Function.update T1 y (b :: r) with hT2
    set T3 := Function.update T2 y r with hT3
    set T4 := Function.update (Function.update T3 s (b :: T3 s)) q (true :: (Function.update T3 s (b :: T3 s)) q) with hT4
    have h4y : T4 y = r := by simp [hT4, hT3, Function.update_apply, hyq, hys]
    have h4q : T4 q = [true] := by simp [hT4, hT3, hT2, hT1, Function.update_apply, hqs, hqy]
    have h4Z : T4 Zr = T Zr := by
      simp [hT4, hT3, hT2, hT1, Function.update_apply, hZq, hZy, hZs]
    have hsub : Evals (.seq (.push s b) (.push q true)) T3 (.next T4) 2 :=
      (Evals.seq_next (Evals.push s b T3) (Evals.push q true _)).congr rfl rfl
    have hinner : ∃ ki ≤ 4, Evals (.br y (.halt Zr) (.seq (.push s false) (.push q true))
        (.seq (.push s true) (.push q true))) T2 (.next T4) ki := by
      cases b
      · exact ⟨_, le_refl _, (Evals.br_zero (by simp [hT2]) hsub).congr rfl rfl⟩
      · exact ⟨_, by norm_num, (Evals.br_one (by simp [hT2]) hsub).congr rfl rfl⟩
    obtain ⟨ki, hki, hinner⟩ := hinner
    have hbody : Evals (unfBody y s q) T1 (.next T4) (ki + 1) :=
      (Evals.br_one (w := b :: r) (by simp [hT1, Function.update_apply, hyq, hTy]) hinner).congr rfl rfl
    obtain ⟨off, T', k', hrec, hZ', hk'⟩ := ih hr T4 h4y h4q
    refine ⟨off, T', _, Evals.loop_next (b := true) (w := []) hTq rfl hbody hrec, by rw [hZ', h4Z], ?_⟩
    simp; omega
theorem unframeS_some {y s q : ℕ} (hys : y ≠ s) (hyq : y ≠ q) (hsq : s ≠ q) {w st p : Bits}
    (hw : unframe w = some (st, p)) {T : Tapes} (hTy : T y = w) (hTq : T q = []) :
    ∃ k ≤ 7 * st.length + 6, Evals (unframeS y s q) T
      (.next (Function.update (Function.update T y p) s (st.reverse ++ T s))) k := by
  have h1 := Evals.push q true T
  obtain ⟨k, hk, h2⟩ := unfLoop_some hys hyq hsq w st p hw (Function.update T q (true :: T q))
    (by simp [Function.update_apply, hyq, hTy]) (by simp [hTq])
  refine ⟨_, by omega, (Evals.seq_next h1 h2).congr ?_ rfl⟩
  simp only [Out.shift]
  congr 1
  funext i
  simp only [Function.update_apply]
  split_ifs <;> simp_all
theorem unframeS_none {y s q : ℕ} (hys : y ≠ s) (hyq : y ≠ q) (hsq : s ≠ q) (hyZ : y ≠ Zr)
    (hsZ : s ≠ Zr) (hqZ : q ≠ Zr) {w : Bits} (hw : unframe w = none) {T : Tapes} (hTy : T y = w)
    (hTq : T q = []) :
    ∃ off T' k, Evals (unframeS y s q) T (.halted Zr off T') k ∧ T' Zr = T Zr ∧
      k ≤ 7 * w.length + 6 := by
  have h1 := Evals.push q true T
  obtain ⟨off, T', k, h2, hZ, hk⟩ := unfLoop_none hys hyq hsq hyZ hsZ hqZ w hw
    (Function.update T q (true :: T q)) (by simp [Function.update_apply, hyq, hTy]) (by simp [hTq])
  refine ⟨_, T', _, Evals.seq_next h1 h2, ?_, by omega⟩
  rw [hZ, Function.update_of_ne hqZ.symm]
def rbLoop (s x : ℕ) : Stmt :=
  .loop s false false (.seq (.push x false) (.push x true)) (.seq (.push x true) (.push x true))
def rebuild (s x : ℕ) : Stmt := .seq (.push x false) (rbLoop s x)
theorem rbLoop_evals {s x : ℕ} (hsx : s ≠ x) : ∀ (w u : Bits) (T : Tapes), T s = w →
    ∀ X0 : Bits, T x = frame u ++ X0 →
    Evals (rbLoop s x) T
      (.next (Function.update (Function.update T s []) x (frame (w.reverse ++ u) ++ X0)))
      (4 * w.length + 1) := by
  have hxs := hsx.symm
  intro w
  induction w with
  | nil =>
    intro u T hT X0 hX
    refine (Evals.loop_nil hT).congr ?_ (by simp)
    congr 1
    funext i
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  | cons b w ih =>
    intro u T hT X0 hX
    set T1 := Function.update T s w with hT1
    have hsub : Evals (if b then .seq (.push x true) (.push x true) else .seq (.push x false) (.push x true)) T1
        (.next (Function.update T1 x (true :: b :: T1 x))) 2 := by
      cases b
      · refine (Evals.seq_next (Evals.push x false T1) (Evals.push x true _)).congr ?_ rfl
        simp [Out.shift, Function.update_idem]
      · refine (Evals.seq_next (Evals.push x true T1) (Evals.push x true _)).congr ?_ rfl
        simp [Out.shift, Function.update_idem]
    have h1x : T1 x = frame u ++ X0 := by simp [hT1, Function.update_apply, hxs, hX]
    have hrec := ih (b :: u) (Function.update T1 x (true :: b :: T1 x)) (by simp [hT1, Function.update_apply, hsx])
      X0 (by simp [h1x, frame])
    refine (Evals.loop_next (b := b) hT (by cases b <;> rfl) hsub hrec).congr ?_ (by simp; ring)
    congr 1
    funext i
    simp only [hT1, Function.update_apply, List.reverse_cons, List.append_assoc, List.singleton_append]
    split_ifs <;> simp_all
theorem rebuild_evals {s x : ℕ} (hsx : s ≠ x) (w : Bits) (T : Tapes) (hT : T s = w) :
    Evals (rebuild s x) T
      (.next (Function.update (Function.update T s []) x (frame w.reverse ++ T x)))
      (4 * w.length + 2) := by
  have hxs := hsx.symm
  have h1 := Evals.push x false T
  have h2 := rbLoop_evals hsx w [] (Function.update T x (false :: T x))
    (by simp [Function.update_apply, hsx, hT]) (T x) (by simp [frame])
  refine (Evals.seq_next h1 h2).congr ?_ (by ring)
  simp only [Out.shift, List.append_nil]
  congr 1
  funext i
  simp only [Function.update_apply]
  split_ifs <;> simp_all
def copyVia (s t d : ℕ) : Stmt := .seq (mvRev s t) (mvRev t d)
theorem copyVia_evals {s t d : ℕ} (hst : s ≠ t) (htd : t ≠ d) (hsd : s ≠ d) (w : Bits) (T : Tapes)
    (hT : T s = w) (ht : T t = []) :
    Evals (copyVia s t d) T (.next (Function.update (Function.update T s []) d (w ++ T d)))
      (6 * w.length + 2) := by
  have h1 := mvRev_evals hst w T hT
  have h2 := mvRev_evals htd w.reverse (Function.update (Function.update T s []) t (w.reverse ++ T t)) (by simp [ht])
  refine (Evals.seq_next h1 h2).congr ?_ (by simp; ring)
  simp only [Out.shift, List.reverse_reverse]
  congr 1
  funext i
  simp only [Function.update_apply]
  split_ifs <;> simp_all
def clearRegs : List ℕ → Stmt
  | [] => .skip
  | r :: rs => .seq (clr r) (clearRegs rs)
theorem clearRegs_evals : ∀ (rs : List ℕ) (T : Tapes), ∃ k ≤ 2 * (rs.map fun r => (T r).length).sum + rs.length,
    Evals (clearRegs rs) T (.next fun i => if i ∈ rs then [] else T i) k := by
  intro rs
  induction rs with
  | nil => intro T; exact ⟨0, by simp, (Evals.skip T).congr (by congr 1) rfl⟩
  | cons r rs ih =>
    intro T
    have h1 := clr_evals r (T r) T rfl
    obtain ⟨k, hk, h2⟩ := ih (Function.update T r [])
    refine ⟨_, ?_, (Evals.seq_next h1 h2).congr ?_ rfl⟩
    · simp only [List.map_cons, List.sum_cons, List.length_cons]
      have : (rs.map fun i => (Function.update T r [] i).length).sum ≤ (rs.map fun i => (T i).length).sum := by
        apply List.sum_le_sum
        intro i _
        simp only [Function.update_apply]; split_ifs <;> simp
      omega
    · simp only [Out.shift]
      congr 1
      funext i
      simp only [Function.update_apply, List.mem_cons]
      split_ifs <;> simp_all
theorem rep_cons (n : ℕ) (L : Bits) :
    List.replicate n true ++ true :: L = true :: (List.replicate n true ++ L) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]
def dblLoop (x t2 : ℕ) : Stmt := .loop x false false .skip (.seq (.push t2 true) (.push t2 true))
def dbl (x t2 : ℕ) : Stmt := .seq (dblLoop x t2) (mvRev t2 x)
theorem dblLoop_evals {x t2 : ℕ} (hxt : x ≠ t2) : ∀ (a : ℕ) (T : Tapes), T x = List.replicate a true →
    Evals (dblLoop x t2) T
      (.next (Function.update (Function.update T x []) t2 (List.replicate (2 * a) true ++ T t2)))
      (4 * a + 1) := by
  have htx := hxt.symm
  intro a
  induction a with
  | zero =>
    intro T hT
    refine (Evals.loop_nil (by simpa using hT)).congr ?_ (by simp)
    congr 1
    funext i
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  | succ a ih =>
    intro T hT
    set T1 := Function.update T x (List.replicate a true) with hT1
    have hsub : Evals (if true then .seq (.push t2 true) (.push t2 true) else .skip) T1
        (.next (Function.update T1 t2 (true :: true :: T1 t2))) 2 := by
      refine (Evals.seq_next (Evals.push t2 true T1) (Evals.push t2 true _)).congr ?_ rfl
      simp [Out.shift, Function.update_idem]
    have hrec := ih (Function.update T1 t2 (true :: true :: T1 t2)) (by simp [hT1, Function.update_apply, hxt])
    refine (Evals.loop_next (b := true) (w := List.replicate a true) (by simpa [List.replicate_succ] using hT) rfl
      hsub hrec).congr ?_ (by ring)
    congr 1
    funext i
    simp only [hT1, Function.update_apply]
    split_ifs <;> simp_all [List.replicate_succ, Nat.mul_succ, List.replicate_add, rep_cons]
theorem dbl_evals {x t2 : ℕ} (hxt : x ≠ t2) (a : ℕ) (T : Tapes) (hT : T x = List.replicate a true)
    (h2 : T t2 = []) :
    Evals (dbl x t2) T (.next (Function.update T x (List.replicate (2 * a) true))) (10 * a + 2) := by
  have htx := hxt.symm
  have h1 := dblLoop_evals hxt a T hT
  have h3 := mvRev_evals htx (List.replicate (2 * a) true)
    (Function.update (Function.update T x []) t2 (List.replicate (2 * a) true ++ T t2)) (by simp [h2])
  refine (Evals.seq_next h1 h3).congr ?_ (by simp; ring)
  simp only [Out.shift]
  congr 1
  funext i
  simp only [Function.update_apply]
  split_ifs <;> simp_all
def uLoop (x t1 t2 : ℕ) : Stmt := .loop t1 false false (dbl x t2) (.seq (dbl x t2) (.push x true))
def bstep (a : ℕ) (b : Bool) : ℕ := 2 * a + if b then 1 else 0
theorem le_foldl_bstep : ∀ (q : Bits) (a : ℕ), a ≤ q.foldl bstep a := by
  intro q
  induction q with
  | nil => intro a; simp
  | cons b q ih => intro a; simp only [List.foldl_cons]; exact le_trans (by unfold bstep; omega) (ih _)
theorem uLoop_evals {x t1 t2 : ℕ} (hxt : x ≠ t2) (hx1 : x ≠ t1) (h12 : t1 ≠ t2) :
    ∀ (q : Bits) (a : ℕ) (T : Tapes), T t1 = q → T x = List.replicate a true → T t2 = [] →
    ∃ k ≤ q.length * (10 * q.foldl bstep a + 5) + 1, Evals (uLoop x t1 t2) T
      (.next (Function.update (Function.update T t1 []) x (List.replicate (q.foldl bstep a) true))) k := by
  have h1x := hx1.symm; have h21 := h12.symm; have htx := hxt.symm
  intro q
  induction q with
  | nil =>
    intro a T h1 hx h2
    refine ⟨1, by simp, (Evals.loop_nil h1).congr ?_ rfl⟩
    congr 1
    funext i
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  | cons b q ih =>
    intro a T h1 hx h2
    set T1 := Function.update T t1 q with hT1
    have hx' : T1 x = List.replicate a true := by simp [hT1, Function.update_apply, hx1, hx]
    have h2' : T1 t2 = [] := by simp [hT1, Function.update_apply, h21, h2]
    have hd := dbl_evals hxt a T1 hx' h2'
    have hsub : ∃ kb ≤ 10 * a + 3, Evals (if b then .seq (dbl x t2) (.push x true) else dbl x t2) T1
        (.next (Function.update T1 x (List.replicate (bstep a b) true))) kb := by
      cases b
      · exact ⟨_, by omega, hd.congr (by simp [bstep]) rfl⟩
      · refine ⟨_, le_refl _, (Evals.seq_next hd (Evals.push x true _)).congr ?_ (by ring)⟩
        simp [Out.shift, bstep, List.replicate_succ, rep_cons]
    obtain ⟨kb, hkb, hsub⟩ := hsub
    obtain ⟨k, hk, hrec⟩ := ih (bstep a b) (Function.update T1 x (List.replicate (bstep a b) true))
      (by simp [hT1, Function.update_apply, h1x]) (by simp) (by simp [hT1, Function.update_apply, htx, h21, h2])
    refine ⟨_, ?_, (Evals.loop_next (b := b) h1 (by cases b <;> rfl) hsub hrec).congr ?_ rfl⟩
    · have ha : a ≤ (b :: q).foldl bstep a := le_foldl_bstep _ _
      simp only [List.foldl_cons, List.length_cons] at ha ⊢
      nlinarith
    · simp only [List.foldl_cons]
      congr 1
      funext i
      simp only [hT1, Function.update_apply]
      split_ifs <;> simp_all
def unaryConv (y x t1 t2 : ℕ) : Stmt := .seq (mvRev y t1) (uLoop x t1 t2)
theorem binVal_eq_foldl (p : Bits) : binVal p = p.reverse.foldl bstep 0 := by
  rw [List.foldl_reverse]
  unfold binVal bstep
  rfl
theorem unaryConv_evals {y x t1 t2 : ℕ} (hxt : x ≠ t2) (hx1 : x ≠ t1) (h12 : t1 ≠ t2) (hy1 : y ≠ t1)
    (hyx : y ≠ x) (hy2 : y ≠ t2) (p : Bits) (T : Tapes) (hy : T y = p) (hx : T x = [])
    (h1 : T t1 = []) (h2 : T t2 = []) :
    ∃ k ≤ (p.length + 1) * (10 * binVal p + 10), Evals (unaryConv y x t1 t2) T
      (.next (Function.update (Function.update T y []) x (List.replicate (binVal p) true))) k := by
  have hm := mvRev_evals hy1 p T hy
  obtain ⟨k, hk, hu⟩ := uLoop_evals hxt hx1 h12 p.reverse 0
    (Function.update (Function.update T y []) t1 (p.reverse ++ T t1)) (by simp [h1])
    (by simp [Function.update_apply, hx1, hyx.symm, hx]) (by simp [Function.update_apply, h12.symm, hy2.symm, h2])
  rw [← binVal_eq_foldl] at hk hu
  refine ⟨_, ?_, (Evals.seq_next hm hu).congr ?_ rfl⟩
  · simp only [List.length_reverse] at hk; nlinarith
  · simp only [Out.shift]
    congr 1
    funext i
    simp only [Function.update_apply]
    split_ifs <;> simp_all
end
end ZLIPPadding.Padding.ZL
end
section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ZLIPPadding.Padding.ZL
open ZLIPPadding.Padding
noncomputable section
open Classical
def rX : ℕ := 0
def rY : ℕ := 4
def rS : ℕ := 8
def rT1 : ℕ := 12
def rT2 : ℕ := 16
def ρR (r : ℕ) : ℕ := 4 * r + 1
def ρD (r : ℕ) : ℕ := 4 * r + 2
def insRegs : Instruction → List ℕ
  | .push r _ _ => [r]
  | .pop r _ _ _ => [r]
  | .coin r _ => [r]
  | .query s d _ => [s, d]
  | .halt r => [r]
def regsOf (Q : Program) : List ℕ := 0 :: Q.flatMap insRegs
def haltH : Stmt := .seq (unframeS rY rS rT2) (.halt rY)
def queryH (qI : ℕ) : Stmt := .seq (unframeS rY rS rT2) (.goto qI)
def coinH (cI : ℕ) : Stmt := .seq (unframeS rY rS rT2) (.seq (clr rY) (.goto cI))
def unaryH (aT : ℕ) : Stmt :=
  .seq (unframeS rY rS rT2) (.seq (unaryConv rY rX rT1 rT2) (.seq (rebuild rS rX) (.goto aT)))
def callH (ρ : ℕ → ℕ) (iQ : ℕ) : Stmt :=
  .seq (unframeS rY rS rT2) (.seq (copyVia rY rT1 (ρ 0)) (.goto iQ))
def DH (aT qI cI iR iD : ℕ) : Stmt :=
  .br rY (.halt Zr)
    (.br rY (.halt Zr)
      (.br rY (.halt Zr) haltH (queryH qI))
      (.br rY (.halt Zr) (callH ρR iR) (callH ρD iD)))
    (.br rY (.halt Zr)
      (.br rY (.halt Zr) (coinH cI) (unaryH aT))
      (.halt Zr))
def qRS (aT : ℕ) : Stmt := .seq (clr rY) (.seq (rebuild rS rX) (.goto aT))
def cRS (aT : ℕ) : Stmt := .seq (rebuild rS rX) (.goto aT)
def hdS (ρ : ℕ → ℕ) (r cl : ℕ) : Stmt := .seq (copyVia (ρ r) rT1 rX) (.goto cl)
def hList (ρ : ℕ → ℕ) (regs : List ℕ) (base cl : ℕ) : List Instruction :=
  (List.range regs.length).flatMap fun i => (hdS ρ (regs.getD i 0) cl).comp (base + 11 * i)
def hAddr (regs : List ℕ) (base cl : ℕ) (r : ℕ) : ℕ :=
  if r ∈ regs then base + 11 * regs.idxOf r else cl
def cleanS (ρ : ℕ → ℕ) (regs : List ℕ) (aT : ℕ) : Stmt :=
  .seq (clearRegs (regs.map ρ)) (.seq (rebuild rS rX) (.goto aT))
def padQ (Q : Program) : Program := if Q.length = 0 then [Instruction.halt 1] else Q
theorem DH_len (aT qI cI iR iD : ℕ) : (DH aT qI cI iR iD).len = (DH 0 0 0 0 0).len := rfl
theorem qRS_len (aT : ℕ) : (qRS aT).len = (qRS 0).len := rfl
theorem cRS_len (aT : ℕ) : (cRS aT).len = (cRS 0).len := rfl
theorem hdS_len (ρ : ℕ → ℕ) (r cl : ℕ) : (hdS ρ r cl).len = 11 := rfl
theorem cleanS_len (ρ : ℕ → ℕ) (regs : List ℕ) (aT : ℕ) :
    (cleanS ρ regs aT).len = (cleanS ρ regs 0).len := rfl
theorem hList_length (ρ : ℕ → ℕ) (regs : List ℕ) (base cl : ℕ) :
    (hList ρ regs base cl).length = 11 * regs.length := by
  unfold hList
  rw [List.length_flatMap]
  simp only [Stmt.length_comp, hdS_len]
  simp [List.sum_replicate, List.map_const', mul_comm]
section Layout
variable (M : Turing.TM2ComputableAux Bool Bool) (R D : Program)
def aT : ℕ := 1
def LT : ℕ := (tm2Code M 0 rX rY 5).length
def aD : ℕ := 1 + LT M
def qI : ℕ := aD M + (DH 0 0 0 0 0).len
def qR : ℕ := qI M + 1
def cI : ℕ := qR M + (qRS 0).len
def cR : ℕ := cI M + 1
def iR : ℕ := cR M + (cRS 0).len
def hRb : ℕ := iR M + (padQ R).length
def cRc : ℕ := hRb M R + 11 * (regsOf (padQ R)).length
def iD : ℕ := cRc M R + (cleanS ρR (regsOf (padQ R)) 0).len
def hDb : ℕ := iD M R + (padQ D).length
def cDc : ℕ := hDb M R D + 11 * (regsOf (padQ D)).length
def elProg : Program :=
  [Instruction.push rX false aT] ++
  tm2Code M aT rX rY 5 ++
  (DH aT (qI M) (cI M) (iR M) (iD M R)).comp (aD M) ++
  [Instruction.query rY rX (qI M + 1)] ++
  (qRS aT).comp (qR M) ++
  [Instruction.coin rX (cI M + 1)] ++
  (cRS aT).comp (cR M) ++
  inlineCode (padQ R) ρR (iR M) (hAddr (regsOf (padQ R)) (hRb M R) (cRc M R)) (cRc M R) ++
  hList ρR (regsOf (padQ R)) (hRb M R) (cRc M R) ++
  (cleanS ρR (regsOf (padQ R)) aT).comp (cRc M R) ++
  inlineCode (padQ D) ρD (iD M R) (hAddr (regsOf (padQ D)) (hDb M R D) (cDc M R D)) (cDc M R D) ++
  hList ρD (regsOf (padQ D)) (hDb M R D) (cDc M R D) ++
  (cleanS ρD (regsOf (padQ D)) aT).comp (cDc M R D)
end Layout
def headV (x : Bits) (req : Req) (qc : ℕ) : LV :=
  ⟨aT, fun i => if i = rX then x else [], true, [], req, qc⟩
def nrm (v : LV) : LV := ⟨0, fun _ => [], v.running, v.output, v.requests, v.qcost⟩
def toNrm : Option (Bits × Req × ℕ) → LV
  | some (o, req, qc) => ⟨0, fun _ => [], false, o, req, qc⟩
  | none => ⟨0, fun _ => [], true, [], [], 0⟩
def callStart (ρ : ℕ → ℕ) (iQ : ℕ) (st p : Bits) (req : Req) (qc : ℕ) : LV :=
  ⟨iQ, fun i => if i = ρ 0 then p else if i = rS then st.reverse else [], true, [], req, qc⟩
end
end ZLIPPadding.Padding.ZL
end
section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ZLIPPadding.Padding.ZL
open ZLIPPadding.Padding
noncomputable section
open Classical
namespace CALL
theorem lstep_noq {Q : Program} (hQ : NoQueries Q) (A B : Oracle) (v : LV) :
    lstep Q A v = lstep Q B v := by
  unfold lstep
  split_ifs with h
  · rfl
  · rcases hP : (Q[v.pc]? : Option Instruction) with _ | ⟨ins⟩
    · rfl
    · cases ins with
      | query s d j =>
        exact absurd (List.mem_of_getElem? hP) (hQ s d j)
      | _ => rfl
theorem padQ_noq {Q : Program} (hQ : NoQueries Q) : NoQueries (padQ Q) := by
  unfold padQ; split_ifs
  · intro s d j h; simp at h
  · exact hQ
theorem padQ_pos (Q : Program) : 0 < (padQ Q).length := by
  unfold padQ; split_ifs with h
  · simp
  · omega
theorem kexec_padQ {Q : Program} (hQ : NoQueries Q) (A : Oracle) (p : Bits) (t : ℕ) :
    kexec (lstep (padQ Q) A) ∅ t (startView p) = kexec (lstep Q noOracle) ∅ t (startView p) := by
  by_cases h : Q.length = 0
  · have hQ0 : Q = [] := List.eq_nil_of_length_eq_zero h
    subst hQ0
    have e : padQ ([] : Program) = [Instruction.halt 1] := rfl
    rw [e]
    cases t with
    | zero => rfl
    | succ t =>
      have h1 : lstep [Instruction.halt 1] A (startView p) =
          PMF.pure { startView p with running := false, output := [] } := by
        simp [lstep, startView]
      have h2 : lstep ([] : Program) noOracle (startView p) =
          PMF.pure { startView p with running := false, output := [] } := by
        simp [lstep, startView]
      rw [kexec_succ, kexec_succ, kstep_of_not_mem (by simp), kstep_of_not_mem (by simp), h1, h2,
        PMF.pure_bind, PMF.pure_bind, kexec_of_stopped (stopped_halted rfl),
        kexec_of_stopped (stopped_halted rfl)]
  · have e : padQ Q = Q := by unfold padQ; simp [h]
    rw [e]
    have : lstep Q A = lstep Q noOracle := funext (lstep_noq hQ A noOracle)
    rw [this]
def TapesOK (Q : Program) (m : ℕ) (T : Tapes) : Prop :=
  (∀ r, r ∉ regsOf Q → T r = []) ∧ ∀ r, (T r).length ≤ m
def HaltOK (Q : Program) (u : LV) : Prop :=
  u.running = false → (Q.length ≤ u.pc ∧ u.output = []) ∨
    ∃ r, Q[u.pc]? = some (Instruction.halt r) ∧ u.output = u.tapes r
def FI (Q : Program) (m : ℕ) (u : LV) : Prop := TapesOK Q m u.tapes ∧ HaltOK Q u
theorem TapesOK.mono {Q : Program} {m m' : ℕ} {T : Tapes} (h : TapesOK Q m T) (hm : m ≤ m') :
    TapesOK Q m' T := ⟨h.1, fun r => (h.2 r).trans hm⟩
theorem TapesOK.update {Q : Program} {m : ℕ} {T : Tapes} (h : TapesOK Q m T) {r : ℕ}
    (hr : r ∈ regsOf Q) {w : Bits} (hw : w.length ≤ m + 1) :
    TapesOK Q (m + 1) (Function.update T r w) := by
  refine ⟨fun r' hr' => ?_, fun r' => ?_⟩
  · have : r' ≠ r := fun e => hr' (e ▸ hr)
    rw [Function.update_of_ne this]; exact h.1 r' hr'
  · by_cases e : r' = r
    · subst e; simpa using hw
    · rw [Function.update_of_ne e]; exact (h.2 r').trans (by omega)
theorem fi_step {Q : Program} (hQ : NoQueries Q) (A : Oracle) {m : ℕ} {u : LV} (h : FI Q m u) :
    ∀ u' ∈ (lstep Q A u).support, FI Q (m + 1) u' := by
  obtain ⟨h1, h3⟩ := h
  intro u' hu'
  unfold lstep at hu'
  by_cases hr : u.running = false
  · simp [hr] at hu'; subst hu'; exact ⟨h1.mono (by omega), h3⟩
  · have hr' : u.running = true := by simpa using hr
    simp only [hr', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hu'
    rcases hP : (Q[u.pc]? : Option Instruction) with _ | ⟨ins⟩
    · rw [hP] at hu'; simp at hu'; subst hu'
      refine ⟨h1.mono (by omega), fun _ => Or.inl ⟨?_, rfl⟩⟩
      simpa using hP
    · have hmem := List.mem_of_getElem? hP
      have hreg : ∀ r ∈ insRegs ins, r ∈ regsOf Q := fun r hr =>
        List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨ins, hmem, hr⟩)
      rw [hP] at hu'
      cases ins with
      | halt r =>
        simp at hu'; subst hu'
        exact ⟨h1.mono (by omega), fun _ => Or.inr ⟨r, hP, rfl⟩⟩
      | push r b j =>
        simp at hu'; subst hu'
        refine ⟨h1.update (hreg r (by simp [insRegs])) (by simpa using h1.2 r), fun h => ?_⟩
        simp [LV.upd, hr'] at h
      | pop r e z o =>
        dsimp only at hu'
        rcases ht : u.tapes r with _ | ⟨b, w⟩
        · rw [ht] at hu'; simp at hu'; subst hu'
          refine ⟨h1.mono (by omega), fun h => ?_⟩
          simp [hr'] at h
        · rw [ht] at hu'; simp at hu'; subst hu'
          refine ⟨h1.update (hreg r (by simp [insRegs])) ?_, fun h => ?_⟩
          · have := h1.2 r; rw [ht] at this; simp at this; omega
          · simp [LV.upd, hr'] at h
      | coin r j =>
        simp only [PMF.support_map, Set.mem_image] at hu'
        obtain ⟨b, -, rfl⟩ := hu'
        refine ⟨h1.update (hreg r (by simp [insRegs])) (by simpa using h1.2 r), fun h => ?_⟩
        simp [LV.upd, hr'] at h
      | query s d j => exact absurd hmem (hQ s d j)
theorem fi_kexec {Q : Program} (hQ : NoQueries Q) (A : Oracle) :
    ∀ (t m : ℕ) (u : LV), FI Q m u → ∀ u' ∈ (kexec (lstep Q A) ∅ t u).support, FI Q (m + t) u' := by
  intro t
  induction t with
  | zero => intro m u h u' hu'; simp [kexec_zero] at hu'; subst hu'; exact h
  | succ t ih =>
    intro m u h u' hu'
    rw [kexec_succ, kstep_of_not_mem (by simp), PMF.mem_support_bind_iff] at hu'
    obtain ⟨u1, hu1, hu'⟩ := hu'
    have := ih (m + 1) u1 (fi_step hQ A h u1 hu1) u' hu'
    rwa [show m + 1 + t = m + (t + 1) by omega] at this
theorem fi_start (Q : Program) (p : Bits) : FI Q p.length (startView p) := by
  refine ⟨⟨fun r hr => ?_, fun r => ?_⟩, fun h => by simp [startView] at h⟩
  · have : r ≠ 0 := fun e => hr (e ▸ List.mem_cons_self)
    simp [startView, this]
  · simp only [startView]; split_ifs <;> simp
variable {P : Program} {A : Oracle}
theorem RunsTo.seq_map {R R1 : Set LV} {v : LV} {T1 T2 : ℕ} {β : Type} {μ : PMF β}
    (g : β → LV) {κ : β → PMF LV} (hR : R ⊆ R1) (h1 : RunsTo P A R1 v T1 (μ.map g))
    (h2 : ∀ b ∈ μ.support, RunsTo P A R (g b) T2 (κ b)) :
    RunsTo P A R v (T1 + T2) (μ.bind κ) := by
  have h := RunsTo.seq (κ := fun w => kexec (lstep P A) R T2 w) hR h1 (fun w hw => by
    rw [PMF.support_map, Set.mem_image] at hw
    obtain ⟨b, hb, rfl⟩ := hw
    have e := (h2 b hb).1 T2 le_rfl
    rw [e]; exact h2 b hb)
  refine h.congr ?_
  rw [PMF.bind_map]
  exact pmf_bind_congr _ _ _ fun b hb => (h2 b hb).1 T2 le_rfl
theorem runs_of_evals {s : Stmt} {a : ℕ} {T : Tapes} {j : ℕ} {T' : Tapes} {k : ℕ}
    (he : Evals s T (.jump j T') k) (hz : s.NoZ) (hP : Placed P a (s.comp a)) (hZ : T Zr = [])
    (hj : ¬ (a ≤ j ∧ j < a + s.len)) (v : LV) (hpc : v.pc = a) (hr : v.running = true)
    (hT : v.tapes = T) :
    Reaches P A (region a s.len) v k { v with pc := j, tapes := T' } := by
  obtain ⟨f, hf⟩ := he
  have := comp_correct P A f s a T _ k hf hz hP hZ (fun j' T'' e => by
    cases e; exact hj) v hpc hr hT
  exact this.1
theorem clearRegs_noZ : ∀ rs : List ℕ, (clearRegs rs).NoZ := by
  intro rs; induction rs with
  | nil => trivial
  | cons r rs ih => exact ⟨⟨trivial, trivial⟩, ih⟩
theorem placed_flatMap_range {base : ℕ} {g : ℕ → List Instruction}
    (hg : ∀ i, (g i).length = 11) :
    ∀ n, Placed P base ((List.range n).flatMap g) → ∀ i < n, Placed P (base + 11 * i) (g i) := by
  intro n
  induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro h i hi
    rw [List.range_succ, List.flatMap_append, Placed.append] at h
    have hlen : ((List.range n).flatMap g).length = 11 * n := by
      rw [List.length_flatMap]; simp [hg, List.sum_replicate, List.map_const', mul_comm]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih h.1 i hi
    · have := h.2; rw [hlen] at this; simpa using this
theorem clean_runs {ρ : ℕ → ℕ} (hne : ∀ r, ρ r ≠ rX ∧ ρ r ≠ rS ∧ ρ r ≠ rT1 ∧ ρ r ≠ Zr)
    (regs : List ℕ) (cl : ℕ) (hP3 : Placed P cl ((cleanS ρ regs aT).comp cl)) (hcl : aT < cl)
    (st o : Bits) (m : ℕ) (w : LV) (Tc : Tapes) (hpc : w.pc = cl) (hrun : w.running = true)
    (hw : w.tapes = Tc) (hX : Tc rX = o) (hS : Tc rS = st.reverse) (hZ : Tc Zr = [])
    (h0 : ∀ i, i ≠ rX → i ≠ rS → i ∉ regs.map ρ → Tc i = [])
    (hm : ∀ r ∈ regs, (Tc (ρ r)).length ≤ m) :
    RunsTo P A {v | v.pc = aT} w (2 * regs.length * m + regs.length + 4 * st.length + 3)
      (PMF.pure { w with pc := aT, tapes := fun i => if i = rX then frame st ++ o else [] }) := by
  obtain ⟨k1, hk1, e1⟩ := clearRegs_evals (regs.map ρ) Tc
  set T1 : Tapes := fun i => if i ∈ regs.map ρ then [] else Tc i with hT1
  have hXm : rX ∉ regs.map ρ := by
    simp only [List.mem_map, not_exists, not_and]; intro r _ e; exact (hne r).1 e
  have hSm : rS ∉ regs.map ρ := by
    simp only [List.mem_map, not_exists, not_and]; intro r _ e; exact (hne r).2.1 e
  have h1S : T1 rS = st.reverse := by rw [hT1]; simp only [if_neg hSm]; exact hS
  have h1X : T1 rX = o := by rw [hT1]; simp only [if_neg hXm]; exact hX
  have e2 := rebuild_evals (s := rS) (x := rX) (by simp [rS, rX]) st.reverse T1 h1S
  have e3 := Evals.goto aT (Function.update (Function.update T1 rS []) rX
    (frame st.reverse.reverse ++ T1 rX))
  have e23 := Evals.seq_next e2 e3
  have e := Evals.seq_next e1 (Evals.seq_next e2 e3)
  have hfin : (Function.update (Function.update T1 rS []) rX (frame st.reverse.reverse ++ T1 rX))
      = fun i => if i = rX then frame st ++ o else [] := by
    funext i
    rw [h1X, List.reverse_reverse]
    by_cases hi : i = rX
    · subst hi; simp
    · rw [Function.update_of_ne hi]
      by_cases hi' : i = rS
      · subst hi'; simp [hi]
      · rw [Function.update_of_ne hi']
        simp only [hT1, hi, if_false]
        split_ifs with hm'
        · rfl
        · exact h0 i hi hi' hm'
  rw [hfin] at e
  have hR := runs_of_evals (P := P) (A := A) (s := cleanS ρ regs aT) (a := cl) e
    (by simp [Stmt.NoZ, cleanS, rebuild, rbLoop, rX, Zr, clearRegs_noZ]) hP3 hZ
    (by omega) w hpc hrun hw
  have hsum : ((regs.map ρ).map fun r => (Tc r).length).sum ≤ regs.length * m := by
    have := List.sum_le_card_nsmul ((regs.map ρ).map fun r => (Tc r).length) m (by
      intro x hx
      simp only [List.map_map, List.mem_map, Function.comp] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      exact hm r hr)
    simpa using this
  refine ((RunsTo.ofReaches hR).widen (fun v hv => ?_) (fun v hv => ?_)).mono ?_
  · simp only [Set.mem_setOf_eq] at hv
    simp only [region, Set.mem_setOf_eq, hv]; omega
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hv
    subst hv; exact Or.inl rfl
  · simp only [List.length_map] at hk1
    have : 2 * (regs.length * m) = 2 * regs.length * m := by ring
    simp only [List.length_reverse]
    omega
theorem embed_rho {ρ : ℕ → ℕ} (hρ : Function.Injective ρ) (T U : Tapes) (r : ℕ) :
    embedTapes ρ T U (ρ r) = U r := by
  unfold embedTapes
  have h : ∃ r', ρ r' = ρ r := ⟨r, rfl⟩
  rw [dif_pos h]; congr 1; exact hρ (Classical.choose_spec h)
theorem embed_out {ρ : ℕ → ℕ} (T U : Tapes) (i : ℕ) (hi : ∀ r, ρ r ≠ i) :
    embedTapes ρ T U i = T i := by
  unfold embedTapes; rw [dif_neg]; rintro ⟨r, hr⟩; exact hi r hr
theorem iv_pc_A {Q : Program} {ρ : ℕ → ℕ} {a : ℕ} {hA : ℕ → ℕ} {fall : ℕ} {v u : LV}
    (h : Q.length ≤ u.pc) : (inlineView Q ρ a hA fall v u).pc = fall := by
  simp [inlineView, not_lt.2 h]
theorem iv_pc_B {Q : Program} {ρ : ℕ → ℕ} {a : ℕ} {hA : ℕ → ℕ} {fall : ℕ} {v u : LV} {r : ℕ}
    (hu : u.running = false) (h : Q[u.pc]? = some (Instruction.halt r)) :
    (inlineView Q ρ a hA fall v u).pc = hA r := by
  have hlt : u.pc < Q.length := by
    by_contra h'; rw [List.getElem?_eq_none (not_lt.1 h')] at h; cases h
  simp only [inlineView, if_pos hlt, hu, Bool.false_eq_true, if_false]
  rw [h]
theorem rs_sub {a l : ℕ} (h : aT < a) : {v : LV | v.pc = aT} ⊆ region a l := by
  intro v hv
  have hv' : v.pc = aT := hv
  show ¬ (a ≤ v.pc ∧ v.pc < a + l)
  omega
end CALL
open CALL in
theorem call_correct (Q : Program) (hQ : NoQueries Q) (ρ : ℕ → ℕ) (hρ : Function.Injective ρ)
    (hρ4 : ∀ r, ρ r % 4 = 1 ∨ ρ r % 4 = 2)
    (P : Program) (A : Oracle) (iQ hb cl : ℕ)
    (hP1 : Placed P iQ (inlineCode (padQ Q) ρ iQ (hAddr (regsOf (padQ Q)) hb cl) cl))
    (hP2 : Placed P hb (hList ρ (regsOf (padQ Q)) hb cl))
    (hP3 : Placed P cl ((cleanS ρ (regsOf (padQ Q)) aT).comp cl))
    (hhb : hb = iQ + (padQ Q).length) (hcl : cl = hb + 11 * (regsOf (padQ Q)).length)
    (hiQ : aT < iQ)
    (st p : Bits) (F : ℕ) (hF : ∀ o ∈ (lawOf Q F p).support, o ≠ none) (req : Req) (qc : ℕ) :
    RunsTo P A {v | v.pc = aT} (callStart ρ iQ st p req qc)
      (F + (2 * (regsOf (padQ Q)).length + 10) * (p.length + st.length + F + 1))
      ((lawOf Q F p).bind fun o => PMF.pure (headV (frame st ++ o.getD []) req qc)) := by
  have hne : ∀ r, ρ r ≠ rX ∧ ρ r ≠ rS ∧ ρ r ≠ rT1 ∧ ρ r ≠ Zr := by
    intro r; rcases hρ4 r with h | h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> rw [e] at h <;>
      simp [rX, rS, rT1, Zr] at h
  have hQ' := padQ_noq hQ
  have hpos := padQ_pos Q
  set Q' := padQ Q with hQ'def
  set regs := regsOf Q' with hregs
  set hA := hAddr regs hb cl with hAdef
  set v0 := callStart ρ iQ st p req qc with hv0
  set μF := kexec (lstep Q' A) ∅ F (startView p) with hμF
  set iv := inlineView Q' ρ iQ hA cl v0 with hiv
  set m := p.length + F with hm
  have hlaw : lawOf Q F p = μF.map (fun u => if u.running then none else some u.output) := by
    rw [hμF, kexec_padQ hQ]; rfl
  have hhalt : ∀ u ∈ μF.support, u.running = false := by
    intro u hu
    have := hF _ (by rw [hlaw, PMF.support_map]; exact ⟨u, hu, rfl⟩)
    cases h : u.running
    · rfl
    · simp [h] at this
  have hfi : ∀ u ∈ μF.support, FI Q' m u := fun u hu => by
    have := fi_kexec hQ' A F p.length _ (fi_start Q' p) u hu; simpa [hm] using this
  have hAge : ∀ r, hb ≤ hA r := by
    intro r; simp only [hAdef, hAddr]; split_ifs <;> omega
  have hrS0 : rS ≠ ρ 0 := fun e => (hne 0).2.1 e.symm
  have hrX0 : rX ≠ ρ 0 := fun e => (hne 0).1 e.symm
  have hv0t : ∀ i, v0.tapes i = if i = ρ 0 then p else if i = rS then st.reverse else [] :=
    fun i => rfl
  have hv0X : v0.tapes rX = [] := by
    rw [hv0t, if_neg hrX0, if_neg (by simp [rX, rS])]
  have hv0S : v0.tapes rS = st.reverse := by rw [hv0t, if_neg hrS0, if_pos rfl]
  have hv0Z : v0.tapes Zr = [] := by
    rw [hv0t, if_neg (fun e => (hne 0).2.2.2 e.symm), if_neg (by simp [Zr, rS])]
  have hv0T1 : v0.tapes rT1 = [] := by
    rw [hv0t, if_neg (fun e => (hne 0).2.2.1 e.symm), if_neg (by simp [rT1, rS])]
  have hv0o : ∀ i, (∀ r, ρ r ≠ i) → i ≠ rS → v0.tapes i = [] := by
    intro i hi hiS
    rw [hv0t, if_neg (fun e => hi 0 e.symm), if_neg hiS]
  have hin := fun t => inline_correct Q' hQ' hpos ρ hρ (fun r => (hne r).2.2.2) P A iQ hA cl hP1
      (fun r h => by have := hAge r; omega) (by omega) v0 p rfl rfl (fun r => by
        by_cases hr : r = 0
        · subst hr; simp [hv0, callStart, startView]
        · have : ρ r ≠ ρ 0 := fun e => hr (hρ e)
          simp [hv0, callStart, startView, hr, this, (hne r).2.1]) hv0Z t
  have h1 : RunsTo P A (region iQ Q'.length) v0 F (μF.map iv) := by
    refine ⟨fun t ht => ?_, fun x hx => ?_⟩
    · rw [hin t, kexec_stable (fun u hu => stopped_halted (hhalt u hu)) ht]
    · rw [PMF.support_map] at hx; obtain ⟨u, hu, rfl⟩ := hx
      left
      have hge : hb ≤ (iv u).pc := by
        rcases (hfi u hu).2 (hhalt u hu) with ⟨hA', -⟩ | ⟨r, hr, -⟩
        · rw [hiv, iv_pc_A hA']; omega
        · rw [hiv, iv_pc_B (hhalt u hu) hr]; exact hAge r
      simp only [region, Set.mem_setOf_eq]; omega
  set T2 := (2 * regs.length + 10) * (p.length + st.length + F + 1) with hT2
  have h2 : ∀ u ∈ μF.support, RunsTo P A {v | v.pc = aT} (iv u) T2
      (PMF.pure (headV (frame st ++ u.output) req qc)) := by
    intro u hu
    obtain ⟨⟨hreg0, hlen⟩, hok⟩ := hfi u hu
    set Tw := embedTapes ρ v0.tapes u.tapes with hTw
    have hTwρ : ∀ r, Tw (ρ r) = u.tapes r := fun r => embed_rho hρ _ _ r
    have hTwo : ∀ i, (∀ r, ρ r ≠ i) → Tw i = v0.tapes i := fun i hi => embed_out _ _ i hi
    have hTwX : Tw rX = [] := by rw [hTwo rX (fun r => (hne r).1)]; exact hv0X
    have hTwS : Tw rS = st.reverse := by rw [hTwo rS (fun r => (hne r).2.1)]; exact hv0S
    have hTwZ : Tw Zr = [] := by rw [hTwo Zr (fun r => (hne r).2.2.2)]; exact hv0Z
    have hTwT1 : Tw rT1 = [] := by rw [hTwo rT1 (fun r => (hne r).2.2.1)]; exact hv0T1
    have hTw0 : ∀ i, i ≠ rS → i ∉ regs.map ρ → Tw i = [] := by
      intro i hiS hi
      by_cases hex : ∃ r, ρ r = i
      · obtain ⟨r, rfl⟩ := hex
        rw [hTwρ]; apply hreg0
        intro hr; exact hi (List.mem_map_of_mem hr)
      · push Not at hex
        rw [hTwo i hex]; exact hv0o i hex hiS
    have hivT : (iv u).tapes = Tw := rfl
    have hivR : (iv u).running = true := rfl
    have hlast : ∀ o : Bits, u.output = o →
        ({ iv u with pc := aT, tapes := fun i => if i = rX then frame st ++ o else [] } : LV) =
          headV (frame st ++ u.output) req qc := by
      intro o ho; subst ho; rfl
    have hcl' : aT < cl := by omega
    rcases hok (hhalt u hu) with ⟨hA', hout⟩ | ⟨r, hr, hout⟩
    · 
      have hc := clean_runs (P := P) (A := A) hne regs cl hP3 hcl' st [] m (iv u) Tw
        (iv_pc_A hA') hivR hivT hTwX hTwS hTwZ (fun i _ hiS hi => hTw0 i hiS hi)
        (fun r _ => by rw [hTwρ]; exact hlen r)
      rw [hlast [] hout] at hc
      refine hc.mono ?_
      rw [hT2]; nlinarith
    · 
      have hrmem : r ∈ regs := List.mem_cons_of_mem _
        (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? hr, by simp [insRegs]⟩)
      have hjlt' : regs.idxOf r < regs.length := List.idxOf_lt_length_of_mem hrmem
      have hgetD : regs.getD (regs.idxOf r) 0 = r := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt', Option.getD_some,
          List.getElem_idxOf hjlt']
      set j := regs.idxOf r with hj
      have hjlt : j < regs.length := hjlt'
      have hpc : (iv u).pc = hb + 11 * j := by
        rw [hiv, iv_pc_B (hhalt u hu) hr, hAdef, hAddr, if_pos hrmem]
      have hPj : Placed P (hb + 11 * j) ((hdS ρ r cl).comp (hb + 11 * j)) := by
        have := placed_flatMap_range (P := P) (base := hb)
          (g := fun i => (hdS ρ (regs.getD i 0) cl).comp (hb + 11 * i))
          (fun i => by rw [Stmt.length_comp, hdS_len]) regs.length hP2 j hjlt
        rw [hgetD] at this; exact this
      set Tc := Function.update (Function.update Tw (ρ r) []) rX (u.tapes r ++ Tw rX) with hTc
      have ec := copyVia_evals (s := ρ r) (t := rT1) (d := rX) (hne r).2.2.1 (by simp [rT1, rX])
        (hne r).1 (u.tapes r) Tw (hTwρ r) hTwT1
      have ehd : Evals (hdS ρ r cl) Tw (.jump cl Tc) (1 + (6 * (u.tapes r).length + 2)) :=
        Evals.seq_next ec (Evals.goto cl Tc)
      have hReach := runs_of_evals (P := P) (A := A) ehd
        (by simp [Stmt.NoZ, hdS, copyVia, mvRev, rT1, rX, Zr]) hPj hTwZ
        (by rw [hdS_len]; omega) (iv u) hpc hivR hivT
      have hrX : rX ≠ ρ r := fun e => (hne r).1 e.symm
      have hTcX : Tc rX = u.tapes r := by simp [hTc, hTwX]
      have hTcS : Tc rS = st.reverse := by
        rw [hTc, Function.update_of_ne (by simp [rS, rX]),
          Function.update_of_ne (fun e => (hne r).2.1 e.symm)]; exact hTwS
      have hTcZ : Tc Zr = [] := by
        rw [hTc, Function.update_of_ne (by simp [Zr, rX]),
          Function.update_of_ne (fun e => (hne r).2.2.2 e.symm)]; exact hTwZ
      have hTc0 : ∀ i, i ≠ rX → i ≠ rS → i ∉ regs.map ρ → Tc i = [] := by
        intro i hiX hiS hi
        have hir : i ≠ ρ r := fun e => hi (e ▸ List.mem_map_of_mem hrmem)
        rw [hTc, Function.update_of_ne hiX, Function.update_of_ne hir]; exact hTw0 i hiS hi
      have hTcm : ∀ r' ∈ regs, (Tc (ρ r')).length ≤ m := by
        intro r' _
        rw [hTc, Function.update_of_ne (hne r').1]
        by_cases e : ρ r' = ρ r
        · rw [e]; simp
        · rw [Function.update_of_ne e, hTwρ]; exact hlen r'
      set w1 : LV := { iv u with pc := cl, tapes := Tc } with hw1
      have e3 : ({ w1 with pc := aT, tapes := fun i => if i = rX then frame st ++ u.tapes r else [] } : LV) = headV (frame st ++ u.output) req qc := by
        rw [← hout]; rfl
      have hc : ∀ w ∈ (PMF.pure w1).support, RunsTo P A {v | v.pc = aT} w
          (2 * regs.length * m + regs.length + 4 * st.length + 3)
          (PMF.pure (headV (frame st ++ u.output) req qc)) := by
        intro w hw
        rw [PMF.support_pure, Set.mem_singleton_iff] at hw
        subst hw
        rw [← e3]
        exact clean_runs (P := P) (A := A) hne regs cl hP3 hcl' st (u.tapes r) m
          w1 Tc rfl hivR rfl hTcX hTcS hTcZ hTc0 hTcm
      have hseq := RunsTo.seq (rs_sub (by omega)) (RunsTo.ofReaches hReach) hc
      rw [PMF.pure_bind] at hseq
      refine hseq.mono ?_
      have := hlen r
      rw [hT2]; nlinarith
  have hfin := RunsTo.seq_map iv (rs_sub hiQ) h1 h2
  refine hfin.congr ?_
  rw [hlaw, PMF.bind_map]
  refine pmf_bind_congr _ _ _ fun u hu => ?_
  simp [hhalt u hu]
end
end ZLIPPadding.Padding.ZL
end
section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ZLIPPadding.Padding.ZL
open ZLIPPadding.Padding
noncomputable section
open Classical
namespace EL
def t1 (a : ℕ) (wa : Bits) : Tapes := fun i => if i = a then wa else []
def t2 (a : ℕ) (wa : Bits) (b : ℕ) (wb : Bits) : Tapes :=
  fun i => if i = a then wa else if i = b then wb else []
def Out.erase : Out → Out
  | .halted r _ T => .halted r 0 T
  | o => o
theorem erase_shift (o : Out) (d : ℕ) : Out.erase (o.shift d) = Out.erase o := by
  cases o <;> rfl
theorem unf_some {rest st p : Bits} (h : unframe rest = some (st, p)) :
    ∃ k ≤ 7 * st.length + 6, Evals (unframeS rY rS rT2) (t1 rY rest) (.next (t2 rY p rS st.reverse)) k := by
  obtain ⟨k, hk, he⟩ := unframeS_some (y := rY) (s := rS) (q := rT2) (by decide) (by decide) (by decide)
    h (T := t1 rY rest) (by simp [t1]) (by simp [t1, rT2, rY])
  refine ⟨k, hk, he.congr ?_ rfl⟩
  congr 1; funext i
  simp only [Function.update_apply, t1, t2]
  split_ifs <;> simp_all [rY, rS]
theorem unf_none {rest : Bits} (h : unframe rest = none) (t : Stmt) :
    ∃ off T' k, Evals (.seq (unframeS rY rS rT2) t) (t1 rY rest) (.halted Zr off T') k ∧
      T' Zr = [] ∧ k ≤ 7 * rest.length + 6 := by
  obtain ⟨off, T', k, he, hZ, hk⟩ := unframeS_none (y := rY) (s := rS) (q := rT2) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) h (T := t1 rY rest)
    (by simp [t1]) (by simp [t1, rT2, rY])
  exact ⟨off, T', k, Evals.seq_halted he, by rw [hZ]; simp [t1, rY, Zr], hk⟩
theorem haltH_some {rest st p : Bits} (h : unframe rest = some (st, p)) :
    ∃ off T' k, Evals haltH (t1 rY rest) (.halted rY off T') k ∧ T' rY = p ∧
      k ≤ 7 * st.length + 7 := by
  obtain ⟨k, hk, he⟩ := unf_some h
  exact ⟨_, _, _, Evals.seq_next he (Evals.halt rY _), by simp [t2], by omega⟩
theorem queryH_some (qI : ℕ) {rest st p : Bits} (h : unframe rest = some (st, p)) :
    ∃ k ≤ 7 * st.length + 7, Evals (queryH qI) (t1 rY rest) (.jump qI (t2 rY p rS st.reverse)) k := by
  obtain ⟨k, hk, he⟩ := unf_some h
  exact ⟨_, by omega, Evals.seq_next he (Evals.goto qI _)⟩
theorem coinH_some (cI : ℕ) {rest st p : Bits} (h : unframe rest = some (st, p)) :
    ∃ k ≤ 7 * st.length + 2 * p.length + 8, Evals (coinH cI) (t1 rY rest) (.jump cI (t1 rS st.reverse)) k := by
  obtain ⟨k, hk, he⟩ := unf_some h
  have h2 := clr_evals rY p (t2 rY p rS st.reverse) (by simp [t2])
  have h3 := Evals.seq_next h2 (Evals.goto cI _)
  refine ⟨_, ?_, (Evals.seq_next he h3).congr ?_ rfl⟩
  · omega
  · show Out.jump cI _ = _
    congr 1; funext i
    simp only [Function.update_apply, t1, t2]
    split_ifs <;> simp_all [rY, rS]
theorem unaryH_some (aT : ℕ) {rest st p : Bits} (h : unframe rest = some (st, p)) :
    ∃ k ≤ 11 * st.length + 9 + (p.length + 1) * (10 * binVal p + 10), Evals (unaryH aT) (t1 rY rest)
      (.jump aT (t1 rX (frame st ++ List.replicate (binVal p) true))) k := by
  obtain ⟨k, hk, he⟩ := unf_some h
  obtain ⟨k2, hk2, h2⟩ := unaryConv_evals (y := rY) (x := rX) (t1 := rT1) (t2 := rT2) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) p (t2 rY p rS st.reverse)
    (by simp [t2]) (by simp [t2, rX, rY, rS]) (by simp [t2, rT1, rY, rS]) (by simp [t2, rT2, rY, rS])
  have h3 := rebuild_evals (s := rS) (x := rX) (by decide) st.reverse
    (Function.update (Function.update (t2 rY p rS st.reverse) rY []) rX (List.replicate (binVal p) true))
    (by simp [Function.update_apply, t2, rS, rX, rY])
  have h4 := Evals.seq_next h3 (Evals.goto aT _)
  have h5 := Evals.seq_next h2 h4
  refine ⟨_, ?_, (Evals.seq_next he h5).congr ?_ rfl⟩
  · simp only [List.length_reverse]; omega
  · show Out.jump aT _ = _
    congr 1; funext i
    simp only [Function.update_apply, t1, t2, List.reverse_reverse]
    split_ifs <;> simp_all [rY, rS, rX]
theorem callH_some (ρ : ℕ → ℕ) (hρ : ρ 0 % 4 = 1 ∨ ρ 0 % 4 = 2) (iQ : ℕ) {rest st p : Bits}
    (h : unframe rest = some (st, p)) :
    ∃ k ≤ 7 * st.length + 6 * p.length + 9, Evals (callH ρ iQ) (t1 rY rest)
      (.jump iQ (t2 (ρ 0) p rS st.reverse)) k := by
  obtain ⟨k, hk, he⟩ := unf_some h
  have hne : ∀ c, c % 4 = 0 → ρ 0 ≠ c := by intro c hc h; omega
  have hY : rY ≠ ρ 0 := (hne rY (by decide)).symm
  have hT1 : rT1 ≠ ρ 0 := (hne rT1 (by decide)).symm
  have hS : rS ≠ ρ 0 := (hne rS (by decide)).symm
  have h2 := copyVia_evals (s := rY) (t := rT1) (d := ρ 0) (by decide) hT1 hY p
    (t2 rY p rS st.reverse) (by simp [t2]) (by simp [t2, rT1, rY, rS])
  have h3 := Evals.seq_next h2 (Evals.goto iQ _)
  refine ⟨_, ?_, (Evals.seq_next he h3).congr ?_ rfl⟩
  · omega
  · show Out.jump iQ _ = _
    congr 1; funext i
    simp only [Function.update_apply, t2]
    by_cases h1 : i = ρ 0
    · subst h1; simp [hY.symm, hS.symm]
    · simp only [h1, if_false]
      split_ifs <;> simp_all [rY, rS]
theorem unframe_len : ∀ (w st p : Bits), unframe w = some (st, p) →
    2 * st.length + 1 + p.length = w.length := by
  intro w
  induction w using unframe.induct with
  | case1 => intro st p h; simp [unframe] at h
  | case2 r => intro st p h; simp [unframe] at h; obtain ⟨rfl, rfl⟩ := h; simp; omega
  | case3 => intro st p h; simp [unframe] at h
  | case4 b r ih =>
    intro st p h
    simp only [unframe, Option.map_eq_some_iff] at h
    obtain ⟨⟨st', p'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
    have := ih st' p' h1; simp; omega
theorem t1_upd (a : ℕ) (w w' : Bits) : Function.update (t1 a w) a w' = t1 a w' := by
  funext i; simp only [Function.update_apply, t1]; split_ifs <;> rfl
def NotNext : Out → Prop
  | .next _ => False
  | _ => True
theorem br0' {se s0 s1 : Stmt} {w : Bits} {o : Out} {k : ℕ}
    (h : Evals s0 (t1 rY w) o k) (hno : NotNext o := by trivial) :
    Evals (.br rY se s0 s1) (t1 rY (false :: w)) (o.shift (2 + se.len)) (k + 1) := by
  have := Evals.br_zero (r := rY) (se := se) (s1 := s1) (T := t1 rY (false :: w)) (w := w) (by simp [t1])
    (by rw [t1_upd]; exact h)
  cases o with
  | next T => exact absurd hno id
  | jump j T => exact this
  | halted r off T => exact this
theorem br1' {se s0 s1 : Stmt} {w : Bits} {o : Out} {k : ℕ}
    (h : Evals s1 (t1 rY w) o k) :
    Evals (.br rY se s0 s1) (t1 rY (true :: w)) (o.shift (3 + se.len + s0.len)) (k + 1) :=
  Evals.br_one (r := rY) (T := t1 rY (true :: w)) (w := w) (by simp [t1]) (by rw [t1_upd]; exact h)
theorem brn' {s0 s1 : Stmt} :
    Evals (.br rY (.halt Zr) s0 s1) (t1 rY []) (.halted Zr 1 (t1 rY [])) 2 :=
  Evals.br_nil (T := t1 rY []) (by simp [t1]) (Evals.halt Zr _)
def DispOK (aT qI cI iR iD : ℕ) (y : Bits) (o : Out) (k : ℕ) : Prop :=
  match parseOut y with
  | (.halt, _, p) => ∃ off T', o = .halted rY off T' ∧ T' rY = p ∧ k ≤ 11 * y.length + 20
  | (.bad, _, _) => ∃ off T', o = .halted Zr off T' ∧ T' Zr = [] ∧ k ≤ 11 * y.length + 20
  | (.query, st, p) => o = .jump qI (t2 rY p rS st.reverse) ∧ k ≤ 11 * y.length + 20
  | (.coin, st, _) => o = .jump cI (t1 rS st.reverse) ∧ k ≤ 11 * y.length + 20
  | (.unary, st, p) => o = .jump aT (t1 rX (frame st ++ List.replicate (binVal p) true)) ∧
      k ≤ 11 * y.length + 20 + (y.length + 1) * (10 * binVal p + 10)
  | (.callR, st, p) => o = .jump iR (t2 (ρR 0) p rS st.reverse) ∧ k ≤ 11 * y.length + 20
  | (.callD, st, p) => o = .jump iD (t2 (ρD 0) p rS st.reverse) ∧ k ≤ 11 * y.length + 20
theorem nn_halted {r off : ℕ} {T : Tapes} : NotNext (.halted r off T) := trivial
theorem nn_jump {j : ℕ} {T : Tapes} : NotNext (.jump j T) := trivial
theorem handler_bad (t : Stmt) {rest : Bits} (h : unframe rest = none) :
    ∃ off T' k, Evals (.seq (unframeS rY rS rT2) t) (t1 rY rest) (.halted Zr off T') k ∧
      T' Zr = [] ∧ k ≤ 7 * rest.length + 6 := unf_none h t
theorem dispatch (aT qI cI iR iD : ℕ) (y : Bits) :
    ∃ o k, Evals (DH aT qI cI iR iD) (t1 rY y) o k ∧ DispOK aT qI cI iR iD y o k := by
  rcases y with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩
  · exact ⟨_, _, brn', by simp only [DispOK, parseOut]; exact ⟨_, _, rfl, by simp [t1, rY, Zr], by simp⟩⟩
  · cases b1
    · exact ⟨_, _, br0' brn', by
        simp only [DispOK, parseOut]; exact ⟨_, _, rfl, by simp [t1, rY, Zr], by simp⟩⟩
    · exact ⟨_, _, br1' brn', by
        simp only [DispOK, parseOut]; exact ⟨_, _, rfl, by simp [t1, rY, Zr], by simp⟩⟩
  · cases b1 <;> cases b2
    · exact ⟨_, _, br0' (br0' brn'), by
        simp only [DispOK, parseOut]; exact ⟨_, _, rfl, by simp [t1, rY, Zr], by simp⟩⟩
    · exact ⟨_, _, br0' (br1' brn'), by
        simp only [DispOK, parseOut]; exact ⟨_, _, rfl, by simp [t1, rY, Zr], by simp⟩⟩
    · exact ⟨_, _, br1' (br0' brn'), by
        simp only [DispOK, parseOut]; exact ⟨_, _, rfl, by simp [t1, rY, Zr], by simp⟩⟩
    · exact ⟨_, _, br1' (br1' (Evals.halt Zr _)), by
        simp only [DispOK, parseOut]; exact ⟨_, _, rfl, by simp [t1, rY, Zr], by simp⟩⟩
  · have hl : ∀ st p, unframe rest = some (st, p) → st.length + p.length ≤ rest.length := by
      intro st p h; have := unframe_len rest st p h; omega
    rcases hu : unframe rest with _ | ⟨st, p⟩
    · obtain ⟨off, T', k, he, hZ, hk⟩ := handler_bad (.halt rY) hu
      obtain ⟨off2, T2', k2, he2, hZ2, hk2⟩ := handler_bad (.goto qI) hu
      obtain ⟨off3, T3', k3, he3, hZ3, hk3⟩ := handler_bad (.seq (copyVia rY rT1 (ρR 0)) (.goto iR)) hu
      obtain ⟨off4, T4', k4, he4, hZ4, hk4⟩ := handler_bad (.seq (copyVia rY rT1 (ρD 0)) (.goto iD)) hu
      obtain ⟨off5, T5', k5, he5, hZ5, hk5⟩ := handler_bad (.seq (clr rY) (.goto cI)) hu
      obtain ⟨off6, T6', k6, he6, hZ6, hk6⟩ := handler_bad (.seq (unaryConv rY rX rT1 rT2) (.seq (rebuild rS rX) (.goto aT))) hu
      cases b1 <;> cases b2 <;> cases b3
      · exact ⟨_, _, br0' (br0' (br0' he)), by
          simp only [DispOK, parseOut, hu]; exact ⟨_, _, rfl, hZ, by simp; omega⟩⟩
      · exact ⟨_, _, br0' (br0' (br1' he2)), by
          simp only [DispOK, parseOut, hu]; exact ⟨_, _, rfl, hZ2, by simp; omega⟩⟩
      · exact ⟨_, _, br0' (br1' (br0' he3)), by
          simp only [DispOK, parseOut, hu]; exact ⟨_, _, rfl, hZ3, by simp; omega⟩⟩
      · exact ⟨_, _, br0' (br1' (br1' he4)), by
          simp only [DispOK, parseOut, hu]; exact ⟨_, _, rfl, hZ4, by simp; omega⟩⟩
      · exact ⟨_, _, br1' (br0' (br0' he5)), by
          simp only [DispOK, parseOut, hu]; exact ⟨_, _, rfl, hZ5, by simp; omega⟩⟩
      · exact ⟨_, _, br1' (br0' (br1' he6)), by
          simp only [DispOK, parseOut, hu]; exact ⟨_, _, rfl, hZ6, by simp; omega⟩⟩
      · exact ⟨_, _, br1' (br1' (Evals.halt Zr _)), by
          simp only [DispOK, parseOut, hu]; exact ⟨_, _, rfl, by simp [t1, rY, Zr], by simp⟩⟩
      · exact ⟨_, _, br1' (br1' (Evals.halt Zr _)), by
          simp only [DispOK, parseOut, hu]; exact ⟨_, _, rfl, by simp [t1, rY, Zr], by simp⟩⟩
    · have hl' := hl st p hu
      cases b1 <;> cases b2 <;> cases b3
      · obtain ⟨off, T', k, he, hT, hk⟩ := haltH_some hu
        exact ⟨_, _, br0' (br0' (br0' he)), by
          simp only [DispOK, parseOut, hu, evOf]; exact ⟨_, _, rfl, hT, by simp; omega⟩⟩
      · obtain ⟨k, hk, he⟩ := queryH_some qI hu
        exact ⟨_, _, br0' (br0' (br1' he)), by
          simp only [DispOK, parseOut, hu, evOf]; exact ⟨rfl, by simp; omega⟩⟩
      · obtain ⟨k, hk, he⟩ := callH_some ρR (by decide) iR hu
        exact ⟨_, _, br0' (br1' (br0' he)), by
          simp only [DispOK, parseOut, hu, evOf]; exact ⟨rfl, by simp; omega⟩⟩
      · obtain ⟨k, hk, he⟩ := callH_some ρD (by decide) iD hu
        exact ⟨_, _, br0' (br1' (br1' he)), by
          simp only [DispOK, parseOut, hu, evOf]; exact ⟨rfl, by simp; omega⟩⟩
      · obtain ⟨k, hk, he⟩ := coinH_some cI hu
        exact ⟨_, _, br1' (br0' (br0' he)), by
          simp only [DispOK, parseOut, hu, evOf]; exact ⟨rfl, by simp; omega⟩⟩
      · obtain ⟨k, hk, he⟩ := unaryH_some aT hu
        refine ⟨_, _, br1' (br0' (br1' he)), ?_⟩
        simp only [DispOK, parseOut, hu, evOf]
        refine ⟨rfl, ?_⟩
        have : (p.length + 1) * (10 * binVal p + 10) ≤ (rest.length + 1 + 1 + 1 + 1) * (10 * binVal p + 10) := by
          apply Nat.mul_le_mul_right; omega
        simp only [List.length_cons]; omega
      · exact ⟨_, _, br1' (br1' (Evals.halt Zr _)), by
          simp only [DispOK, parseOut, hu, evOf]; exact ⟨_, _, rfl, by simp [t1, rY, Zr], by simp⟩⟩
      · exact ⟨_, _, br1' (br1' (Evals.halt Zr _)), by
          simp only [DispOK, parseOut, hu, evOf]; exact ⟨_, _, rfl, by simp [t1, rY, Zr], by simp⟩⟩
theorem peval_mono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)
section Layout
variable (M : Turing.TM2ComputableAux Bool Bool) (R D : Program)
theorem placed_self (P : Program) : Placed P 0 P := fun i _ => by simp
theorem placed_eq {P : Program} {a a' : ℕ} {c : List Instruction} (h : Placed P a c) (e : a = a') :
    Placed P a' c := e ▸ h
theorem DH_len' (a b c d e : ℕ) : (DH a b c d e).len = 187 := by
  simp [DH, haltH, queryH, callH, coinH, unaryH, Stmt.len, unframeS, unfLoop, unfBody, clr,
    unaryConv, mvRev, uLoop, dbl, dblLoop, rebuild, rbLoop, copyVia]
theorem qRS_len' (a : ℕ) : (qRS a).len = 12 := rfl
theorem cRS_len' (a : ℕ) : (cRS a).len = 9 := rfl
theorem clearRegs_len : ∀ rs : List ℕ, (clearRegs rs).len = 3 * rs.length
  | [] => rfl
  | r :: rs => by simp only [clearRegs, Stmt.len, clearRegs_len rs, List.length_cons]; simp [clr, Stmt.len]; ring
theorem cleanS_len' (ρ : ℕ → ℕ) (rs : List ℕ) (a : ℕ) : (cleanS ρ rs a).len = 3 * rs.length + 9 := by
  simp only [cleanS, Stmt.len, clearRegs_len, List.length_map]; simp [rebuild, rbLoop, Stmt.len]
structure Lay : Prop where
  p0 : (elProg M R D)[0]? = some (Instruction.push rX false aT)
  pT : Placed (elProg M R D) aT (tm2Code M aT rX rY 5)
  pDH : Placed (elProg M R D) (aD M) ((DH aT (qI M) (cI M) (iR M) (iD M R)).comp (aD M))
  pq : (elProg M R D)[qI M]? = some (Instruction.query rY rX (qI M + 1))
  pqR : Placed (elProg M R D) (qR M) ((qRS aT).comp (qR M))
  pc : (elProg M R D)[cI M]? = some (Instruction.coin rX (cI M + 1))
  pcR : Placed (elProg M R D) (cR M) ((cRS aT).comp (cR M))
  pR1 : Placed (elProg M R D) (iR M)
    (inlineCode (padQ R) ρR (iR M) (hAddr (regsOf (padQ R)) (hRb M R) (cRc M R)) (cRc M R))
  pR2 : Placed (elProg M R D) (hRb M R) (hList ρR (regsOf (padQ R)) (hRb M R) (cRc M R))
  pR3 : Placed (elProg M R D) (cRc M R) ((cleanS ρR (regsOf (padQ R)) aT).comp (cRc M R))
  pD1 : Placed (elProg M R D) (iD M R)
    (inlineCode (padQ D) ρD (iD M R) (hAddr (regsOf (padQ D)) (hDb M R D) (cDc M R D)) (cDc M R D))
  pD2 : Placed (elProg M R D) (hDb M R D) (hList ρD (regsOf (padQ D)) (hDb M R D) (cDc M R D))
  pD3 : Placed (elProg M R D) (cDc M R D) ((cleanS ρD (regsOf (padQ D)) aT).comp (cDc M R D))
theorem lay : Lay M R D := by
  have h := placed_self (elProg M R D)
  conv at h => arg 3; unfold elProg
  simp only [Placed.append, List.length_append, List.length_cons, List.length_nil,
    Stmt.length_comp, inlineCode, List.length_map, hList_length, tm2Code_length] at h
  simp only [DH_len', qRS_len', cRS_len', cleanS_len'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  have E : ∀ (a a' : ℕ) (c : List Instruction), Placed (elProg M R D) a c → a = a' →
      Placed (elProg M R D) a' c := fun _ _ _ h e => e ▸ h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using Placed.single.mp h0
  · exact E _ _ _ h1 rfl
  · exact E _ _ _ h2 (by simp [aD, LT, aT])
  · exact Placed.single.mp (E _ _ _ h3 (by simp [qI, aD, LT, aT, DH_len']))
  · exact E _ _ _ h4 (by simp [qR, qI, aD, LT, aT, DH_len'])
  · exact Placed.single.mp (E _ _ _ h5 (by simp [cI, qR, qI, aD, LT, aT, DH_len', qRS_len']))
  · exact E _ _ _ h6 (by simp [cR, cI, qR, qI, aD, LT, aT, DH_len', qRS_len'])
  · exact E _ _ _ h7 (by simp [iR, cR, cI, qR, qI, aD, LT, aT, DH_len', qRS_len', cRS_len'])
  · exact E _ _ _ h8 (by simp [hRb, iR, cR, cI, qR, qI, aD, LT, aT, DH_len', qRS_len', cRS_len'])
  · exact E _ _ _ h9 (by simp [cRc, hRb, iR, cR, cI, qR, qI, aD, LT, aT, DH_len', qRS_len', cRS_len'])
  · exact E _ _ _ h10 (by
      simp [iD, cRc, hRb, iR, cR, cI, qR, qI, aD, LT, aT, DH_len', qRS_len', cRS_len', cleanS_len'])
  · exact E _ _ _ h11 (by
      simp [hDb, iD, cRc, hRb, iR, cR, cI, qR, qI, aD, LT, aT, DH_len', qRS_len', cRS_len', cleanS_len'])
  · exact E _ _ _ h12 (by
      simp [cDc, hDb, iD, cRc, hRb, iR, cR, cI, qR, qI, aD, LT, aT, DH_len', qRS_len', cRS_len',
        cleanS_len'])
end Layout
theorem tev_le (C L m S F a1 a2 a3 : ℕ) (h1 : a1 ≤ C * (m + 2*S + 1))
    (h2 : a2 ≤ 11*S + 20 + (S+1)*(10*S+10)) (h3 : a3 ≤ 6*S + 5 + F + (2*L+10)*(2*S+F+1)) :
    a1 + a2 + a3 ≤ (C + 4*L + 200) * (m + S + F + 1) * (S + 1) := by
  nlinarith [Nat.zero_le (C*m*S), Nat.zero_le (C*S*S), Nat.zero_le (C*F*S), Nat.zero_le (C*F),
    Nat.zero_le (L*m*S), Nat.zero_le (L*m), Nat.zero_le (L*S*S), Nat.zero_le (L*F*S), Nat.zero_le (L*S),
    Nat.zero_le (L*F), Nat.zero_le (m*S), Nat.zero_le (S*S), Nat.zero_le (F*S), Nat.zero_le (C*S),
    Nat.zero_le (C*m), Nat.zero_le m, Nat.zero_le L]
variable {P : Program} {A : Oracle}
theorem lstep_query_none {v : LV} {s d j : ℕ} (hr : v.running = true)
    (hP : P[v.pc]? = some (Instruction.query s d j)) (hd : decGram (v.tapes s) = none) :
    lstep P A v = PMF.pure { v.upd d [] with pc := j, qcost := v.qcost + ((v.tapes s).length + 1) ^ 3 } := by
  unfold lstep; simp [hr, hP, hd]
theorem lstep_query_some {v : LV} {s d j : ℕ} {H : Σ n : ℕ, ZMat n} (hr : v.running = true)
    (hP : P[v.pc]? = some (Instruction.query s d j)) (hd : decGram (v.tapes s) = some H) :
    lstep P A v = (A H.1 H.2).map fun q =>
      ({ v.upd d (encVec q) with pc := j, requests := H :: v.requests, qcost := v.qcost + ((v.tapes s).length + 1) ^ 3 + (encVec q).length } : LV) := by
  unfold lstep; simp [hr, hP, hd]
theorem lstep_coin {v : LV} {r j : ℕ} (hr : v.running = true)
    (hP : P[v.pc]? = some (Instruction.coin r j)) :
    lstep P A v = (PMF.bernoulli (1/2) (by norm_num)).map fun b =>
      { v.upd r (b :: v.tapes r) with pc := j } := by
  unfold lstep; simp [hr, hP]
theorem seqR {S R1 : Set LV} (hS : S ⊆ R1) {v v1 : LV} {T1 T2 : ℕ} {μ : PMF LV}
    (h1 : Reaches P A R1 v T1 v1) (h2 : RunsTo P A S v1 T2 μ) : RunsTo P A S v (T1 + T2) μ := by
  have := RunsTo.seq (κ := fun _ => μ) hS (RunsTo.ofReaches h1)
    (fun v' hv' => by rw [PMF.support_pure] at hv'; subst hv'; exact h2)
  simpa using this
theorem reach_eq {R : Set LV} {v v' v'' : LV} {t : ℕ} (h : Reaches P A R v t v') (e : v' = v'') :
    Reaches P A R v t v'' := e ▸ h
theorem DH_noZ (a b c d e : ℕ) : (DH a b c d e).NoZ := by
  simp [Stmt.NoZ, DH, haltH, queryH, callH, coinH, unaryH, unframeS, unfLoop, unfBody, clr,
    unaryConv, mvRev, uLoop, dbl, dblLoop, rebuild, rbLoop, copyVia, rY, rS, rT1, rT2, rX, Zr, ρR, ρD]
theorem qRS_noZ (a : ℕ) : (qRS a).NoZ := by
  simp [Stmt.NoZ, qRS, clr, rebuild, rbLoop, rY, rS, rX, Zr]
theorem cRS_noZ (a : ℕ) : (cRS a).NoZ := by
  simp [Stmt.NoZ, cRS, rebuild, rbLoop, rS, rX, Zr]
def t3 (a : ℕ) (wa : Bits) (b : ℕ) (wb : Bits) (c : ℕ) (wc : Bits) : Tapes :=
  fun i => if i = a then wa else if i = b then wb else if i = c then wc else []
theorem qRS_reach (M : Turing.TM2ComputableAux Bool Bool) (R D : Program) (A : Oracle)
    (st p w : Bits) (req : Req) (qc : ℕ) :
    Reaches (elProg M R D) A (region (qR M) (qRS aT).len)
      ⟨qR M, t3 rY p rS st.reverse rX w, true, [], req, qc⟩
      (1 + (4 * st.length + 2) + (2 * p.length + 1)) (headV (frame st ++ w) req qc) := by
  have h1 := clr_evals rY p (t3 rY p rS st.reverse rX w) (by simp [t3])
  have h2 := rebuild_evals (s := rS) (x := rX) (by decide) st.reverse
    (Function.update (t3 rY p rS st.reverse rX w) rY []) (by simp [t3, Function.update_apply, rS, rY])
  have h3 := Evals.seq_next h1 (Evals.seq_next h2 (Evals.goto aT _))
  obtain ⟨f, hf⟩ := h3
  have := (comp_correct (elProg M R D) A f (qRS aT) (qR M) _ _ _ hf (qRS_noZ aT) (lay M R D).pqR
    (by simp [t3, Zr, rY, rS, rX]) (by
      intro j T' hj
      simp only [Out.shift] at hj
      cases hj; simp [qR, qI, aD, aT, qRS_len'])
    ⟨qR M, t3 rY p rS st.reverse rX w, true, [], req, qc⟩ rfl rfl rfl).1
  refine reach_eq (by simpa [List.length_reverse] using this) ?_
  simp only [outView, Out.shift, headV]
  congr 1
  funext i
  simp only [Function.update_apply, t3, List.reverse_reverse]
  split_ifs <;> simp_all [rY, rS, rX]
theorem cRS_reach (M : Turing.TM2ComputableAux Bool Bool) (R D : Program) (A : Oracle)
    (st w : Bits) (req : Req) (qc : ℕ) :
    Reaches (elProg M R D) A (region (cR M) (cRS aT).len)
      ⟨cR M, t2 rX w rS st.reverse, true, [], req, qc⟩
      (1 + (4 * st.length + 2)) (headV (frame st ++ w) req qc) := by
  have h2 := rebuild_evals (s := rS) (x := rX) (by decide) st.reverse
    (t2 rX w rS st.reverse) (by simp [t2, rS, rX])
  have h3 := Evals.seq_next h2 (Evals.goto aT _)
  obtain ⟨f, hf⟩ := h3
  have := (comp_correct (elProg M R D) A f (cRS aT) (cR M) _ _ _ hf (cRS_noZ aT) (lay M R D).pcR
    (by simp [t2, Zr, rS, rX]) (by
      intro j T' hj
      simp only [Out.shift] at hj
      cases hj; simp [cR, cI, qR, qI, aD, aT, qRS_len', cRS_len'])
    ⟨cR M, t2 rX w rS st.reverse, true, [], req, qc⟩ rfl rfl rfl).1
  refine reach_eq (by simpa [List.length_reverse] using this) ?_
  simp only [outView, Out.shift, headV]
  congr 1
  funext i
  simp only [Function.update_apply, t2, List.reverse_reverse]
  split_ifs <;> simp_all [rS, rX]
theorem tm2Code_pos (M : Turing.TM2ComputableAux Bool Bool) (a X Y base : ℕ) :
    0 < (tm2Code M a X Y base).length := by
  simp only [tm2Code, T2.code0_length, T2.lenIn, T2.inS, Stmt.len]; omega
theorem step_map {S : Set LV} {v : LV} {T : ℕ} {β : Type} {μ : PMF β} (g : β → LV)
    {κ : β → PMF LV} (hv : v ∉ S) (h0 : lstep P A v = μ.map g)
    (h : ∀ b ∈ μ.support, RunsTo P A S (g b) T (κ b)) :
    RunsTo P A S v (T + 1) (μ.bind κ) := by
  have h1 := RunsTo.step (κ := fun w => kexec (lstep P A) S T w) hv h0 (fun w hw => by
    rw [PMF.support_map, Set.mem_image] at hw
    obtain ⟨b, hb, rfl⟩ := hw
    have e := (h b hb).1 T le_rfl
    rw [e]; exact h b hb)
  refine h1.congr ?_
  rw [PMF.bind_map]
  exact pmf_bind_congr _ _ _ fun b hb => (h b hb).1 T le_rfl
theorem parseOut_len (y : Bits) : (parseOut y).2.1.length + (parseOut y).2.2.length ≤ y.length := by
  unfold parseOut
  split
  · rename_i b1 b2 b3 rest
    rcases hu : unframe rest with _ | ⟨st, p⟩
    · simp
    · have := unframe_len rest st p hu; simp; omega
  · simp
theorem q_none_step (M : Turing.TM2ComputableAux Bool Bool) (P : Program) (A : Oracle)
    (hP : P[qI M]? = some (Instruction.query rY rX (qI M + 1)))
    (st p : Bits) (req : Req) (qc : ℕ) (hg : decGram p = none) :
    lstep P A ⟨qI M, t2 rY p rS st.reverse, true, [], req, qc⟩ =
      PMF.pure ⟨qR M, t3 rY p rS st.reverse rX [], true, [], req, qc + (p.length + 1) ^ 3⟩ := by
  have hpq : P[(⟨qI M, t2 rY p rS st.reverse, true, [], req, qc⟩ : LV).pc]? =
      some (Instruction.query rY rX (qI M + 1)) := hP
  have hT : (t2 rY p rS st.reverse) rY = p := by simp [t2]
  rw [lstep_query_none rfl hpq (by show decGram (t2 rY p rS st.reverse rY) = none; rw [hT]; exact hg)]
  congr 1
  simp only [LV.upd, hT]
  congr 1
  funext i; simp only [Function.update_apply, t2, t3]; split_ifs <;> simp_all [rX, rY, rS]
theorem q_some_step (M : Turing.TM2ComputableAux Bool Bool) (P : Program) (A : Oracle)
    (hP : P[qI M]? = some (Instruction.query rY rX (qI M + 1)))
    (st p : Bits) (req : Req) (qc : ℕ) {H : Σ n : ℕ, ZMat n} (hg : decGram p = some H) :
    lstep P A ⟨qI M, t2 rY p rS st.reverse, true, [], req, qc⟩ =
      (A H.1 H.2).map fun q => (⟨qR M, t3 rY p rS st.reverse rX (encVec q), true, [], H :: req,
        qc + (p.length + 1) ^ 3 + (encVec q).length⟩ : LV) := by
  have hpq : P[(⟨qI M, t2 rY p rS st.reverse, true, [], req, qc⟩ : LV).pc]? =
      some (Instruction.query rY rX (qI M + 1)) := hP
  have hT : (t2 rY p rS st.reverse) rY = p := by simp [t2]
  rw [lstep_query_some rfl hpq (by show decGram (t2 rY p rS st.reverse rY) = some H; rw [hT]; exact hg)]
  congr 1; funext q
  simp only [LV.upd, hT]
  congr 1
  funext i; simp only [Function.update_apply, t2, t3]; split_ifs <;> simp_all [rX, rY, rS]
theorem coin_step (M : Turing.TM2ComputableAux Bool Bool) (P : Program) (A : Oracle)
    (hP : P[cI M]? = some (Instruction.coin rX (cI M + 1)))
    (st : Bits) (req : Req) (qc : ℕ) :
    lstep P A ⟨cI M, t1 rS st.reverse, true, [], req, qc⟩ =
      (PMF.bernoulli (1/2) (by norm_num)).map fun b =>
        (⟨cR M, t2 rX [b] rS st.reverse, true, [], req, qc⟩ : LV) := by
  have hpc : P[(⟨cI M, t1 rS st.reverse, true, [], req, qc⟩ : LV).pc]? =
      some (Instruction.coin rX (cI M + 1)) := hP
  rw [lstep_coin rfl hpc]
  congr 1; funext b
  simp only [LV.upd]
  congr 1
  funext i; simp only [Function.update_apply, t1, t2]; split_ifs <;> simp_all [rX, rS]
end EL
open EL in
set_option maxHeartbeats 2000000 in
theorem el_run (ctrl : Bits → Bits) (M : Turing.TM2ComputableAux Bool Bool)
    (hfin : ∀ k, Finite (M.tm.Γ k)) (tm : Polynomial ℕ)
    (hM : ∀ x : Bits, Turing.TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun)
      (some ((ctrl x).map M.outputAlphabet.invFun)) (tm.eval x.length))
    (R D : Program) (hR : NoQueries R) (hD : NoQueries D) (fR fD : Bits → ℕ) :
    ∃ c : ℕ, ∀ (A : Oracle) (S F e : ℕ) (x : Bits) (req : Req) (qc : ℕ),
      ElOK ctrl R D fR fD A S F e x →
      ∃ μ : PMF LV, RunsTo (elProg M R D) A ∅ (headV x req qc)
          (e * (c * (tm.eval S + S + F + 1) * (S + 1))) μ ∧
        μ.map nrm = (absRun ctrl R D fR fD A e x req qc).map toNrm ∧
        ∀ v ∈ μ.support, v.running = false := by
  obtain ⟨C, hC⟩ := tm2_correct M hfin rX rY 5 (by decide) (by decide) (by decide) (by decide)
    (by decide)
  refine ⟨C + 4 * ((regsOf (padQ R)).length + (regsOf (padQ D)).length) + 200, ?_⟩
  intro A S F
  set L := (regsOf (padQ R)).length + (regsOf (padQ D)).length with hL
  set Tev := (C + 4 * L + 200) * (tm.eval S + S + F + 1) * (S + 1) with hTev
  set P := elProg M R D with hPdef
  have hlay := lay M R D
  suffices key : ∀ e x req qc, ElOK ctrl R D fR fD A S F e x →
      RunsTo P A ∅ (headV x req qc) (e * Tev) (kexec (lstep P A) ∅ (e * Tev) (headV x req qc)) ∧
      (kexec (lstep P A) ∅ (e * Tev) (headV x req qc)).map nrm =
        (absRun ctrl R D fR fD A e x req qc).map toNrm ∧
      ∀ v ∈ (kexec (lstep P A) ∅ (e * Tev) (headV x req qc)).support, v.running = false by
    intro e x req qc h; exact ⟨_, key e x req qc h⟩
  intro e
  induction e with
  | zero => intro x req qc h; simp [ElOK] at h
  | succ e ih =>
  intro x req qc hx
  suffices H : ∃ Ttot μc, Ttot ≤ (e + 1) * Tev ∧ RunsTo P A ∅ (headV x req qc) Ttot μc ∧
      μc.map nrm = (absRun ctrl R D fR fD A (e + 1) x req qc).map toNrm ∧
      ∀ v ∈ μc.support, v.running = false by
    obtain ⟨Ttot, μc, hT, hRun, hm, hh⟩ := H
    have hK : kexec (lstep P A) ∅ ((e + 1) * Tev) (headV x req qc) = μc := hRun.1 _ hT
    rw [hK]; exact ⟨hRun.mono hT, hm, hh⟩
  have IH : ∀ x' req' qc', ElOK ctrl R D fR fD A S F e x' →
      RunsTo P A ∅ (headV x' req' qc') (e * Tev) (kexec (lstep P A) ∅ (e * Tev) (headV x' req' qc')) :=
    fun x' req' qc' h => (ih x' req' qc' h).1
  rw [ElOK] at hx
  obtain ⟨hxS, hyS, hm⟩ := hx
  set y := ctrl x with hy
  set v1 : LV := ⟨aD M, t1 rY y, true, [], req, qc⟩ with hv1
  have hT2 : Reaches P A (region aT (tm2Code M aT rX rY 5).length) (headV x req qc)
      (C * (tm.eval x.length + x.length + y.length + 1)) v1 := by
    refine reach_eq (hC P A aT hlay.pT x y (tm.eval x.length) (hM x) (headV x req qc) rfl rfl
      (by simp [headV]) (by simp [headV, rY, rX]) (by simp [headV, Zr, rX])
      (fun j hj => by simp [headV, rX]; omega)) ?_
    simp only [headV, hv1]
    congr 1
    all_goals first
      | (funext i; simp only [Function.update_apply, t1]; split_ifs <;> simp_all [rX, rY])
      | (rw [tm2Code_length]; simp only [aD, LT, aT]; try omega)
  have hT2b : C * (tm.eval x.length + x.length + y.length + 1) ≤ C * (tm.eval S + 2 * S + 1) := by
    apply Nat.mul_le_mul_left
    have := peval_mono tm hxS
    omega
  obtain ⟨o, k, ⟨f, hf⟩, hdisp⟩ := dispatch aT (qI M) (cI M) (iR M) (iD M R) y
  have hDR : (∀ j T', o = .jump j T' → ¬ (aD M ≤ j ∧ j < aD M + (DH aT (qI M) (cI M) (iR M) (iD M R)).len)) →
      Reaches P A (region (aD M) (DH aT (qI M) (cI M) (iR M) (iD M R)).len) v1 k
        (outView v1 (aD M) (DH aT (qI M) (cI M) (iR M) (iD M R)).len o) := fun hj =>
    (comp_correct P A f _ (aD M) _ o k hf (DH_noZ _ _ _ _ _) hlay.pDH (by simp [t1, Zr, rY]) hj v1
      rfl rfl rfl).1
  have hpl := parseOut_len y
  have hpos := tm2Code_pos M 0 rX rY 5
  have hE := Set.empty_subset (region aT (tm2Code M aT rX rY 5).length)
  have hE2 := Set.empty_subset (region (aD M) (DH aT (qI M) (cI M) (iR M) (iD M R)).len)
  unfold DispOK at hdisp
  rcases hpo : parseOut y with ⟨ev, st, p⟩
  rw [hpo] at hdisp hm hpl
  simp only at hpl
  have hle : ∀ a2 a3 : ℕ, a2 ≤ 11 * S + 20 + (S + 1) * (10 * S + 10) →
      a3 ≤ 6 * S + 5 + F + (2 * L + 10) * (2 * S + F + 1) →
      C * (tm.eval x.length + x.length + y.length + 1) + a2 + a3 ≤ Tev := fun a2 a3 h2 h3 =>
    tev_le C L (tm.eval S) S F _ a2 a3 hT2b h2 h3
  have hTev1 : ∀ a, a ≤ Tev → a + e * Tev ≤ (e + 1) * Tev := fun a ha => by
    rw [Nat.succ_mul]; omega
  cases ev
  · 
    obtain ⟨off, T', rfl, hTp, hk⟩ := hdisp
    refine ⟨_, _, ?_, seqR hE hT2 (seqR hE2 (hDR (by intro j T'' h; cases h))
      (RunsTo.stop (stopped_halted rfl))), ?_, ?_⟩
    · have := hTev1 _ (hle k 0 (by nlinarith) (by omega)); omega
    · simp only [absRun, ← hy, hpo, PMF.pure_map]
      simp [nrm, toNrm, outView, hTp, hv1]
    · intro v hv; rw [PMF.support_pure] at hv; subst hv; rfl
  · 
    obtain ⟨rfl, hk⟩ := hdisp
    have hreach := hDR (by
      intro j T' h; injection h with h1 h2; subst h1
      simp only [qI, DH_len']; omega)
    have hk' : k ≤ 11 * S + 20 + (S + 1) * (10 * S + 10) := by nlinarith
    have hq0 : 1 + (4 * st.length + 2) + (2 * p.length + 1) + 1 ≤ 6 * S + 5 := by omega
    rcases hg : decGram p with _ | H
    · have hst := q_none_step M P A hlay.pq st p req qc hg
      have hq := qRS_reach M R D A st p [] req (qc + (p.length + 1) ^ 3)
      rw [List.append_nil] at hq
      have hrest := RunsTo.step (κ := fun _ => kexec (lstep P A) ∅ (e * Tev)
          (headV (frame st) req (qc + (p.length + 1) ^ 3))) (fun h => (Set.mem_empty_iff_false _).mp h) hst
        (fun v' hv' => by
          rw [PMF.support_pure] at hv'; subst hv'
          exact seqR (Set.empty_subset _) hq (IH _ _ _ (hm.1 hg)))
      refine ⟨_, _, ?_, seqR hE hT2 (seqR hE2 hreach hrest), ?_, ?_⟩
      · have := hTev1 _ (hle k (1 + (4 * st.length + 2) + (2 * p.length + 1) + 1) hk' (by omega))
        omega
      · simp only [PMF.pure_bind]
        rw [(ih _ _ _ (hm.1 hg)).2.1]
        simp only [absRun, ← hy, hpo, hg]
      · simp only [PMF.pure_bind]; exact (ih _ _ _ (hm.1 hg)).2.2
    · have hst := q_some_step M P A hlay.pq st p req qc hg
      have hEl : ∀ q ∈ (A H.1 H.2).support, ElOK ctrl R D fR fD A S F e (frame st ++ encVec q) :=
        fun q hq => hm.2 H hg q ((PMF.mem_support_iff _ _).mp hq)
      have hrest := step_map (S := ∅) (κ := fun q => kexec (lstep P A) ∅ (e * Tev)
          (headV (frame st ++ encVec q) (H :: req) (qc + (p.length + 1) ^ 3 + (encVec q).length)))
        _ (by simp) hst (fun q hq => seqR (Set.empty_subset _)
          (qRS_reach M R D A st p (encVec q) (H :: req) _) (IH _ _ _ (hEl q hq)))
      refine ⟨_, _, ?_, seqR hE hT2 (seqR hE2 hreach hrest), ?_, ?_⟩
      · have := hTev1 _ (hle k (1 + (4 * st.length + 2) + (2 * p.length + 1) + 1) hk' (by omega))
        omega
      · simp only [absRun, ← hy, hpo, hg, PMF.map_bind]
        exact pmf_bind_congr _ _ _ fun q hq => (ih _ _ _ (hEl q hq)).2.1
      · intro v hv
        rw [PMF.mem_support_bind_iff] at hv
        obtain ⟨q, hq, hv⟩ := hv
        exact (ih _ _ _ (hEl q hq)).2.2 v hv
  · 
    obtain ⟨rfl, hk⟩ := hdisp
    obtain ⟨hFR, hel⟩ := hm
    have hreach := hDR (by
      intro j T' h; injection h with h1 h2; subst h1
      simp only [iR, cR, cI, qR, qI, DH_len', qRS_len']; omega)
    have hF : ∀ o ∈ (lawOf R (fR p) p).support, o ≠ none := by
      intro o ho; obtain ⟨w, rfl, _⟩ := hel o ho; simp
    have hcall := call_correct R hR ρR (fun a b h => by simp only [ρR] at h; omega)
      (fun r => by simp only [ρR]; omega) P A (iR M) (hRb M R) (cRc M R) hlay.pR1 hlay.pR2
      hlay.pR3 rfl rfl (by simp only [iR, cR, cI, qR, qI, aD, aT, DH_len', qRS_len']; omega)
      st p (fR p) hF req qc
    have hrest := RunsTo.seq (κ := fun v => kexec (lstep P A) ∅ (e * Tev) v)
      (Set.empty_subset _) hcall (fun v' hv' => by
        rw [PMF.mem_support_bind_iff] at hv'
        obtain ⟨o, ho, hv'⟩ := hv'
        rw [PMF.support_pure] at hv'; subst hv'
        obtain ⟨w, rfl, hw⟩ := hel o ho
        exact IH _ _ _ hw)
    have hLr : (regsOf (padQ R)).length ≤ L := by omega
    refine ⟨_, _, ?_, seqR hE hT2 (seqR hE2 hreach hrest), ?_, ?_⟩
    · have hk' : k ≤ 11 * S + 20 + (S + 1) * (10 * S + 10) := by nlinarith
      have h3 : fR p + (2 * (regsOf (padQ R)).length + 10) * (p.length + st.length + fR p + 1) ≤
          6 * S + 5 + F + (2 * L + 10) * (2 * S + F + 1) := by
        have : (2 * (regsOf (padQ R)).length + 10) * (p.length + st.length + fR p + 1) ≤
            (2 * L + 10) * (2 * S + F + 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
      have := hTev1 _ (hle k _ hk' h3)
      omega
    · simp only [absRun, ← hy, hpo, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
      refine pmf_bind_congr _ _ _ fun o ho => ?_
      obtain ⟨w, rfl, hw⟩ := hel o ho
      simpa using (ih _ _ _ hw).2.1
    · intro v hv
      rw [PMF.mem_support_bind_iff] at hv
      obtain ⟨v', hv', hv⟩ := hv
      rw [PMF.mem_support_bind_iff] at hv'
      obtain ⟨o, ho, hv'⟩ := hv'
      rw [PMF.support_pure] at hv'; subst hv'
      obtain ⟨w, rfl, hw⟩ := hel o ho
      exact (ih _ _ _ hw).2.2 v hv
  · 
    obtain ⟨rfl, hk⟩ := hdisp
    obtain ⟨hFD, hel⟩ := hm
    have hreach := hDR (by
      intro j T' h; injection h with h1 h2; subst h1
      simp only [iD, cRc, hRb, iR, cR, cI, qR, qI, DH_len', qRS_len', cRS_len']; omega)
    have hF : ∀ o ∈ (lawOf D (fD p) p).support, o ≠ none := by
      intro o ho; obtain ⟨w, rfl, _⟩ := hel o ho; simp
    have hcall := call_correct D hD ρD (fun a b h => by simp only [ρD] at h; omega)
      (fun r => by simp only [ρD]; omega) P A (iD M R) (hDb M R D) (cDc M R D) hlay.pD1 hlay.pD2
      hlay.pD3 rfl rfl
      (by simp only [iD, cRc, hRb, iR, cR, cI, qR, qI, aD, aT, DH_len', qRS_len', cRS_len']; omega)
      st p (fD p) hF req qc
    have hrest := RunsTo.seq (κ := fun v => kexec (lstep P A) ∅ (e * Tev) v)
      (Set.empty_subset _) hcall (fun v' hv' => by
        rw [PMF.mem_support_bind_iff] at hv'
        obtain ⟨o, ho, hv'⟩ := hv'
        rw [PMF.support_pure] at hv'; subst hv'
        obtain ⟨w, rfl, hw⟩ := hel o ho
        exact IH _ _ _ hw)
    have hLr : (regsOf (padQ D)).length ≤ L := by omega
    refine ⟨_, _, ?_, seqR hE hT2 (seqR hE2 hreach hrest), ?_, ?_⟩
    · have hk' : k ≤ 11 * S + 20 + (S + 1) * (10 * S + 10) := by nlinarith
      have h3 : fD p + (2 * (regsOf (padQ D)).length + 10) * (p.length + st.length + fD p + 1) ≤
          6 * S + 5 + F + (2 * L + 10) * (2 * S + F + 1) := by
        have : (2 * (regsOf (padQ D)).length + 10) * (p.length + st.length + fD p + 1) ≤
            (2 * L + 10) * (2 * S + F + 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
      have := hTev1 _ (hle k _ hk' h3)
      omega
    · simp only [absRun, ← hy, hpo, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
      refine pmf_bind_congr _ _ _ fun o ho => ?_
      obtain ⟨w, rfl, hw⟩ := hel o ho
      simpa using (ih _ _ _ hw).2.1
    · intro v hv
      rw [PMF.mem_support_bind_iff] at hv
      obtain ⟨v', hv', hv⟩ := hv
      rw [PMF.mem_support_bind_iff] at hv'
      obtain ⟨o, ho, hv'⟩ := hv'
      rw [PMF.support_pure] at hv'; subst hv'
      obtain ⟨w, rfl, hw⟩ := hel o ho
      exact (ih _ _ _ hw).2.2 v hv
  · 
    obtain ⟨rfl, hk⟩ := hdisp
    have hreach := hDR (by
      intro j T' h; injection h with h1 h2; subst h1
      simp only [cI, qR, qI, DH_len', qRS_len']; omega)
    have hst := coin_step M P A hlay.pc st req qc
    have hrest := step_map (S := ∅) (κ := fun b => kexec (lstep P A) ∅ (e * Tev)
        (headV (frame st ++ [b]) req qc))
      _ (by simp) hst (fun b _ => seqR (Set.empty_subset _)
        (cRS_reach M R D A st [b] req qc) (IH _ _ _ (hm b)))
    refine ⟨_, _, ?_, seqR hE hT2 (seqR hE2 hreach hrest), ?_, ?_⟩
    · have hk' : k ≤ 11 * S + 20 + (S + 1) * (10 * S + 10) := by nlinarith
      have := hTev1 _ (hle k (1 + (4 * st.length + 2) + 1) hk' (by omega))
      omega
    · simp only [absRun, ← hy, hpo, PMF.map_bind]
      exact pmf_bind_congr _ _ _ fun b _ => (ih _ _ _ (hm b)).2.1
    · intro v hv
      rw [PMF.mem_support_bind_iff] at hv
      obtain ⟨b, _, hv⟩ := hv
      exact (ih _ _ _ (hm b)).2.2 v hv
  · 
    obtain ⟨rfl, hk⟩ := hdisp
    obtain ⟨hbS, hel⟩ := hm
    have hreach := hDR (by
      intro j T' h; injection h with h1 h2; subst h1
      simp only [aD, LT, aT]; omega)
    refine ⟨_, _, ?_, seqR hE hT2 (seqR hE2 hreach (IH _ _ _ hel)), ?_, ?_⟩
    · have hk' : k ≤ 11 * S + 20 + (S + 1) * (10 * S + 10) := by
        have : (y.length + 1) * (10 * binVal p + 10) ≤ (S + 1) * (10 * S + 10) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      have := hTev1 _ (hle k 0 hk' (by omega))
      omega
    · rw [(ih _ _ _ hel).2.1]
      simp only [absRun, ← hy, hpo]
      rfl
    · exact (ih _ _ _ hel).2.2
  · 
    obtain ⟨off, T', rfl, hTp, hk⟩ := hdisp
    refine ⟨_, _, ?_, seqR hE hT2 (seqR hE2 (hDR (by intro j T'' h; cases h))
      (RunsTo.stop (stopped_halted rfl))), ?_, ?_⟩
    · have := hTev1 _ (hle k 0 (by nlinarith) (by omega)); omega
    · simp only [absRun, ← hy, hpo, PMF.pure_map]
      simp [nrm, toNrm, outView, hTp, hv1]
    · intro v hv; rw [PMF.support_pure] at hv; subst hv; rfl
end
end ZLIPPadding.Padding.ZL
end
section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ZLIPPadding.Padding.ZL
open ZLIPPadding.Padding
noncomputable section
open Classical
namespace EX
theorem step_ticks {P : Program} {A : Oracle} (c : Configuration) :
    ∀ c1 ∈ (step P A c).support, c1.ticks ≤ c.ticks + 1 := by
  intro c1 h
  unfold step at h
  by_cases hr : c.running = false
  · simp [hr] at h; subst h; omega
  · have hr' : c.running = true := by simpa using hr
    simp only [hr', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    rcases hP : (P[c.pc]? : Option Instruction) with _ | ⟨ins⟩
    · simp [hP] at h; subst h; simp
    · cases ins with
      | push r b j => simp [hP, store] at h; subst h; simp
      | pop r e z o =>
        rcases ht : c.tapes r with _ | ⟨b, w⟩
        · simp [hP, ht, store] at h; subst h; simp
        · simp [hP, ht, store] at h; subst h; simp
      | coin r j =>
        simp [hP, store] at h
        rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      | query s d j =>
        rcases hd : decGram (c.tapes s) with _ | ⟨H⟩
        · simp [hP, hd, store] at h; subst h; simp
        · simp [hP, hd, store] at h; obtain ⟨_, _, rfl⟩ := h; simp
      | halt r => simp [hP] at h; subst h; simp
theorem executeFrom_ticks {P : Program} {A : Oracle} (t : ℕ) (c : Configuration) :
    ∀ c' ∈ (executeFrom P A t c).support, c'.ticks ≤ c.ticks + t := by
  induction t generalizing c with
  | zero => intro c' hc'; simp [executeFrom] at hc'; subst hc'; omega
  | succ t ih =>
    intro c' hc'
    simp only [executeFrom, PMF.mem_support_bind_iff] at hc'
    obtain ⟨c1, hc1, hc'⟩ := hc'
    have := ih c1 c' hc'
    have := step_ticks c c1 hc1
    omega
theorem lstep_init (M : Turing.TM2ComputableAux Bool Bool) (R D : Program) (A : Oracle)
    (input : Bits) :
    lstep (elProg M R D) A (lv (elProg M R D) (initial input)) =
      PMF.pure (headV (false :: input) [] 0) := by
  unfold lstep
  simp [lv, initial, elProg, headV, LV.upd, rX, aT]
  congr 2
  funext i
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi]
end EX
open EX in
theorem el_execute (ctrl : Bits → Bits) (M : Turing.TM2ComputableAux Bool Bool)
    (hfin : ∀ k, Finite (M.tm.Γ k)) (tm : Polynomial ℕ)
    (hM : ∀ x : Bits, Turing.TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun)
      (some ((ctrl x).map M.outputAlphabet.invFun)) (tm.eval x.length))
    (R D : Program) (hR : NoQueries R) (hD : NoQueries D) (fR fD : Bits → ℕ) :
    ∃ c : ℕ, ∀ (A : Oracle) (S F e : ℕ) (input : Bits),
      ElOK ctrl R D fR fD A S F e (false :: input) →
      ∀ B : ℕ, 1 + e * (c * (tm.eval S + S + F + 1) * (S + 1)) ≤ B →
        (∀ {α : Type} (dec : Bits → Option α),
          decodedRun dec (elProg M R D) A B input =
            (absRun ctrl R D fR fD A e (false :: input) [] 0).map
              (fun o => o.bind fun t => dec t.1)) ∧
        ∀ cfg, execute (elProg M R D) A B input cfg ≠ 0 →
          ∃ qc, some (cfg.output, cfg.requests, qc) ∈
              (absRun ctrl R D fR fD A e (false :: input) [] 0).support ∧
            (3 * ((elProg M R D).length + 1) * (1 + e * (c * (tm.eval S + S + F + 1) * (S + 1)))
              + 3 * qc + input.length ≤ B → TraceBound B cfg) := by
  obtain ⟨c, hc⟩ := el_run ctrl M hfin tm hM R D hR hD fR fD
  refine ⟨c, fun A S F e input hEL B hB => ?_⟩
  obtain ⟨μ, hrun, hlaw, hhalt⟩ := hc A S F e (false :: input) [] 0 hEL
  set P := elProg M R D with hPdef
  set T0 := e * (c * (tm.eval S + S + F + 1) * (S + 1)) with hT0
  have hStop : StopOf P (∅ : Set LV) = ∅ := Set.preimage_empty
  have key : ∀ B', 1 + T0 ≤ B' → (execute P A B' input).map (lv P) = μ := by
    intro B' hB'
    obtain ⟨B'', rfl⟩ : ∃ B'', B' = B'' + 1 := ⟨B' - 1, by omega⟩
    have h1 := execS_map_lv (P := P) (A := A) ∅ (B'' + 1) (initial input) (statInv_initial P input)
    rw [hStop] at h1
    show (executeFrom P A (B'' + 1) (initial input)).map (lv P) = μ
    rw [executeFrom_eq_execS, h1, lexecS, kexec_succ, kstep_of_not_mem (Set.notMem_empty _),
      lstep_init, PMF.pure_bind]
    exact hrun.1 B'' (by omega)
  have hsupp : ∀ B', 1 + T0 ≤ B' → ∀ cfg ∈ (execute P A B' input).support,
      lv P cfg ∈ μ.support := by
    intro B' hB' cfg hcfg
    rw [← key B' hB', PMF.mem_support_map_iff]
    exact ⟨cfg, hcfg, rfl⟩
  refine ⟨fun dec => ?_, fun cfg hcfg => ?_⟩
  · unfold decodedRun
    have e1 : (fun c : Configuration => if c.running then none else dec c.output) =
        (fun v : LV => if v.running then none else dec v.output) ∘ lv P := rfl
    rw [e1, ← PMF.map_comp, key B hB]
    have e2 : μ.map (fun v : LV => if v.running then none else dec v.output) =
        μ.map ((fun v : LV => if v.running then none else dec v.output) ∘ nrm) := rfl
    rw [e2, ← PMF.map_comp, hlaw, PMF.map_comp]
    congr 1
    funext o
    rcases o with _ | ⟨out, req, qc⟩ <;> simp [toNrm]
  · have hc' : cfg ∈ (execute P A B input).support := (PMF.mem_support_iff _ _).2 hcfg
    have hlv := hsupp B hB cfg hc'
    have hrun' : cfg.running = false := hhalt _ hlv
    have hn : nrm (lv P cfg) ∈ (μ.map nrm).support := by
      rw [PMF.mem_support_map_iff]; exact ⟨_, hlv, rfl⟩
    rw [hlaw, PMF.mem_support_map_iff] at hn
    obtain ⟨o, ho, hoe⟩ := hn
    rcases o with _ | ⟨out, req, qc⟩
    · have := congrArg LV.running hoe
      simp [toNrm, nrm, lv, hrun'] at this
    · simp only [toNrm, nrm, lv, LV.mk.injEq] at hoe
      obtain ⟨-, -, -, rfl, rfl, rfl⟩ := hoe
      refine ⟨_, ho, fun hBB => ?_⟩
      have hstab : execute P A B input = execute P A (1 + T0) input := by
        show executeFrom P A B (initial input) = executeFrom P A (1 + T0) (initial input)
        rw [executeFrom_eq_execS, executeFrom_eq_execS]
        apply kexec_stable _ hB
        intro a' ha'
        right
        have := hsupp (1 + T0) le_rfl a' (by
          show a' ∈ (executeFrom P A (1 + T0) (initial input)).support
          rw [executeFrom_eq_execS]; exact ha')
        exact step_of_not_running (hhalt _ this)
      rw [hstab] at hc'
      have htk : cfg.ticks ≤ 1 + T0 := by
        have := executeFrom_ticks (P := P) (A := A) (1 + T0) (initial input) cfg hc'
        simpa [initial] using this
      have hinv := statInv_executeFrom (P := P) (A := A) (c0 := input.length) B (initial input)
        (statInv_initial P input) cfg (by
          show cfg ∈ (execute P A B input).support
          rw [hstab]; exact hc')
      apply traceBound_of_statInv hinv hrun'
      have h1 := hinv.tk
      have h2 : (P.length + 1) * cfg.ticks ≤ (P.length + 1) * (1 + T0) :=
        Nat.mul_le_mul_left _ htk
      have h3 : 3 * (P.length + 1) * (1 + T0) = 3 * ((P.length + 1) * (1 + T0)) := by ring
      omega
end
end ZLIPPadding.Padding.ZL
end


