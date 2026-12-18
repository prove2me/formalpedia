-- Prove2me | solution 1 for IdentifyControl.cor42_phaseB
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:46:19.123316+00:00
-- url     : https://prove2.me/submissions/593f5342-6e64-4800-ba86-5022cc7d40b8

import Definitions.hex_8e.hex_d5.Def_IdentifyControl_RealRAM
import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Theorems.hex_24.hex_e0.Thm_CombOpt_MatroidPolytope_greedy_maxWeight
import Definitions.hex_d1.hex_7e.Def_IdentifyControl_AffineMatroid
import Definitions.hex_03.hex_f8.Def_IdentifyControl_RAMInputs
import Definitions.hex_b0.hex_a1.Def_IdentifyControl_Cor42Program

set_option autoImplicit false

-- ===== Solutions/ICRAM0.lean =====
section

set_option autoImplicit false

/-! # Structured programs for the real RAM, with a verified compiler -/

namespace ICRAM
open IdentifyControl

/-- straight-line instructions (no jump, no halt) -/
def Plain : Instr → Prop
  | .rblt .. => False
  | .nblt .. => False
  | .halt => False
  | _ => True

/-- effect of a straight-line instruction on the data -/
noncomputable def eff (O : Oracle) : Instr → Mem → Mem
  | .rconst i c, s => ⟨Function.update s.R i (c : ℝ), s.N⟩
  | .radd i j k, s => ⟨Function.update s.R i (s.R j + s.R k), s.N⟩
  | .rsub i j k, s => ⟨Function.update s.R i (s.R j - s.R k), s.N⟩
  | .rmul i j k, s => ⟨Function.update s.R i (s.R j * s.R k), s.N⟩
  | .rdiv i j k, s => ⟨Function.update s.R i (s.R j / s.R k), s.N⟩
  | .rload i j, s => ⟨Function.update s.R i (s.R (s.N j)), s.N⟩
  | .rstore i j, s => ⟨Function.update s.R (s.N i) (s.R j), s.N⟩
  | .nconst i m, s => ⟨s.R, Function.update s.N i m⟩
  | .nadd i j k, s => ⟨s.R, Function.update s.N i (s.N j + s.N k)⟩
  | .nsub i j k, s => ⟨s.R, Function.update s.N i (s.N j - s.N k)⟩
  | .nload i j, s => ⟨s.R, Function.update s.N i (s.N (s.N j))⟩
  | .nstore i j, s => ⟨s.R, Function.update s.N (s.N i) (s.N j)⟩
  | .oracle i j k, s =>
      ⟨Function.update s.R i (O (List.ofFn fun t : Fin (s.N k) => s.N (s.N j + t))), s.N⟩
  | _, s => s

lemma step_plain (P : Program) (O : Oracle) (pc : ℕ) (s : Mem) (x : Instr) (hx : P[pc]? = some x)
    (hp : Plain x) : step P O ⟨pc, s.R, s.N⟩ = ⟨pc + 1, (eff O x s).R, (eff O x s).N⟩ := by
  cases x <;> simp_all [step, eff, Plain]

lemma step_nblt (P : Program) (O : Oracle) (pc : ℕ) (s : Mem) (i j l : ℕ)
    (hx : P[pc]? = some (Instr.nblt i j l)) :
    step P O ⟨pc, s.R, s.N⟩ = if s.N i < s.N j then ⟨l, s.R, s.N⟩ else ⟨pc + 1, s.R, s.N⟩ := by
  simp [step, hx]

lemma step_rblt (P : Program) (O : Oracle) (pc : ℕ) (s : Mem) (i j l : ℕ)
    (hx : P[pc]? = some (Instr.rblt i j l)) :
    step P O ⟨pc, s.R, s.N⟩ = if s.R i < s.R j then ⟨l, s.R, s.N⟩ else ⟨pc + 1, s.R, s.N⟩ := by
  simp [step, hx]

namespace Code

lemma length_compile (a b : ℕ) : ∀ (c : Code) (p : ℕ), (compile a b p c).length = c.size
  | skip, _ => rfl
  | ins _, _ => rfl
  | seq c d, p => by simp [compile, size, length_compile a b c, length_compile a b d]
  | iteN _ _ c d, p => by simp [compile, size, length_compile a b c, length_compile a b d]; try omega
  | iteR _ _ c d, p => by simp [compile, size, length_compile a b c, length_compile a b d]; try omega
  | whileN _ _ c, p => by simp [compile, size, length_compile a b c]; try omega

end Code

open Code

/-- big-step semantics with exact step count -/
inductive Exec (O : Oracle) (a b : ℕ) : Code → Mem → Mem → ℕ → Prop
  | skip (s : Mem) : Exec O a b skip s s 0
  | ins (x : Instr) (s : Mem) : Plain x → Exec O a b (ins x) s (eff O x s) 1
  | seq (c d : Code) (s s1 s2 : Mem) (t1 t2 : ℕ) :
      Exec O a b c s s1 t1 → Exec O a b d s1 s2 t2 → Exec O a b (seq c d) s s2 (t1 + t2)
  | iteN_t (i j : ℕ) (c d : Code) (s s' : Mem) (t : ℕ) :
      s.N i < s.N j → Exec O a b c s s' t → Exec O a b (iteN i j c d) s s' (t + 1)
  | iteN_f (i j : ℕ) (c d : Code) (s s' : Mem) (t : ℕ) :
      ¬ s.N i < s.N j → Exec O a b d s s' t → s'.N a < s'.N b →
        Exec O a b (iteN i j c d) s s' (t + 2)
  | iteR_t (i j : ℕ) (c d : Code) (s s' : Mem) (t : ℕ) :
      s.R i < s.R j → Exec O a b c s s' t → Exec O a b (iteR i j c d) s s' (t + 1)
  | iteR_f (i j : ℕ) (c d : Code) (s s' : Mem) (t : ℕ) :
      ¬ s.R i < s.R j → Exec O a b d s s' t → s'.N a < s'.N b →
        Exec O a b (iteR i j c d) s s' (t + 2)
  | wh_x (i j : ℕ) (c : Code) (s : Mem) :
      ¬ s.N i < s.N j → s.N a < s.N b → Exec O a b (whileN i j c) s s 2
  | wh_s (i j : ℕ) (c : Code) (s s1 s2 : Mem) (t1 t2 : ℕ) :
      s.N i < s.N j → Exec O a b c s s1 t1 → s1.N a < s1.N b →
        Exec O a b (whileN i j c) s1 s2 t2 → Exec O a b (whileN i j c) s s2 (t1 + 2 + t2)

/-- the code `l` sits at address `p` of `P` -/
def CodeAt (P : Program) (p : ℕ) (l : List Instr) : Prop := ∀ k < l.length, P[p + k]? = l[k]?

lemma CodeAt.left {P : Program} {p : ℕ} {l l' : List Instr} (h : CodeAt P p (l ++ l')) :
    CodeAt P p l := by
  intro k hk
  have := h k (by simp; omega)
  rw [this, List.getElem?_append_left hk]

lemma CodeAt.right {P : Program} {p : ℕ} {l l' : List Instr} (h : CodeAt P p (l ++ l')) :
    CodeAt P (p + l.length) l' := by
  intro k hk
  have := h (l.length + k) (by simp; omega)
  rw [show p + l.length + k = p + (l.length + k) by omega, this,
    List.getElem?_append_right (by omega)]
  simp

lemma CodeAt.get {P : Program} {p : ℕ} {l : List Instr} (h : CodeAt P p l) (k : ℕ) (x : Instr)
    (hk : l[k]? = some x) : P[p + k]? = some x := by
  have hlt : k < l.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hk; simp at hk
  rw [h k hlt, hk]

/-- **compiler correctness** -/
theorem exec_compile (O : Oracle) (a b : ℕ) (c : Code) (s s' : Mem) (t : ℕ)
    (h : Exec O a b c s s' t) :
    ∀ (P : Program) (p : ℕ), CodeAt P p (compile a b p c) →
      (step P O)^[t] ⟨p, s.R, s.N⟩ = ⟨p + c.size, s'.R, s'.N⟩ := by
  induction h with
  | skip s => intro P p _; simp [size]
  | ins x s hx =>
    intro P p hP
    have := hP.get 0 x (by simp [compile])
    simp only [add_zero] at this
    simp [step_plain P O p s x this hx, size]
  | seq c d s s1 s2 t1 t2 _ _ ih1 ih2 =>
    intro P p hP
    simp only [compile] at hP
    rw [add_comm, Function.iterate_add_apply, ih1 P p hP.left]
    have := ih2 P (p + c.size) (by have := hP.right; rwa [length_compile] at this)
    rw [this, size]; congr 1; omega
  | iteN_t i j c d s s' t hc _ ih =>
    intro P p hP
    simp only [compile] at hP
    have h0 := hP.left.left.left 0 (by simp)
    simp only [add_zero, List.getElem?_cons_zero] at h0
    rw [Function.iterate_succ_apply, step_nblt P O p s i j _ h0, if_pos hc]
    have hc' := hP.right
    simp only [List.length_append, List.length_cons, List.length_nil, length_compile] at hc'
    rw [show p + (0 + 1 + d.size + 1) = p + 2 + d.size by omega] at hc'
    rw [ih P _ hc', size]; congr 1; omega
  | iteN_f i j c d s s' t hc _ ha ih =>
    intro P p hP
    simp only [compile] at hP
    have h0 := hP.left.left.left 0 (by simp)
    simp only [add_zero, List.getElem?_cons_zero] at h0
    have hd := hP.left.left.right
    simp only [List.length_cons, List.length_nil, zero_add] at hd
    have hj := hP.left.right 0 (by simp)
    simp only [List.length_append, List.length_cons, List.length_nil, length_compile,
      add_zero, List.getElem?_cons_zero] at hj
    rw [show t + 2 = (t + 1) + 1 by rfl, Function.iterate_succ_apply', Function.iterate_succ_apply,
      step_nblt P O p s i j _ h0, if_neg hc, ih P (p + 1) hd]
    rw [show p + 1 + d.size = p + (0 + 1 + d.size) by omega]
    rw [step_nblt P O _ s' a b _ hj, if_pos ha, size]; congr 1; omega
  | iteR_t i j c d s s' t hc _ ih =>
    intro P p hP
    simp only [compile] at hP
    have h0 := hP.left.left.left 0 (by simp)
    simp only [add_zero, List.getElem?_cons_zero] at h0
    rw [Function.iterate_succ_apply, step_rblt P O p s i j _ h0, if_pos hc]
    have hc' := hP.right
    simp only [List.length_append, List.length_cons, List.length_nil, length_compile] at hc'
    rw [show p + (0 + 1 + d.size + 1) = p + 2 + d.size by omega] at hc'
    rw [ih P _ hc', size]; congr 1; omega
  | iteR_f i j c d s s' t hc _ ha ih =>
    intro P p hP
    simp only [compile] at hP
    have h0 := hP.left.left.left 0 (by simp)
    simp only [add_zero, List.getElem?_cons_zero] at h0
    have hd := hP.left.left.right
    simp only [List.length_cons, List.length_nil, zero_add] at hd
    have hj := hP.left.right 0 (by simp)
    simp only [List.length_append, List.length_cons, List.length_nil, length_compile,
      add_zero, List.getElem?_cons_zero] at hj
    rw [show t + 2 = (t + 1) + 1 by rfl, Function.iterate_succ_apply', Function.iterate_succ_apply,
      step_rblt P O p s i j _ h0, if_neg hc, ih P (p + 1) hd]
    rw [show p + 1 + d.size = p + (0 + 1 + d.size) by omega]
    rw [step_nblt P O _ s' a b _ hj, if_pos ha, size]; congr 1; omega
  | wh_x i j c s hc ha =>
    intro P p hP
    simp only [compile] at hP
    have h0 := hP.left.left 0 (by simp)
    have h1 := hP.left.left 1 (by simp)
    simp only [add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1
    rw [show (2 : ℕ) = 1 + 1 by rfl, Function.iterate_succ_apply', Function.iterate_succ_apply,
      Function.iterate_zero_apply, step_nblt P O p s i j _ h0, if_neg hc,
      step_nblt P O _ s a b _ h1, if_pos ha, size]
    congr 1; omega
  | wh_s i j c s s1 s2 t1 t2 hc _ ha _ ih1 ih2 =>
    intro P p hP
    have hP' := hP
    simp only [compile] at hP
    have h0 := hP.left.left 0 (by simp)
    simp only [add_zero, List.getElem?_cons_zero] at h0
    have hb := hP.left.right
    simp only [List.length_cons, List.length_nil] at hb
    have hj := hP.right 0 (by simp)
    simp only [List.length_append, List.length_cons, List.length_nil, length_compile,
      add_zero, List.getElem?_cons_zero] at hj
    rw [show t1 + 2 + t2 = t2 + ((t1 + 1) + 1) by omega, Function.iterate_add_apply,
      Function.iterate_succ_apply', Function.iterate_succ_apply, step_nblt P O p s i j _ h0,
      if_pos hc, ih1 P (p + (0 + 1 + 1)) hb]
    rw [show p + (0 + 1 + 1) + c.size = p + (0 + 1 + 1 + c.size) by omega,
      step_nblt P O _ s1 a b _ hj, if_pos ha]
    exact ih2 P p hP'

end ICRAM

end

-- ===== Solutions/ICRAM1.lean =====
section

set_option autoImplicit false

namespace ICRAM
open IdentifyControl Code

/-- effect of a straight-line block -/
noncomputable def runB (O : Oracle) : List Instr → Mem → Mem
  | [], s => s
  | x :: l, s => runB O l (eff O x s)

lemma exec_block (O : Oracle) (a b : ℕ) : ∀ (l : List Instr), (∀ x ∈ l, Plain x) → ∀ s : Mem,
    Exec O a b (block l) s (runB O l s) l.length
  | [], _, s => Exec.skip s
  | x :: l, h, s => by
    have := Exec.seq (ins x) (block l) s (eff O x s) (runB O l (eff O x s)) 1 l.length
      (Exec.ins x s (h x (List.mem_cons_self ..)))
      (exec_block O a b l (fun y hy => h y (List.mem_cons_of_mem _ hy)) (eff O x s))
    simpa [block, runB, add_comm] using this

lemma exec_seq' {O : Oracle} {a b : ℕ} {c d : Code} {s s1 s2 : Mem} {t1 t2 : ℕ}
    (h1 : Exec O a b c s s1 t1) (h2 : Exec O a b d s1 s2 t2) : Exec O a b (seq c d) s s2 (t1 + t2) :=
  Exec.seq c d s s1 s2 t1 t2 h1 h2

/-- **counting loop rule**: the loop counter `N i` runs from `o + k` up to `o + n` -/
theorem for_rule (O : Oracle) (a b i j : ℕ) (c : Code) (o n B : ℕ) (Inv : ℕ → Mem → Prop)
    (hab : ∀ k s, Inv k s → s.N a < s.N b)
    (hi : ∀ k s, Inv k s → s.N i = o + k) (hj : ∀ k s, Inv k s → s.N j = o + n)
    (hbody : ∀ k s, k < n → Inv k s → ∃ s1 t1, Exec O a b c s s1 t1 ∧ Inv (k + 1) s1 ∧ t1 ≤ B) :
    ∀ k s, k ≤ n → Inv k s → ∃ s' t, Exec O a b (whileN i j c) s s' t ∧ Inv n s' ∧
      t ≤ (n - k) * (B + 2) + 2 := by
  intro k
  induction h : n - k generalizing k with
  | zero =>
    intro s hk hI
    have hkn : k = n := by omega
    subst hkn
    refine ⟨s, 2, Exec.wh_x i j c s ?_ (hab k s hI), hI, by omega⟩
    rw [hi k s hI, hj k s hI]; omega
  | succ d ih =>
    intro s hk hI
    have hkn : k < n := by omega
    obtain ⟨s1, t1, he1, hI1, ht1⟩ := hbody k s hkn hI
    obtain ⟨s', t', he', hI', ht'⟩ := ih (k + 1) (by omega) s1 (by omega) hI1
    refine ⟨s', t1 + 2 + t', Exec.wh_s i j c s s1 s' t1 t' ?_ he1 (hab _ s1 hI1) he', hI', ?_⟩
    · rw [hi k s hI, hj k s hI]; omega
    · have : (d + 1) * (B + 2) = d * (B + 2) + (B + 2) := by ring
      rw [this]; omega

end ICRAM

end

-- ===== Solutions/ICBlk.lean =====
section

set_option autoImplicit false

/-! Cheap reasoning about straight-line blocks: frame lemmas by induction on the instruction list. -/

namespace ICRAM
open IdentifyControl

/-- the instruction does not write index cell `x` -/
def NKeep (x : ℕ) : Instr → Prop
  | .nconst i _ => i ≠ x
  | .nadd i _ _ => i ≠ x
  | .nsub i _ _ => i ≠ x
  | .nload i _ => i ≠ x
  | .nstore _ _ => False
  | _ => True

/-- the instruction does not write real cells -/
def RKeep : Instr → Prop
  | .nconst .. => True
  | .nadd .. => True
  | .nsub .. => True
  | .nload .. => True
  | .nstore .. => True
  | _ => False

end ICRAM

namespace ICRAM
open IdentifyControl

end ICRAM

end

-- ===== Solutions/IC33E.lean =====
section

set_option autoImplicit false

/-! # Sequencing helpers and the output epilogue (copied from the Corollary 5.4 development) -/

namespace IC33P
open IdentifyControl ICRAM Code IC61P

lemma runB_append (O : Oracle) (l l' : List Instr) (s : Mem) :
    runB O (l ++ l') s = runB O l' (runB O l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => simp [runB, ih]

lemma exec_seqs2 {O : Oracle} {a b : ℕ} {c1 c2 : Code} {s s1 s2 : Mem} {t1 t2 : ℕ}
    (h1 : Exec O a b c1 s s1 t1) (h2 : Exec O a b c2 s1 s2 t2) :
    Exec O a b (seqs [c1, c2]) s s2 (t1 + (t2 + 0)) :=
  exec_seq' h1 (exec_seq' h2 (Exec.skip _))

lemma exec_seqs3 {O : Oracle} {a b : ℕ} {c1 c2 c3 : Code} {s s1 s2 s3 : Mem} {t1 t2 t3 : ℕ}
    (h1 : Exec O a b c1 s s1 t1) (h2 : Exec O a b c2 s1 s2 t2) (h3 : Exec O a b c3 s2 s3 t3) :
    Exec O a b (seqs [c1, c2, c3]) s s3 (t1 + (t2 + (t3 + 0))) :=
  exec_seq' h1 (exec_seq' h2 (exec_seq' h3 (Exec.skip _)))

lemma exec_seqs5 {O : Oracle} {a b : ℕ} {c1 c2 c3 c4 c5 : Code} {s s1 s2 s3 s4 s5 : Mem}
    {t1 t2 t3 t4 t5 : ℕ} (h1 : Exec O a b c1 s s1 t1) (h2 : Exec O a b c2 s1 s2 t2)
    (h3 : Exec O a b c3 s2 s3 t3) (h4 : Exec O a b c4 s3 s4 t4) (h5 : Exec O a b c5 s4 s5 t5) :
    Exec O a b (seqs [c1, c2, c3, c4, c5]) s s5 (t1 + (t2 + (t3 + (t4 + (t5 + 0))))) :=
  exec_seq' h1 (exec_seq' h2 (exec_seq' h3 (exec_seq' h4 (exec_seq' h5 (Exec.skip _)))))

lemma rev1 (O : Oracle) (B c : ℕ) (hc : 2 ≤ c) (hB : c < B) (s : Mem) (h1 : s.N 1 = B + 1) :
    (runB O [.nconst c (c - 1), .nadd c c 1, .nload c c] s).N c = s.N (B + c) ∧
    ∀ x, x ≠ c → (runB O [.nconst c (c - 1), .nadd c c 1, .nload c c] s).N x = s.N x := by
  have c1 : (1 : ℕ) ≠ c := by omega
  have e1 : c - 1 + (B + 1) = B + c := by omega
  have e2 : B + c ≠ c := by omega
  constructor
  have e3 : B ≠ 0 := by omega
  · simp [runB, eff, Function.update_apply, c1, h1, e1, e3]
  · intro x hx; simp [runB, eff, Function.update_apply, hx]

lemma rev_spec (O : Oracle) (B : ℕ) (hB : 29 ≤ B) : ∀ n ≤ 27, ∀ s : Mem, s.N 1 = B + 1 →
    (∀ c, 2 ≤ c → c < 2 + n → (runB O ((List.range' 2 n).reverse.flatMap
      (fun c => [.nconst c (c - 1), .nadd c c 1, .nload c c])) s).N c = s.N (B + c)) ∧
    (∀ x, (x < 2 ∨ 2 + n ≤ x) → (runB O ((List.range' 2 n).reverse.flatMap
      (fun c => [.nconst c (c - 1), .nadd c c 1, .nload c c])) s).N x = s.N x) := by
  intro n
  induction n with
  | zero => intro _ s _; exact ⟨fun c a b => by omega, fun x _ => by simp [runB]⟩
  | succ n ih =>
    intro hn s h1
    rw [List.range'_concat, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons, runB_append]
    obtain ⟨a1, a2⟩ := rev1 O B (2 + 1 * n) (by omega) (by omega) s h1
    set s1 := runB O [.nconst (2 + 1 * n) (2 + 1 * n - 1), .nadd (2 + 1 * n) (2 + 1 * n) 1,
      .nload (2 + 1 * n) (2 + 1 * n)] s with hs1
    obtain ⟨b1, b2⟩ := ih (by omega) s1 (by rw [a2 1 (by omega), h1])
    refine ⟨fun c hc hc' => ?_, fun x hx => ?_⟩
    · rcases Nat.lt_or_ge c (2 + n) with h | h
      · rw [b1 c hc h, a2 _ (by omega)]
      · have : c = 2 + 1 * n := by omega
        rw [b2 c (Or.inr (by omega)), this, a1]
    · rw [b2 x (by omega), a2 x (by omega)]

lemma epiLoop_g (O : Oracle) (m C : ℕ) (s : Mem) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1) (h4 : s.N 4 = m)
    (h8 : s.N 8 = C) (hCB : C ≥ 29 + m) (h13 : s.N 13 = 29) :
    ∃ s' t, Exec O 2 3 (whileN 13 4 (block [.nadd 17 8 13, .nload 20 17, .nstore 13 20, .nadd 13 13 3]))
      s s' t ∧ (∀ e, 29 ≤ e → e < m → s'.N e = s.N (C + e)) ∧
      (∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → (x < 29 ∨ m ≤ x) → s'.N x = s.N x) ∧ t ≤ m * 6 + 2 := by
  have hz : s.N 2 < s.N 3 := by rw [h2, h3]; omega
  by_cases hm : m ≤ 29
  · exact ⟨s, 2, Exec.wh_x _ _ _ _ (by rw [h13, h4]; omega) hz, fun e a b => by omega,
      fun _ _ _ _ _ => rfl, by omega⟩
  let Inv : ℕ → Mem → Prop := fun k s' => s'.N 13 = 29 + k ∧
    (∀ e, 29 ≤ e → e < 29 + k → s'.N e = s.N (C + e)) ∧
    (∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → (x < 29 ∨ 29 + k ≤ x) → s'.N x = s.N x)
  have hI0 : Inv 0 s := ⟨h13, fun e a b => by omega, fun _ _ _ _ _ => rfl⟩
  obtain ⟨s', t, ex, ⟨_, hv, hfr⟩, ht⟩ := for_rule O 2 3 13 4 _ 29 (m - 29) 4 Inv
    (fun k s' h => by
      rw [h.2.2 2 (by omega) (by omega) (by omega) (Or.inl (by omega)),
        h.2.2 3 (by omega) (by omega) (by omega) (Or.inl (by omega))]; exact hz)
    (fun k s' h => h.1)
    (fun k s' h => by rw [h.2.2 4 (by omega) (by omega) (by omega) (Or.inl (by omega)), h4]; omega)
    (fun k s' hk ⟨a, b, c⟩ => by
      have ex := exec_block O 2 3 [.nadd 17 8 13, .nload 20 17, .nstore 13 20, .nadd 13 13 3]
        (by simp [Plain]) s'
      have g8 : s'.N 8 = C := by rw [c 8 (by omega) (by omega) (by omega) (Or.inl (by omega)), h8]
      have g3 : s'.N 3 = 1 := by rw [c 3 (by omega) (by omega) (by omega) (Or.inl (by omega)), h3]
      have gv : s'.N (C + (29 + k)) = s.N (C + (29 + k)) :=
        c _ (by omega) (by omega) (by omega) (Or.inr (by omega))
      have q1 : 29 + k ≠ 13 := by omega
      have q2 : 29 + k ≠ 17 := by omega
      have q3 : 29 + k ≠ 20 := by omega
      have q4 : (3 : ℕ) ≠ 29 + k := by omega
      have q5 : C + (29 + k) ≠ 17 := by omega
      have q6 : (13 : ℕ) ≠ 29 + k := by omega
      have hN : ∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → x ≠ 29 + k →
          (runB O [.nadd 17 8 13, .nload 20 17, .nstore 13 20, .nadd 13 13 3] s').N x = s'.N x := by
        intro x d1 d2 d3 d4; simp [runB, eff, Function.update_apply, d1, d2, d3, a, d4]
      refine ⟨_, _, ex, ⟨?_, fun e d1 d2 => ?_, fun x d1 d2 d3 d4 => ?_⟩, by simp⟩
      · simp [runB, eff, Function.update_apply, a, q4, q6, g3]; omega
      · rcases Nat.lt_or_ge e (29 + k) with h | h
        · rw [hN e (by omega) (by omega) (by omega) (by omega), b e d1 h]
        · have : e = 29 + k := by omega
          subst this
          simp [runB, eff, Function.update_apply, a, q1, q2, q3, q5, g8]
          rw [← gv]
      · rw [hN x d1 d2 d3 (by omega), c x d1 d2 d3 (by omega)]) 0 s (by omega) hI0
  refine ⟨s', t, ex, fun e d1 d2 => hv e d1 (by omega), fun x d1 d2 d3 d4 => hfr x d1 d2 d3 (by omega), ?_⟩
  have : (m - 29 - 0) * (4 + 2) + 2 ≤ m * 6 + 2 := by omega
  omega


theorem epi_g (O : Oracle) (m C : ℕ) (s : Mem) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1) (h4 : s.N 4 = m)
    (h8 : s.N 8 = C) (hCB : C ≥ 29 + m) :
    ∃ s' t, Exec O 2 3 epi s s' t ∧ (∀ e < m, s'.N e = s.N (C + e)) ∧ t ≤ m * 6 + 92 := by
  have e0 := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 13 29) s trivial
  set s0 := eff O (.nconst 13 29) s with hs0
  have hN0 : ∀ x, x ≠ 13 → s0.N x = s.N x := fun x hx => by simp [hs0, eff, Function.update_apply, hx]
  obtain ⟨s1, t1, e1, hv1, hfr1, ht1⟩ := epiLoop_g O m C s0 (by rw [hN0 2 (by omega), h2])
    (by rw [hN0 3 (by omega), h3]) (by rw [hN0 4 (by omega), h4]) (by rw [hN0 8 (by omega), h8]) hCB
    (by simp [hs0, eff])
  have g : ∀ x, x ≠ 13 → x ≠ 17 → x ≠ 20 → (x < 29 ∨ m ≤ x) → s1.N x = s.N x := fun x a b c d => by
    rw [hfr1 x a b c d, hN0 x a]
  have g8 : s1.N 8 = C := by rw [g 8 (by omega) (by omega) (by omega) (Or.inl (by omega)), h8]
  have g3 : s1.N 3 = 1 := by rw [g 3 (by omega) (by omega) (by omega) (Or.inl (by omega)), h3]
  have e2 := exec_block O 2 3 [.nadd 17 8 3, .nadd 18 17 17, .nload 20 8, .nstore 18 20, .nadd 1 8 3]
    (by simp [Plain]) s1
  set s2 := runB O [.nadd 17 8 3, .nadd 18 17 17, .nload 20 8, .nstore 18 20, .nadd 1 8 3] s1 with hs2
  have q1 : C + 1 + (C + 1) ≠ 1 := by omega
  have q2 : C + 1 + (C + 1) ≠ 17 := by omega
  have q3 : C + 1 + (C + 1) ≠ 18 := by omega
  have q4 : C + 1 + (C + 1) ≠ 20 := by omega
  have q5 : C ≠ 17 := by omega
  have q6 : (8 : ℕ) ≠ C + 1 + (C + 1) := by omega
  have q7 : (3 : ℕ) ≠ C + 1 + (C + 1) := by omega
  have a1 : s2.N 1 = C + 1 := by simp [hs2, runB, eff, Function.update_apply, q1.symm, q6, q7, g8, g3]
  have q8 : C ≠ 18 := by omega
  have a2 : s2.N (C + 1 + (C + 1)) = s1.N C := by
    simp [hs2, runB, eff, Function.update_apply, q1, q2, q3, q4, q5, q8, g8, g3]
  have a3 : ∀ x, x ≠ 1 → x ≠ 17 → x ≠ 18 → x ≠ 20 → x ≠ C + 1 + (C + 1) → s2.N x = s1.N x := by
    intro x d1 d2 d3 d4 d5
    simp [hs2, runB, eff, Function.update_apply, d1, d2, d3, d4, g8, g3]; intro h; exact absurd h d5
  have e3 := exec_block O 2 3 ((List.range' 2 27).reverse.flatMap
    (fun c => [.nconst c (c - 1), .nadd c c 1, .nload c c]))
    (by simp [Plain]; intro x c _ _ h; rcases h with rfl | rfl | rfl <;> trivial) s2
  obtain ⟨b1, b2⟩ := rev_spec O C (by omega) 27 (le_refl _) s2 a1
  set s3 := runB O ((List.range' 2 27).reverse.flatMap
    (fun c => [.nconst c (c - 1), .nadd c c 1, .nload c c])) s2 with hs3
  have e4 := exec_block O 2 3 [.nadd 0 1 1, .nload 0 0, .nload 1 1] (by simp [Plain]) s3
  set s4 := runB O [.nadd 0 1 1, .nload 0 0, .nload 1 1] s3 with hs4
  have c1 : s3.N 1 = C + 1 := by rw [b2 1 (Or.inl (by omega)), a1]
  have r1 : C + 1 ≠ 0 := by omega
  have r2 : C + 1 + (C + 1) ≠ 0 := by omega
  have f0 : s4.N 0 = s3.N (C + 1 + (C + 1)) := by simp [hs4, runB, eff, Function.update_apply, c1]
  have f1 : s4.N 1 = s3.N (C + 1) := by simp [hs4, runB, eff, Function.update_apply, c1, r1]
  have f2 : ∀ x, 2 ≤ x → s4.N x = s3.N x := by
    intro x hx; simp [hs4, runB, eff, Function.update_apply, show x ≠ 0 by omega, show x ≠ 1 by omega]
  have hlen : ((List.range' 2 27).reverse.flatMap
      (fun c => [Instr.nconst c (c - 1), .nadd c c 1, .nload c c])).length = 81 := by rfl
  refine ⟨s4, _, exec_seqs5 e0 e1 e2 e3 e4, fun e he => ?_, ?_⟩
  · rcases Nat.lt_or_ge e 2 with h | h
    · rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
      · rw [f0, b2 _ (Or.inr (by omega)), a2, g C (by omega) (by omega) (by omega) (Or.inr (by omega))]
        simp
      · rw [f1, b2 _ (Or.inr (by omega)), a3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          g _ (by omega) (by omega) (by omega) (Or.inr (by omega))]
    · rcases Nat.lt_or_ge e 29 with h' | h'
      · rw [f2 e h, b1 e h (by omega), a3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          g _ (by omega) (by omega) (by omega) (Or.inr (by omega))]
      · rw [f2 e h, b2 e (Or.inr (by omega)), a3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hv1 e h' he, hN0 _ (by omega)]
  · rw [hlen]; simp; omega

end IC33P

end

-- ===== Solutions/IC42V1.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2, prologue part 1: spilling the cells `0, 2, …, 46` -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P

def spillF : ℕ → List Instr := fun c => [.nadd 1 1 0, .nstore 1 c]

end IC42P

end

-- ===== Solutions/IC42V2.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2, prologue part 2: recount, bases, copy of the arcs -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P

end IC42P

end

-- ===== Solutions/IC42V3.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2, prologue part 3: weights, bases, the layout after the prologue -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P

def LayN (x : ℕ) : Prop :=
  (2 ≤ x ∧ x ≤ 9) ∨ x = 13 ∨ x = 15 ∨ x = 24 ∨ x = 25 ∨ (32 ≤ x ∧ x ≤ 36)

lemma lay_keep {n m A sv tv : ℕ} {tl hd : ℕ → ℕ} {w : ℕ → ℝ} {s s' : Mem}
    (h : Lay n m A sv tv tl hd w s) (hN : ∀ x, LayN x → s'.N x = s.N x)
    (hR : ∀ y, (y ≤ 1 ∨ (m + 16 ≤ y ∧ y < m + 16 + m)) → s'.R y = s.R y)
    (hA : ∀ y, A + 50 ≤ y → y < A + 50 + m + m → s'.N y = s.N y) : Lay n m A sv tv tl hd w s' := by
  have n : ∀ x, LayN x → s'.N x = s.N x := hN
  refine ⟨h.ha, h.hn, by rw [n 2 (by simp [LayN]), h.z0], by rw [n 3 (by simp [LayN]), h.z1],
    by rw [n 4 (by simp [LayN]), h.d4], by rw [n 5 (by simp [LayN]), h.n5],
    by rw [n 6 (by simp [LayN]), h.wb], by rw [n 7 (by simp [LayN]), h.ub],
    by rw [n 8 (by simp [LayN]), h.ob], by rw [n 9 (by simp [LayN]), h.rr],
    by rw [n 13 (by simp [LayN]), h.m13], by rw [n 15 (by simp [LayN]), h.s15],
    by rw [n 24 (by simp [LayN]), h.jb], by rw [n 25 (by simp [LayN]), h.pb],
    by rw [n 32 (by simp [LayN]), h.t32], by rw [n 33 (by simp [LayN]), h.tb],
    by rw [n 34 (by simp [LayN]), h.hb], by rw [n 35 (by simp [LayN]), h.rmb],
    by rw [n 36 (by simp [LayN]), h.db], by rw [hR 0 (Or.inl (by omega)), h.r0],
    by rw [hR 1 (Or.inl (by omega)), h.r1], fun e he => ?_, fun e he => ?_, fun e he => ?_⟩
  · rw [hR _ (Or.inr ⟨by omega, by omega⟩), h.wt e he]
  · rw [hA _ (by omega) (by omega), h.tl e he]
  · rw [hA _ (by omega) (by omega), h.hd e he]

end IC42P

end

-- ===== Solutions/IC42V4.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2: initialisation of the reachability matrix -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P

/-- registers changed by the reachability and `D` phases -/
def TmpR (x : ℕ) : Prop :=
  x = 14 ∨ x = 26 ∨ x = 27 ∨ x = 28 ∨ x = 30 ∨ (37 ≤ x ∧ x ≤ 46)

/-- the frame of the reachability phase: only temporaries and the cells in `[lo, hi)` change -/
def FrM (lo hi : ℕ) (u s : Mem) : Prop :=
  (∀ y, ¬ TmpR y → (y < lo ∨ hi ≤ y) → s.N y = u.N y) ∧ s.R = u.R

/-- the matrix value -/
def rmv (n m A : ℕ) (s : Mem) (u v : ℕ) : ℕ := s.N (RMBa m A + u * n + v)

end IC42P

end

-- ===== Solutions/IC46A.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

namespace IC46

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- A walk from `u` to `w` given by its list of arcs. -/
def IsWalk (G : Digraph V E) : V → V → List E → Prop
  | u, w, [] => u = w
  | u, w, a :: l => G.tail a = u ∧ IsWalk G (G.head a) w l

variable (G : Digraph V E)

@[simp] lemma isWalk_nil {u w : V} : IsWalk G u w [] ↔ u = w := Iff.rfl

@[simp] lemma isWalk_cons {u w : V} {a : E} {l : List E} :
    IsWalk G u w (a :: l) ↔ G.tail a = u ∧ IsWalk G (G.head a) w l := Iff.rfl

lemma isWalk_append {u w : V} {l₁ l₂ : List E} :
    IsWalk G u w (l₁ ++ l₂) ↔ ∃ x, IsWalk G u x l₁ ∧ IsWalk G x w l₂ := by
  induction l₁ generalizing u with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, isWalk_cons, ih]
    constructor
    · rintro ⟨h1, x, h2, h3⟩; exact ⟨x, ⟨h1, h2⟩, h3⟩
    · rintro ⟨x, ⟨h1, h2⟩, h3⟩; exact ⟨h1, x, h2, h3⟩

lemma IsWalk.append {u x w : V} {l₁ l₂ : List E} (h₁ : IsWalk G u x l₁) (h₂ : IsWalk G x w l₂) :
    IsWalk G u w (l₁ ++ l₂) := (isWalk_append G).2 ⟨x, h₁, h₂⟩

lemma isWalk_single {a : E} : IsWalk G (G.tail a) (G.head a) [a] := by simp

/-- reachability -/
def Reach (u w : V) : Prop := ∃ l, IsWalk G u w l

lemma Reach.refl (u : V) : Reach G u u := ⟨[], rfl⟩

lemma Reach.trans {u v w : V} (h₁ : Reach G u v) (h₂ : Reach G v w) : Reach G u w := by
  obtain ⟨l₁, h₁⟩ := h₁; obtain ⟨l₂, h₂⟩ := h₂; exact ⟨_, h₁.append G h₂⟩

lemma Reach.arc (a : E) : Reach G (G.tail a) (G.head a) := ⟨[a], isWalk_single G⟩

lemma IsWalk.reach_of_mem {u w : V} {l : List E} (h : IsWalk G u w l) {a : E} (ha : a ∈ l) :
    Reach G u (G.tail a) ∧ Reach G (G.head a) w := by
  induction l generalizing u with
  | nil => simp at ha
  | cons b l ih =>
    rw [isWalk_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨h.1 ▸ Reach.refl G _, ⟨l, h.2⟩⟩
    · obtain ⟨h1, h2⟩ := ih h.2 ha
      exact ⟨(h.1 ▸ Reach.arc G b).trans G h1, h2⟩

lemma IsWalk.chain {u w : V} {l : List E} (h : IsWalk G u w l) (i : ℕ) (hi : i + 1 < l.length) :
    G.head l[i] = G.tail l[i + 1] := by
  induction l generalizing u i with
  | nil => simp at hi
  | cons a l ih =>
    rw [isWalk_cons] at h
    cases i with
    | zero =>
      cases l with
      | nil => simp at hi
      | cons b l' => simp [h.2.1]
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact ih h.2 i (by simpa using hi)

lemma IsWalk.last {u w : V} {l : List E} (h : IsWalk G u w l) (hl : l ≠ []) :
    G.head (l.getLast hl) = w := by
  induction l generalizing u with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    rw [isWalk_cons] at h
    cases l with
    | nil => simpa using h.2
    | cons b l' => rw [List.getLast_cons (by simp)]; exact ih h.2 (by simp)

lemma IsWalk.tail_first {u w : V} {l : List E} (h : IsWalk G u w l) (hl : 0 < l.length) :
    G.tail l[0] = u := by
  cases l with
  | nil => simp at hl
  | cons a l => exact h.1

/-- A closed nonempty walk whose tails are pairwise distinct is a directed cycle. -/
lemma cycle_of_closed_nodup {u : V} {l : List E} (h : IsWalk G u u l) (hl : l ≠ [])
    (hnd : (l.map G.tail).Nodup) : G.IsDirectedCycle l.toFinset := by
  obtain ⟨m, hm⟩ : ∃ m, l.length = m + 1 := by
    cases l with
    | nil => exact absurd rfl hl
    | cons a l => exact ⟨l.length, by simp⟩
  refine ⟨m, fun i => G.tail (l[i.val]'(by omega)), fun i => l[i.val]'(by omega), ?_, ?_, ?_⟩
  · intro i j hij
    simp only at hij
    have := (List.Nodup.getElem_inj_iff hnd (i := i.val) (j := j.val)
      (hi := by simp; omega) (hj := by simp; omega)).1 (by simpa using hij)
    exact Fin.ext this
  · intro i
    refine ⟨rfl, ?_⟩
    by_cases hi : i.val + 1 < m + 1
    · have hv : ((i + 1 : Fin (m+1)) : ℕ) = i.val + 1 := by
        rw [Fin.val_add_one_of_lt']; omega
      simp only [hv]
      exact h.chain G i.val (by omega)
    · have hi' : i.val = m := by omega
      have hv : ((i + 1 : Fin (m+1)) : ℕ) = 0 := by
        rw [Fin.val_add_one]; split_ifs with hh
        · rfl
        · exfalso; apply hh; ext; simp [hi']
      simp only [hv]
      rw [h.tail_first G (by omega)]
      have := h.last G hl
      rw [List.getLast_eq_getElem] at this
      simpa [hm, hi'] using this
  · ext a
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact ⟨⟨i, by omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact List.getElem_mem _

/-- A potential strictly increasing along arcs. -/
noncomputable def psi (v : V) : ℕ := by
  classical exact (Finset.univ.filter (fun u => Reach G u v)).card

/-- vertex list of a walk from `u` -/
def verts (u : V) (l : List E) : List V := u :: l.map G.head

lemma IsWalk.getElem_verts {u w : V} {l : List E} (h : IsWalk G u w l) (i : ℕ) (hi : i < l.length) :
    G.tail l[i] = (verts G u l)[i]'(by simp [verts]; omega) := by
  cases i with
  | zero => simp [verts, h.tail_first G hi]
  | succ i =>
    simp only [verts, List.getElem_cons_succ, List.getElem_map]
    exact (h.chain G i hi).symm

lemma isWalk_ofFn : ∀ (m : ℕ) (v : Fin (m + 1) → V) (a : Fin m → E),
    (∀ i : Fin m, G.tail (a i) = v i.castSucc ∧ G.head (a i) = v i.succ) →
    IsWalk G (v 0) (v (Fin.last m)) (List.ofFn a) := by
  intro m
  induction m with
  | zero => intro v a _; simp
  | succ m ih =>
    intro v a ha
    rw [List.ofFn_succ, isWalk_cons]
    refine ⟨(ha 0).1, ?_⟩
    have := ih (fun i => v i.succ) (fun i => a i.succ) (fun i => by
      refine ⟨?_, (ha i.succ).2⟩
      rw [(ha i.succ).1]; rfl)
    rw [(ha 0).2]
    simpa using this

lemma IsPath.walk {u w : V} {P : Finset E} (h : G.IsPath u w P) :
    ∃ l, IsWalk G u w l ∧ l.toFinset = P := by
  obtain ⟨m, v, a, _, hv0, hvl, ha, rfl⟩ := h
  refine ⟨List.ofFn a, ?_, ?_⟩
  · rw [← hv0, ← hvl]; exact isWalk_ofFn G m v a ha
  · ext e; simp [List.mem_ofFn]

end IC46

end

-- ===== Solutions/IC46B.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

namespace IC46

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Digraph V E)

/-- an arc on some `s`-`t` walk -/
def Good (s t : V) (e : E) : Prop := Reach G s (G.tail e) ∧ Reach G (G.head e) t

lemma path_good {s t : V} {P : Finset E} (h : G.IsPath s t P) {e : E} (he : e ∈ P) :
    Good G s t e := by
  obtain ⟨l, hl, rfl⟩ := IsPath.walk G h
  exact hl.reach_of_mem G (List.mem_toFinset.1 he)

/-- net inflow -/
noncomputable def bal (x : E → ℝ) (v : V) : ℝ :=
  ∑ e, (if G.head e = v then x e else 0) - ∑ e, (if G.tail e = v then x e else 0)

lemma mem_Xflow_iff {s t : V} {x : E → ℝ} :
    x ∈ G.Xflow s t ↔ (∀ e, 0 ≤ x e) ∧
      ∀ v, bal G x v = (if v = t then 1 else 0) - (if v = s then 1 else 0) := by
  classical
  unfold Digraph.Xflow bal
  simp only [Set.mem_setOf_eq, Finset.sum_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun v => ?_⟩
    have := h2 v
    convert this using 3 <;> (try congr 1)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun v => ?_⟩
    have := h2 v
    convert this using 3 <;> (try congr 1)

section flows
variable (hG : G.IsDAG) {s t : V}
include hG

end flows

/-- A set of "parent" arcs: good arcs, at most one into each vertex, covering every head of a
good arc. -/
structure IsParentSet (s t : V) (T : Finset E) : Prop where
  good : ∀ e ∈ T, Good G s t e
  uniq : ∀ e ∈ T, ∀ e' ∈ T, G.head e = G.head e' → e = e'
  cover : ∀ e, Good G s t e → ∃ e' ∈ T, G.head e' = G.head e

/-- good arcs outside `T` -/
noncomputable def Fset (s t : V) (T : Finset E) : Finset E := by
  classical exact Finset.univ.filter (fun e => Good G s t e ∧ e ∉ T)

end IC46

end

-- ===== Solutions/IC41a.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IC46

/-! # Theorem 4.1, part 1: arcs carrying flow lie on an `s`-`t`-path or a directed cycle -/

namespace IC41

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Digraph V E)

/-- incidence coefficient -/
noncomputable def coef (e : E) (v : V) : ℝ :=
  (if G.head e = v then 1 else 0) - (if G.tail e = v then 1 else 0)

lemma bal_eq_sum (x : E → ℝ) (v : V) : bal G x v = ∑ e, x e * coef G e v := by
  unfold bal coef
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro e _
  split_ifs <;> ring

lemma walk_coef_sum {u w : V} {l : List E} (h : IsWalk G u w l) (v : V) :
    (l.map (fun e => coef G e v)).sum = (if v = w then 1 else 0) - (if v = u then 1 else 0) := by
  induction l generalizing u with
  | nil => simp only [isWalk_nil] at h; subst h; simp
  | cons a l ih =>
    rw [isWalk_cons] at h
    rw [List.map_cons, List.sum_cons, ih h.2]
    unfold coef
    rw [← h.1]
    simp only [show (G.head a = v) ↔ (v = G.head a) from eq_comm,
      show (G.tail a = v) ↔ (v = G.tail a) from eq_comm]
    ring

/-! ### Walks -/

lemma verts_cons (v : V) (a : E) (l : List E) : verts G v (a :: l) = v :: verts G (G.head a) l := by
  simp [verts]

lemma walk_drop : ∀ {v w : V} {l : List E}, IsWalk G v w l → ∀ (k : ℕ) (x : V),
    (verts G v l)[k]? = some x → IsWalk G x w (l.drop k) ∧ verts G x (l.drop k) = (verts G v l).drop k
  | v, w, [], h, k, x, hx => by
    simp only [verts, List.map_nil] at hx
    cases k with
    | zero => simp at hx; subst hx; exact ⟨h, by simp [verts]⟩
    | succ k => simp at hx
  | v, w, a :: l, h, k, x, hx => by
    rw [verts_cons] at hx ⊢
    cases k with
    | zero => simp at hx; subst hx; exact ⟨h, by simp [verts]⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at hx
      simpa using walk_drop h.2 k x hx

lemma walk_take : ∀ {v w : V} {l : List E}, IsWalk G v w l → ∀ (k : ℕ) (x : V),
    (verts G v l)[k]? = some x → IsWalk G v x (l.take k)
  | v, w, [], h, k, x, hx => by
    simp only [verts, List.map_nil] at hx
    cases k with
    | zero => simp at hx; subst hx; simp
    | succ k => simp at hx
  | v, w, a :: l, h, k, x, hx => by
    rw [verts_cons] at hx
    cases k with
    | zero => simp at hx; subst hx; simp
    | succ k =>
      simp only [List.getElem?_cons_succ] at hx
      simp only [List.take_succ_cons, isWalk_cons]
      exact ⟨h.1, walk_take h.2 k x hx⟩

lemma shortcut : ∀ {u w : V} {l : List E}, IsWalk G u w l →
    ∃ l', IsWalk G u w l' ∧ (verts G u l').Nodup ∧ ∀ a ∈ l', a ∈ l
  | u, w, [], h => ⟨[], h, by simp [verts], by simp⟩
  | u, w, a :: l, h => by
    rw [isWalk_cons] at h
    obtain ⟨l1, h1, hn1, hs1⟩ := shortcut h.2
    by_cases hu : u ∈ verts G (G.head a) l1
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hu
      obtain ⟨hw, hv⟩ := walk_drop G h1 k u hk
      refine ⟨l1.drop k, hw, ?_, ?_⟩
      · rw [hv]; exact hn1.sublist (List.drop_sublist _ _)
      · intro b hb; exact List.mem_cons_of_mem _ (hs1 b (List.mem_of_mem_drop hb))
    · refine ⟨a :: l1, ⟨h.1, h1⟩, ?_, ?_⟩
      · rw [verts_cons]; exact List.nodup_cons.2 ⟨hu, hn1⟩
      · intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs1 b hb)

lemma isPath_of_nodup {u w : V} {l : List E} (h : IsWalk G u w l) (hnd : (verts G u l).Nodup) :
    G.IsPath u w l.toFinset := by
  have hlen : (verts G u l).length = l.length + 1 := by simp [verts]
  refine ⟨l.length, fun i => (verts G u l)[i.val]'(by omega), fun i => l[i.val], ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hij)
  · simp [verts]
  · simp only [Fin.val_last]
    by_cases hl : l = []
    · subst hl; simpa [verts] using h
    · have := h.last G hl
      rw [List.getLast_eq_getElem] at this
      simp only [verts]
      rw [List.getElem_cons]
      split_ifs with h0
      · exfalso; apply hl; exact List.length_eq_zero_iff.1 h0
      · simp only [List.getElem_map]
        convert this using 3
  · intro i
    refine ⟨h.getElem_verts G i.val i.2, ?_⟩
    simp [verts]
  · ext a
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact List.getElem_mem _

lemma tails_eq : ∀ {v w : V} {l : List E}, IsWalk G v w l → l.map G.tail = (verts G v l).dropLast
  | v, w, [], _ => by simp [verts]
  | v, w, a :: l, h => by
    rw [isWalk_cons] at h
    rw [verts_cons, List.map_cons, tails_eq h.2, h.1]
    rw [List.dropLast_cons_of_ne_nil (by simp [verts])]

lemma verts_getLast : ∀ {v w : V} {l : List E} (h : IsWalk G v w l),
    (verts G v l).getLast (by simp [verts]) = w
  | v, w, [], h => by simpa [verts] using h
  | v, w, a :: l, h => by
    rw [isWalk_cons] at h
    simp only [verts_cons]
    rw [List.getLast_cons (by simp [verts])]
    exact verts_getLast h.2

lemma cycle_of_walk {e : E} {l : List E} (h : IsWalk G (G.head e) (G.tail e) l)
    (hnd : (verts G (G.head e) l).Nodup) : G.IsDirectedCycle (e :: l).toFinset := by
  apply cycle_of_closed_nodup G (u := G.tail e) (l := e :: l) ((isWalk_cons G).2 ⟨rfl, h⟩) (by simp)
  rw [List.map_cons, tails_eq G h]
  refine List.nodup_cons.2 ⟨?_, hnd.sublist (List.dropLast_sublist _)⟩
  intro hm
  have hsplit := List.dropLast_append_getLast (l := verts G (G.head e) l) (by simp [verts])
  rw [verts_getLast G h] at hsplit
  have := hnd
  rw [← hsplit] at this
  exact (List.nodup_append.1 this).2.2 _ hm _ (List.mem_singleton_self _) rfl

/-! ### Positive reachability -/

/-- `w` is reachable from `u` along arcs carrying positive flow -/
def PR (x : E → ℝ) (u w : V) : Prop := ∃ l, IsWalk G u w l ∧ ∀ a ∈ l, 0 < x a

lemma PR.refl (x : E → ℝ) (u : V) : PR G x u u := ⟨[], rfl, by simp⟩

lemma PR.trans {x : E → ℝ} {u v w : V} (h1 : PR G x u v) (h2 : PR G x v w) : PR G x u w := by
  obtain ⟨l1, w1, p1⟩ := h1; obtain ⟨l2, w2, p2⟩ := h2
  refine ⟨l1 ++ l2, w1.append G w2, fun a ha => ?_⟩
  rcases List.mem_append.1 ha with ha | ha
  · exact p1 a ha
  · exact p2 a ha

lemma PR.arc {x : E → ℝ} {a : E} (ha : 0 < x a) : PR G x (G.tail a) (G.head a) :=
  ⟨[a], isWalk_single G, by simpa using ha⟩

lemma sum_bal_set (x : E → ℝ) (R : Finset V) :
    ∑ v ∈ R, bal G x v =
      ∑ e, x e * ((if G.head e ∈ R then 1 else 0) - (if G.tail e ∈ R then 1 else 0)) := by
  simp_rw [bal_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.mul_sum]
  congr 1
  unfold coef
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]

lemma sum_rhs (s t : V) (R : Finset V) :
    ∑ v ∈ R, ((if v = t then (1 : ℝ) else 0) - (if v = s then 1 else 0)) =
      (if t ∈ R then 1 else 0) - (if s ∈ R then 1 else 0) := by
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']

variable {G}

lemma flow_fwd {s t : V} {x : E → ℝ} (hx : x ∈ G.Xflow s t) {e : E} (he : 0 < x e) :
    PR G x (G.head e) t ∨ PR G x (G.head e) (G.tail e) := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨ht, hte⟩ := hc
  rw [mem_Xflow_iff] at hx
  let R : Finset V := Finset.univ.filter (fun v => PR G x (G.head e) v)
  have hsum := sum_bal_set G x R
  rw [Finset.sum_congr rfl (fun v _ => hx.2 v), sum_rhs] at hsum
  have htR : t ∉ R := by simp [R, ht]
  have hterm : ∀ a, 0 ≤ x a * ((if G.head a ∈ R then 1 else 0) - (if G.tail a ∈ R then 1 else 0)) := by
    intro a
    by_cases h1 : G.tail a ∈ R
    · by_cases h2 : G.head a ∈ R
      · simp [h1, h2]
      · have hx0 : x a = 0 := by
          by_contra hne
          have hpos : 0 < x a := lt_of_le_of_ne (hx.1 a) (Ne.symm hne)
          apply h2
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
          exact h1.trans G (PR.arc G hpos)
        simp [hx0]
    · by_cases h2 : G.head a ∈ R
      · simp [h1, h2, hx.1 a]
      · simp [h1, h2]
  have he' : 0 < x e * ((if G.head e ∈ R then 1 else 0) - (if G.tail e ∈ R then 1 else 0)) := by
    have h1 : G.head e ∈ R := by simp [R, PR.refl]
    have h2 : G.tail e ∉ R := by simp [R, hte]
    simp [h1, h2, he]
  have hpos : 0 < ∑ a, x a * ((if G.head a ∈ R then 1 else 0) - (if G.tail a ∈ R then 1 else 0)) :=
    lt_of_lt_of_le he' (Finset.single_le_sum (fun a _ => hterm a) (Finset.mem_univ e))
  rw [← hsum] at hpos
  simp only [htR, if_false] at hpos
  split_ifs at hpos <;> linarith

lemma flow_bwd {s t : V} {x : E → ℝ} (hx : x ∈ G.Xflow s t) {e : E} (he : 0 < x e) :
    PR G x s (G.tail e) ∨ PR G x (G.head e) (G.tail e) := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨hs, hte⟩ := hc
  rw [mem_Xflow_iff] at hx
  let R : Finset V := Finset.univ.filter (fun v => PR G x v (G.tail e))
  have hsum := sum_bal_set G x R
  rw [Finset.sum_congr rfl (fun v _ => hx.2 v), sum_rhs] at hsum
  have hsR : s ∉ R := by simp [R, hs]
  have hterm : ∀ a, x a * ((if G.head a ∈ R then 1 else 0) - (if G.tail a ∈ R then 1 else 0)) ≤ 0 := by
    intro a
    by_cases h2 : G.head a ∈ R
    · by_cases h1 : G.tail a ∈ R
      · simp [h1, h2]
      · have hx0 : x a = 0 := by
          by_contra hne
          have hpos : 0 < x a := lt_of_le_of_ne (hx.1 a) (Ne.symm hne)
          apply h1
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at h2 ⊢
          exact (PR.arc G hpos).trans G h2
        simp [hx0]
    · by_cases h1 : G.tail a ∈ R
      · simp [h1, h2, hx.1 a]
      · simp [h1, h2]
  have he' : x e * ((if G.head e ∈ R then 1 else 0) - (if G.tail e ∈ R then 1 else 0)) < 0 := by
    have h1 : G.tail e ∈ R := by simp [R, PR.refl]
    have h2 : G.head e ∉ R := by simp [R, hte]
    simp [h1, h2, he]
  have hneg : ∑ a, x a * ((if G.head a ∈ R then 1 else 0) - (if G.tail a ∈ R then 1 else 0)) < 0 := by
    calc _ ≤ x e * ((if G.head e ∈ R then 1 else 0) - (if G.tail e ∈ R then 1 else 0)) := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e)]
          have : ∑ a ∈ Finset.univ.erase e,
              x a * ((if G.head a ∈ R then 1 else 0) - (if G.tail a ∈ R then 1 else 0)) ≤ 0 :=
            Finset.sum_nonpos (fun a _ => hterm a)
          linarith
      _ < 0 := he'
  rw [← hsum] at hneg
  simp only [hsR, if_false] at hneg
  split_ifs at hneg <;> linarith

/-- **Flow support.** An arc carrying positive flow in a unit `s`-`t`-flow lies on an
`s`-`t`-path or on a directed cycle. -/
theorem flow_mem {s t : V} {x : E → ℝ} (hx : x ∈ G.Xflow s t) {e : E} (he : 0 < x e) :
    e ∈ G.arcsOnPathOrCycle s t := by
  by_cases hc : PR G x (G.head e) (G.tail e)
  · obtain ⟨l, hl, -⟩ := hc
    obtain ⟨l', hl', hnd, -⟩ := shortcut G hl
    exact Or.inr ⟨_, cycle_of_walk G hl' hnd, by simp⟩
  · have h1 := (flow_fwd hx he).resolve_right hc
    have h2 := (flow_bwd hx he).resolve_right hc
    obtain ⟨l2, w2, p2⟩ := h1
    obtain ⟨l1, w1, p1⟩ := h2
    obtain ⟨m2, w2', n2, s2⟩ := shortcut G w2
    obtain ⟨m1, w1', n1, s1⟩ := shortcut G w1
    have hdisj : ∀ z, z ∈ verts G s m1 → z ∉ verts G (G.head e) m2 := by
      intro z hz1 hz2
      apply hc
      obtain ⟨k1, hk1⟩ := List.mem_iff_getElem?.1 hz1
      obtain ⟨k2, hk2⟩ := List.mem_iff_getElem?.1 hz2
      have a1 := (walk_drop G w1' k1 z hk1).1
      have a2 := walk_take G w2' k2 z hk2
      refine PR.trans G ⟨_, a2, fun a ha => p2 a (s2 a (List.mem_of_mem_take ha))⟩
        ⟨_, a1, fun a ha => p1 a (s1 a (List.mem_of_mem_drop ha))⟩
    have hw : IsWalk G s t (m1 ++ e :: m2) := w1'.append G ((isWalk_cons G).2 ⟨rfl, w2'⟩)
    have hv : verts G s (m1 ++ e :: m2) = verts G s m1 ++ verts G (G.head e) m2 := by
      simp [verts]
    have hnd : (verts G s (m1 ++ e :: m2)).Nodup := by
      rw [hv, List.nodup_append]
      exact ⟨n1, n2, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
    exact Or.inl ⟨_, isPath_of_nodup G hw hnd, by simp⟩

end IC41

end

-- ===== Solutions/IC41b.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IC46

/-! # Theorem 4.1, part 2: a circulation supported on a forest vanishes -/

namespace IC41

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Digraph V E)

/-- `a` joins `x` and `y` in either orientation -/
def Joins (a : E) (x y : V) : Prop :=
  (G.tail a = x ∧ G.head a = y) ∨ (G.tail a = y ∧ G.head a = x)

lemma Joins.symm {a : E} {x y : V} (h : Joins G a x y) : Joins G a y x := Or.symm h

/-- an undirected path `v₀ — v₁ — ⋯ — v_m` along arcs of `F` -/
def UP (F : Set E) (m : ℕ) (v : Fin (m + 1) → V) (a : Fin m → E) : Prop :=
  Function.Injective v ∧ (∀ i, a i ∈ F) ∧ ∀ i : Fin m, Joins G (a i) (v i.castSucc) (v i.succ)

variable {G}

lemma joins_eq {a : E} {x y x' y' : V} (h : Joins G a x y) (h' : Joins G a x' y') :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  unfold Joins at h h'
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨h1.symm.trans h3, h2.symm.trans h4⟩
  · exact Or.inr ⟨h1.symm.trans h3, h2.symm.trans h4⟩
  · exact Or.inr ⟨h2.symm.trans h4, h1.symm.trans h3⟩
  · exact Or.inl ⟨h2.symm.trans h4, h1.symm.trans h3⟩

lemma UP.a_inj {F : Set E} {m : ℕ} {v : Fin (m + 1) → V} {a : Fin m → E} (h : UP G F m v a) :
    Function.Injective a := by
  intro i j hij
  have hi := h.2.2 i
  have hj := h.2.2 j
  rw [hij] at hi
  rcases joins_eq hi hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Fin.ext (by simpa using congrArg Fin.val (h.1 h1))
  · have e1 := congrArg Fin.val (h.1 h1)
    have e2 := congrArg Fin.val (h.1 h2)
    simp at e1 e2
    omega

lemma not_loop_of_noCycle {F : Set E} (hF : ¬ G.HasUndirectedCycle F) {c : E} (hc : c ∈ F) :
    G.tail c ≠ G.head c := by
  intro hl
  apply hF
  refine ⟨0, fun _ => G.tail c, fun _ => c, fun i j _ => Fin.ext (by have := i.2; have := j.2; omega),
    fun i j _ => Fin.ext (by have := i.2; have := j.2; omega), fun _ => hc, fun i => Or.inl ⟨rfl, hl.symm⟩⟩

/-- closing an undirected path into an undirected cycle -/
lemma cycle_close {F : Set E} {n : ℕ} {v : Fin (n + 1) → V} {a : Fin n → E} (hup : UP G F n v a)
    (j : ℕ) (hjn : j ≤ n) (hj1 : 1 ≤ j) (c : E) (hc : c ∈ F)
    (hcj : Joins G c (v ⟨j, by omega⟩) (v 0)) (hca : ∀ i : Fin n, i.val < j → a i ≠ c) :
    G.HasUndirectedCycle F := by
  refine ⟨j, fun i => v ⟨i.val, by omega⟩,
    fun i => if h : i.val < j then a ⟨i.val, by omega⟩ else c, ?_, ?_, ?_, ?_⟩
  · intro i i' hii
    have := hup.1 hii
    simp only [Fin.mk.injEq] at this
    exact Fin.ext this
  · intro i i' hii
    simp only at hii
    split_ifs at hii with h1 h2 h2
    · have := hup.a_inj hii
      simp only [Fin.mk.injEq] at this
      exact Fin.ext this
    · exact absurd hii (hca _ h1)
    · exact absurd hii.symm (hca _ h2)
    · exact Fin.ext (by omega)
  · intro i
    simp only
    split_ifs
    · exact hup.2.1 _
    · exact hc
  · intro i
    simp only
    split_ifs with h
    · have hv : ((i + 1 : Fin (j + 1)) : ℕ) = i.val + 1 := by
        rw [Fin.val_add_one_of_lt']; omega
      have := hup.2.2 ⟨i.val, by omega⟩
      simp only [Fin.castSucc_mk, Fin.succ_mk] at this
      have e : (⟨(i + 1 : Fin (j + 1)).val, by omega⟩ : Fin (n + 1)) = ⟨i.val + 1, by omega⟩ :=
        Fin.ext hv
      rw [e]
      exact this
    · have hi : i.val = j := by omega
      have hv : ((i + 1 : Fin (j + 1)) : ℕ) = 0 := by
        rw [Fin.val_add_one]; split_ifs with hh
        · rfl
        · exfalso; apply hh; ext; simp [hi]
      have e1 : (⟨(i + 1 : Fin (j + 1)).val, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext hv
      have e2 : (⟨i.val, by omega⟩ : Fin (n + 1)) = ⟨j, by omega⟩ := Fin.ext hi
      rw [e1, e2]
      exact hcj

/-- **Leaf lemma.** If `F` contains no undirected cycle and `a₀ ∈ F`, some node is incident to
exactly one arc `b ∈ F`, and `b` is not a loop. -/
theorem forest_leaf (F : Set E) (hF : ¬ G.HasUndirectedCycle F) (a0 : E) (ha0 : a0 ∈ F) :
    ∃ (v0 : V) (b : E), b ∈ F ∧ (G.tail b = v0 ∨ G.head b = v0) ∧ G.tail b ≠ G.head b ∧
      ∀ c ∈ F, (G.tail c = v0 ∨ G.head c = v0) → c = b := by
  classical
  have hnl := not_loop_of_noCycle hF ha0
  let P : ℕ → Prop := fun k => 1 ≤ k ∧ ∃ v a, UP G F k v a
  have hP1 : P 1 := by
    refine ⟨le_refl _, ![G.tail a0, G.head a0], ![a0], ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    · intro i; fin_cases i; simpa using ha0
    · intro i; fin_cases i; left; simp
  have hbound : ∀ k, P k → k + 1 ≤ Fintype.card V := by
    rintro k ⟨-, v, a, hup⟩
    have := Fintype.card_le_of_injective v hup.1
    simpa using this
  have hPK : P (Nat.findGreatest P (Fintype.card V)) :=
    Nat.findGreatest_spec (m := 1) (by have := hbound 1 hP1; omega) hP1
  have hmax : ∀ k, P k → k ≤ Nat.findGreatest P (Fintype.card V) :=
    fun k hk => Nat.le_findGreatest (by have := hbound k hk; omega) hk
  generalize Nat.findGreatest P (Fintype.card V) = K at hPK hmax
  obtain ⟨hK1, v, a, hup⟩ := hPK
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  have hb := hup.2.2 0
  simp only [Fin.castSucc_zero] at hb
  have hv01 : v 0 ≠ v (Fin.succ 0) := by
    intro h; have := hup.1 h; simp [Fin.ext_iff] at this
  refine ⟨v 0, a 0, hup.2.1 0, ?_, ?_, ?_⟩
  · rcases hb with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  · intro hl
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hv01 (h1 ▸ h2 ▸ hl)
    · exact hv01 (h2 ▸ h1 ▸ hl.symm)
  · intro c hc hinc
    by_contra hcb
    -- the other endpoint of `c`
    obtain ⟨w, hjoin⟩ : ∃ w, Joins G c (v 0) w := by
      rcases hinc with h | h
      · exact ⟨G.head c, Or.inl ⟨h, rfl⟩⟩
      · exact ⟨G.tail c, Or.inr ⟨rfl, h⟩⟩
    have hcl := not_loop_of_noCycle hF hc
    have hw0 : w ≠ v 0 := by
      intro hw
      rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hcl (h1.trans (hw ▸ h2.symm))
      · exact hcl (h1.trans (hw ▸ h2.symm))
    by_cases hwr : w ∈ Set.range v
    · obtain ⟨j, rfl⟩ := hwr
      have hj0 : j ≠ 0 := fun h => hw0 (h ▸ rfl)
      have hj1 : 1 ≤ j.val := by
        rcases Nat.eq_zero_or_pos j.val with h | h
        · exact absurd (Fin.ext h) hj0
        · exact h
      apply hF
      refine cycle_close hup j.val (by omega) hj1 c hc ?_ ?_
      · simpa using hjoin.symm
      · intro i hi heq
        rcases Nat.eq_zero_or_pos i.val with h0 | h0
        · exact hcb (by rw [← heq]; congr 1; exact Fin.ext h0)
        · -- `a i` does not touch `v 0`
          have hai := hup.2.2 i
          rw [heq] at hai
          rcases joins_eq hjoin hai with ⟨h1, -⟩ | ⟨h1, -⟩
          · have := congrArg Fin.val (hup.1 h1); simp at this; omega
          · have := congrArg Fin.val (hup.1 h1); simp at this
    · -- extend the path at the front
      have hext : P (n + 1 + 1) := by
        refine ⟨by omega, Fin.cons w v, Fin.cons c a, ?_, ?_, ?_⟩
        · exact Fin.cons_injective_iff.2 ⟨hwr, hup.1⟩
        · intro i
          refine Fin.cases ?_ (fun i => ?_) i
          · simpa using hc
          · simpa using hup.2.1 i
        · intro i
          refine Fin.cases ?_ (fun i => ?_) i
          · simpa using hjoin.symm
          · simpa using hup.2.2 i
      have := hmax _ hext
      omega

/-- **A circulation supported on a forest is zero.** -/
theorem circ_zero (d : E → ℝ) (hd : ∀ v, bal G d v = 0) (F : Set E)
    (hF : ¬ G.HasUndirectedCycle F) (hsupp : ∀ e, d e ≠ 0 → e ∈ F) : d = 0 := by
  classical
  by_contra hne
  obtain ⟨e0, he0⟩ : ∃ e, d e ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  let F' : Set E := {e | d e ≠ 0}
  have hF' : ¬ G.HasUndirectedCycle F' := by
    rintro ⟨m, v, a, hv, ha, hmem, hj⟩
    exact hF ⟨m, v, a, hv, ha, fun i => hsupp _ (hmem i), hj⟩
  obtain ⟨v0, b, hb, hinc, hnl, huniq⟩ := forest_leaf F' hF' e0 he0
  have hbal := hd v0
  rw [bal_eq_sum] at hbal
  rw [Finset.sum_eq_single b] at hbal
  · have hcoef : coef G b v0 ≠ 0 := by
      unfold coef
      rcases hinc with h | h
      · have : G.head b ≠ v0 := fun h' => hnl (h.trans h'.symm)
        simp [h, this]
      · have : G.tail b ≠ v0 := fun h' => hnl (h'.trans h.symm)
        simp [h, this]
    exact mul_ne_zero hb hcoef hbal
  · intro c _ hcb
    by_cases hc : d c = 0
    · simp [hc]
    · have hni : ¬ (G.tail c = v0 ∨ G.head c = v0) := fun h => hcb (huniq c hc h)
      push Not at hni
      unfold coef
      simp [hni.1, hni.2]
  · simp

end IC41

end

-- ===== Solutions/IC41c.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IC46

/-! # Theorem 4.1, part 3: the characterization -/

namespace IC41

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Digraph V E)

lemma bal_add (x y : E → ℝ) (v : V) : bal G (fun e => x e + y e) v = bal G x v + bal G y v := by
  simp only [bal_eq_sum, add_mul, Finset.sum_add_distrib]

lemma bal_sub (x y : E → ℝ) (v : V) : bal G (fun e => x e - y e) v = bal G x v - bal G y v := by
  simp only [bal_eq_sum, sub_mul, Finset.sum_sub_distrib]

lemma bal_comb {n : ℕ} (c c' : ℝ) (y : Fin n → E → ℝ) (d : E → ℝ) (v : V) :
    bal G (fun e => c * (∑ i, y i e) + c' * d e) v = c * ∑ i, bal G (y i) v + c' * bal G d v := by
  simp only [bal_eq_sum, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  congr 1
  exact Finset.sum_comm

lemma indicator_nonneg (P : Finset E) (e : E) : 0 ≤ Digraph.indicator P e := by
  unfold Digraph.indicator; split_ifs <;> norm_num

lemma indicator_of_mem {P : Finset E} {e : E} (h : e ∈ P) : Digraph.indicator P e = 1 := by
  simp [Digraph.indicator, h]

lemma bal_indicator (P : Finset E) (v : V) : bal G (Digraph.indicator P) v = ∑ e ∈ P, coef G e v := by
  have hP : P = Finset.univ.filter (· ∈ P) := by ext; simp
  rw [bal_eq_sum]
  conv_rhs => rw [hP, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ P
  · rw [indicator_of_mem he, if_pos he, one_mul]
  · rw [if_neg he]; simp [Digraph.indicator, he]

lemma bal_path {u w : V} {P : Finset E} (h : G.IsPath u w P) (z : V) :
    bal G (Digraph.indicator P) z = (if z = w then 1 else 0) - (if z = u then 1 else 0) := by
  obtain ⟨m, v, a, hv, hv0, hvl, ha, rfl⟩ := h
  have hainj : Function.Injective a := fun i j hij => by
    have := congrArg G.tail hij
    rw [(ha i).1, (ha j).1] at this
    exact Fin.castSucc_injective _ (hv this)
  rw [bal_indicator, Finset.sum_image (fun i _ j _ hij => hainj hij)]
  have hw := isWalk_ofFn G m v a ha
  rw [hv0, hvl] at hw
  have := walk_coef_sum G hw z
  simpa [List.map_ofFn, List.sum_ofFn] using this

lemma bal_cycle {C : Finset E} (h : G.IsDirectedCycle C) (z : V) : bal G (Digraph.indicator C) z = 0 := by
  obtain ⟨m, v, a, hv, ha, rfl⟩ := h
  have hainj : Function.Injective a := fun i j hij => by
    have := congrArg G.tail hij
    rw [(ha i).1, (ha j).1] at this
    exact hv this
  rw [bal_indicator, Finset.sum_image (fun i _ j _ hij => hainj hij)]
  have key : ∀ i, coef G (a i) z = (if v (i + 1) = z then 1 else 0) - (if v i = z then 1 else 0) := by
    intro i; unfold coef; rw [(ha i).1, (ha i).2]
  simp only [key, Finset.sum_sub_distrib, sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight (1 : Fin (m + 1))) _ (fun i => if v i = z then (1 : ℝ) else 0) (fun _ => rfl)

lemma path_mem_Xflow {s t : V} {P : Finset E} (h : G.IsPath s t P) : Digraph.indicator P ∈ G.Xflow s t :=
  (mem_Xflow_iff G).2 ⟨indicator_nonneg P, bal_path G h⟩

/-- The signed incidence vector of an undirected cycle is a circulation. -/
lemma signed_circ {m : ℕ} {v : Fin (m + 1) → V} {a : Fin (m + 1) → E} (ha : Function.Injective a)
    (hj : ∀ i : Fin (m + 1), (G.tail (a i) = v i ∧ G.head (a i) = v (i + 1)) ∨
        (G.tail (a i) = v (i + 1) ∧ G.head (a i) = v i)) :
    ∃ d : E → ℝ, (∀ z, bal G d z = 0) ∧ (∀ e, (∀ i, a i ≠ e) → d e = 0) ∧
      ∀ i, d (a i) = 1 ∨ d (a i) = -1 := by
  classical
  let σ : Fin (m + 1) → ℝ := fun i =>
    if G.tail (a i) = v i ∧ G.head (a i) = v (i + 1) then 1 else -1
  refine ⟨fun e => ∑ i, if a i = e then σ i else 0, ?_, ?_, ?_⟩
  · intro z
    rw [bal_eq_sum]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have key : ∀ i, ∑ e, (if a i = e then σ i else 0) * coef G e z =
        (if v (i + 1) = z then 1 else 0) - (if v i = z then 1 else 0) := by
      intro i
      rw [Finset.sum_eq_single (a i)]
      · rw [if_pos rfl]
        by_cases hf : G.tail (a i) = v i ∧ G.head (a i) = v (i + 1)
        · simp only [σ, if_pos hf, one_mul]
          unfold coef; rw [hf.1, hf.2]
        · have hb := (hj i).resolve_left hf
          simp only [σ, if_neg hf]
          unfold coef; rw [hb.1, hb.2]; ring
      · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
      · simp
    simp only [key, Finset.sum_sub_distrib, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.addRight (1 : Fin (m + 1))) _ (fun i => if v i = z then (1 : ℝ) else 0) (fun _ => rfl)
  · intro e he
    exact Finset.sum_eq_zero (fun i _ => if_neg (he i))
  · intro j
    simp only
    rw [Finset.sum_eq_single j (fun i _ hi => if_neg (fun h => hi (ha h))) (by simp), if_pos rfl]
    simp only [σ]
    split_ifs
    · left; rfl
    · right; rfl

/-- **Theorem 4.1** (arXiv:2602.16311v1). -/
theorem main (s t : V) (hst : ∃ P : Finset E, G.IsPath s t P) (S : Finset E) :
    IsIdentifying (G.Xflow s t) S ↔
      ¬ G.HasUndirectedCycle (G.arcsOnPathOrCycle s t \ (S : Set E)) := by
  classical
  constructor
  · rintro hid ⟨m, v, a, hv, ha, hmem, hj⟩
    obtain ⟨P0, hP0⟩ := hst
    have hy : ∀ i, ∃ y ∈ G.Xflow s t, (∀ e, 0 ≤ y e) ∧ 1 ≤ y (a i) := by
      intro i
      obtain ⟨hE', -⟩ := hmem i
      rcases hE' with ⟨P, hP, hiP⟩ | ⟨C, hC, hiC⟩
      · exact ⟨Digraph.indicator P, path_mem_Xflow G hP, indicator_nonneg P,
          (indicator_of_mem hiP).ge⟩
      · refine ⟨fun e => Digraph.indicator P0 e + Digraph.indicator C e, ?_, ?_, ?_⟩
        · refine (mem_Xflow_iff G).2 ⟨fun e => add_nonneg (indicator_nonneg _ _)
            (indicator_nonneg _ _), fun z => ?_⟩
          rw [bal_add, bal_path G hP0, bal_cycle G hC, add_zero]
        · intro e; exact add_nonneg (indicator_nonneg _ _) (indicator_nonneg _ _)
        · have := indicator_nonneg P0 (a i)
          simp only
          rw [indicator_of_mem hiC]; linarith
    choose y hyX hy0 hy1 using hy
    obtain ⟨d, hd0, hdout, hdin⟩ := signed_circ G ha hj
    have hdle : ∀ e, |d e| ≤ ∑ i, y i e := by
      intro e
      by_cases hex : ∃ j, a j = e
      · obtain ⟨j, rfl⟩ := hex
        have h1 : |d (a j)| = 1 := by rcases hdin j with h | h <;> rw [h] <;> norm_num
        rw [h1]
        exact (hy1 j).trans (Finset.single_le_sum (fun i _ => hy0 i (a j)) (Finset.mem_univ j))
      · push Not at hex
        rw [hdout e hex, abs_zero]
        exact Finset.sum_nonneg (fun i _ => hy0 i e)
    set c : ℝ := 1 / (m + 1) with hc
    have hcpos : 0 < c := by rw [hc]; positivity
    have pert : ∀ c' : ℝ, |c'| = c → (fun e => c * (∑ i, y i e) + c' * d e) ∈ G.Xflow s t := by
      intro c' hc'
      refine (mem_Xflow_iff G).2 ⟨fun e => ?_, fun z => ?_⟩
      · have h1 : |c' * d e| ≤ c * ∑ i, y i e := by
          rw [abs_mul, hc']; exact mul_le_mul_of_nonneg_left (hdle e) hcpos.le
        have := neg_abs_le (c' * d e)
        linarith
      · rw [bal_comb, hd0, mul_zero, add_zero]
        simp only [fun i => ((mem_Xflow_iff G).1 (hyX i)).2 z, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        rw [hc]; push_cast; field_simp
    have hx1 := pert c (abs_of_pos hcpos)
    have hx2 := pert (-c) (by rw [abs_neg, abs_of_pos hcpos])
    have hne : (fun e => c * (∑ i, y i e) + c * d e) ≠ (fun e => c * (∑ i, y i e) + (-c) * d e) := by
      intro h
      have : c * (∑ i, y i (a 0)) + c * d (a 0) = c * (∑ i, y i (a 0)) + (-c) * d (a 0) :=
        congrFun h (a 0)
      have h2 : c * d (a 0) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact hcpos.ne' h3
      · rcases hdin 0 with h4 | h4 <;> rw [h4] at h3 <;> norm_num at h3
    obtain ⟨e, heS, hne'⟩ := hid _ hx1 _ hx2 hne
    apply hne'
    have : d e = 0 := hdout e (fun i hi => (hmem i).2 (by rw [hi]; exact heS))
    simp [this]
  · intro hF x hx x' hx' hne
    by_contra hall
    push Not at hall
    apply hne
    have hx1 := (mem_Xflow_iff G).1 hx
    have hx2 := (mem_Xflow_iff G).1 hx'
    have hz := circ_zero (fun e => x e - x' e)
      (fun z => by rw [bal_sub, hx1.2, hx2.2, sub_self]) _ hF (fun e he => ?_)
    · funext e
      have := congrFun hz e
      simp only [Pi.zero_apply] at this
      linarith
    · refine ⟨?_, fun heS => he (by rw [hall e heS, sub_self])⟩
      have hne' : x e ≠ x' e := fun h => he (by rw [h, sub_self])
      rcases lt_or_gt_of_ne hne' with h | h
      · exact flow_mem hx' (lt_of_le_of_lt (hx1.1 e) h)
      · exact flow_mem hx (lt_of_le_of_lt (hx2.1 e) h)

end IC41

end

-- ===== Solutions/IC42G.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Graph facts for Corollary 4.2

* `E'` (arcs on an `s`-`t`-path or a directed cycle) through reachability;
* no `s`-`t`-path ⇒ no unit `s`-`t`-flow;
* an arc set has no undirected cycle iff its incidence vectors `χ_head − χ_tail` are independent;
* a linear matroid restricted to a set `D` is a matroid. -/

namespace IC42
open IdentifyControl IC46 IC41 CombOpt.MatroidPolytope

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Digraph V E)

lemma cyc_reach_k {m : ℕ} {v : Fin (m + 1) → V} {a : Fin (m + 1) → E}
    (ha : ∀ i : Fin (m + 1), G.tail (a i) = v i ∧ G.head (a i) = v (i + 1)) :
    ∀ k : ℕ, ∀ i : Fin (m + 1), (hk : i.val + k ≤ m) → Reach G (v i) (v ⟨i.val + k, by omega⟩)
  | 0, i, _ => by simpa using Reach.refl G (v i)
  | k + 1, i, hk => by
    have h := cyc_reach_k ha k i (by omega)
    have h2 := Reach.arc G (a ⟨i.val + k, by omega⟩)
    rw [(ha _).1, (ha _).2] at h2
    have e : (⟨i.val + k, by omega⟩ + 1 : Fin (m + 1)) = ⟨i.val + (k + 1), by omega⟩ := by
      ext; rw [Fin.val_add_one_of_lt (by simp [Fin.lt_iff_val_lt_val]; omega)]; simp; omega
    rw [e] at h2
    exact h.trans G h2

lemma cyc_reach_all {m : ℕ} {v : Fin (m + 1) → V} {a : Fin (m + 1) → E}
    (ha : ∀ i : Fin (m + 1), G.tail (a i) = v i ∧ G.head (a i) = v (i + 1)) (i j : Fin (m + 1)) :
    Reach G (v i) (v j) := by
  have up : ∀ i j : Fin (m + 1), i.val ≤ j.val → Reach G (v i) (v j) := by
    intro i j hij
    have := cyc_reach_k G ha (j.val - i.val) i (by omega)
    have e : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (m + 1)) = j := Fin.ext (by simp; omega)
    rwa [e] at this
  rcases le_or_gt i.val j.val with h | h
  · exact up i j h
  · have h1 := up i (Fin.last m) (by simp; omega)
    have h2 := Reach.arc G (a (Fin.last m))
    rw [(ha _).1, (ha _).2, Fin.last_add_one] at h2
    exact (h1.trans G h2).trans G (up 0 j (by simp))

lemma cycle_reach {C : Finset E} (hC : G.IsDirectedCycle C) {e : E} (he : e ∈ C) :
    Reach G (G.head e) (G.tail e) := by
  obtain ⟨m, v, a, _, ha, rfl⟩ := hC
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at he
  obtain ⟨j, rfl⟩ := he
  rw [(ha j).1, (ha j).2]
  exact cyc_reach_all G ha _ _

/-- **`E'` through reachability.** -/
theorem mem_E'_iff (s t : V) (e : E) :
    e ∈ G.arcsOnPathOrCycle s t ↔
      (Reach G s (G.tail e) ∧ Reach G (G.head e) t) ∨ Reach G (G.head e) (G.tail e) := by
  constructor
  · rintro (⟨P, hP, heP⟩ | ⟨C, hC, heC⟩)
    · exact Or.inl (path_good G hP heP)
    · exact Or.inr (cycle_reach G hC heC)
  · intro h
    by_cases hc : Reach G (G.head e) (G.tail e)
    · obtain ⟨l, hl⟩ := hc
      obtain ⟨l', hl', hnd, -⟩ := shortcut G hl
      exact Or.inr ⟨_, cycle_of_walk G hl' hnd, by simp⟩
    · obtain ⟨⟨l1, w1⟩, ⟨l2, w2⟩⟩ := h.resolve_right hc
      obtain ⟨m2, w2', n2, -⟩ := shortcut G w2
      obtain ⟨m1, w1', n1, -⟩ := shortcut G w1
      have hdisj : ∀ z, z ∈ verts G s m1 → z ∉ verts G (G.head e) m2 := by
        intro z hz1 hz2
        apply hc
        obtain ⟨k1, hk1⟩ := List.mem_iff_getElem?.1 hz1
        obtain ⟨k2, hk2⟩ := List.mem_iff_getElem?.1 hz2
        have a1 := (walk_drop G w1' k1 z hk1).1
        have a2 := walk_take G w2' k2 z hk2
        exact Reach.trans G ⟨_, a2⟩ ⟨_, a1⟩
      have hw : IsWalk G s t (m1 ++ e :: m2) := w1'.append G ((isWalk_cons G).2 ⟨rfl, w2'⟩)
      have hv : verts G s (m1 ++ e :: m2) = verts G s m1 ++ verts G (G.head e) m2 := by
        simp [verts]
      have hnd : (verts G s (m1 ++ e :: m2)).Nodup := by
        rw [hv, List.nodup_append]
        exact ⟨n1, n2, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
      exact Or.inl ⟨_, isPath_of_nodup G hw hnd, by simp⟩

lemma path_iff_reach (s t : V) : (∃ P : Finset E, G.IsPath s t P) ↔ Reach G s t := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨l, hl, -⟩ := IsPath.walk G hP
    exact ⟨l, hl⟩
  · rintro ⟨l, hl⟩
    obtain ⟨l', hl', hnd, -⟩ := shortcut G hl
    exact ⟨_, isPath_of_nodup G hl' hnd⟩

/-- **No `s`-`t`-path, no flow.** -/
theorem xflow_empty {s t : V} (h : ¬ Reach G s t) (x : E → ℝ) : x ∉ G.Xflow s t := by
  classical
  intro hx
  rw [mem_Xflow_iff] at hx
  let R : Finset V := Finset.univ.filter (fun v => Reach G s v)
  have hsum := sum_bal_set G x R
  rw [Finset.sum_congr rfl (fun v _ => hx.2 v), sum_rhs] at hsum
  have htR : t ∉ R := by simp [R, h]
  have hsR : s ∈ R := by simp [R, Reach.refl]
  have hterm : ∀ a, 0 ≤ x a * ((if G.head a ∈ R then 1 else 0) - (if G.tail a ∈ R then 1 else 0)) := by
    intro a
    by_cases h1 : G.tail a ∈ R
    · have h2 : G.head a ∈ R := by
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
        exact h1.trans G (Reach.arc G a)
      simp [h1, h2]
    · by_cases h2 : G.head a ∈ R
      · simp [h1, h2, hx.1 a]
      · simp [h1, h2]
  have hnn := Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => hterm a)
  rw [← hsum] at hnn
  simp only [htR, hsR, if_false, if_true] at hnn
  linarith

/-- the incidence vector `χ_head − χ_tail` of an arc -/
noncomputable def inc (e : E) : V → ℝ := fun v => coef G e v

/-- **Forests are exactly the arc sets with independent incidence vectors.** -/
theorem forest_iff (F : Finset E) :
    ¬ G.HasUndirectedCycle (F : Set E) ↔ LinearIndepOn ℝ (inc G) (F : Set E) := by
  classical
  rw [LinearIndepOn, Fintype.linearIndependent_iff]
  constructor
  · intro hF g hg i
    let d : E → ℝ := fun e => if h : e ∈ F then g ⟨e, by simpa using h⟩ else 0
    have hbal : ∀ v, bal G d v = 0 := by
      intro v
      rw [bal_eq_sum]
      have h1 : ∑ e, d e * coef G e v = ∑ e ∈ F, d e * coef G e v := by
        rw [← Finset.sum_subset (Finset.subset_univ F)]
        intro e _ he; simp [d, he]
      have h2 : ∑ e ∈ F, d e * coef G e v = ∑ j : (F : Set E), g j * coef G j v := by
        rw [← Finset.sum_coe_sort F]
        apply Fintype.sum_equiv (Equiv.refl _) _ _ (fun j => ?_)
        simp [d]
      rw [h1, h2]
      have := congrArg (fun f => f v) hg
      simpa [inc] using this
    have hd := circ_zero d hbal (F : Set E) hF (fun e he => by
      by_contra hn; exact he (by simp [d, show e ∉ F from hn]))
    have := congrArg (fun f => f i.1) hd
    simpa [d, i.2] using this
  · rintro hli ⟨m, v, a, hv, ha, hmem, hj⟩
    obtain ⟨d, hbal, hsupp, hpm⟩ := signed_circ G ha hj
    let g : ↥(F : Set E) → ℝ := fun j => d (j : E)
    have hg : ∑ j, g j • inc G (j : E) = 0 := by
      funext z
      have hz := hbal z
      rw [bal_eq_sum] at hz
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, inc, Pi.zero_apply, g]
      rw [← hz]
      have hsub : ∀ e, e ∉ F → d e = 0 := fun e he => hsupp e (fun i h => he (h ▸ hmem i))
      rw [← Finset.sum_subset (Finset.subset_univ F) (fun e _ he => by simp [hsub e he])]
      rw [← Finset.sum_coe_sort F]
      exact Fintype.sum_equiv (Equiv.refl _) _ _ (fun j => rfl)
    have := hli g hg ⟨a 0, by simpa using hmem 0⟩
    rcases hpm 0 with h | h <;> simp [g, h] at this

/-- **A linear matroid restricted to `D`.** -/
def LinI {α W : Type} [AddCommGroup W] [Module ℝ W] (f : α → W) (D : Finset α) (F : Finset α) :
    Prop :=
  F ⊆ D ∧ LinearIndepOn ℝ f (F : Set α)

theorem isMatroid_linI {α W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [DecidableEq α] (f : α → W) (D : Finset α) : IsMatroid (LinI f D) := by
  refine ⟨⟨⟨Finset.empty_subset _, by simp⟩, fun A B hAB hB => ⟨hAB.trans hB.1,
    hB.2.mono (by exact_mod_cast hAB)⟩⟩, fun A J₁ J₂ h1 h2 => ?_⟩
  have key : ∀ J, IsBasisOf (LinI f D) A J →
      Submodule.span ℝ (f '' (J : Set α)) = Submodule.span ℝ (f '' ((A ∩ D : Finset α) : Set α)) := by
    intro J ⟨hJA, hJ, hmax⟩
    apply le_antisymm
    · exact Submodule.span_mono (Set.image_mono (by
        intro x hx; simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe] at hx ⊢
        exact ⟨hJA hx, hJ.1 hx⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨e, he, rfl⟩
      simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe] at he
      by_cases heJ : e ∈ J
      · exact Submodule.subset_span ⟨e, heJ, rfl⟩
      · by_contra hn
        have hI : LinI f D (insert e J) := by
          refine ⟨Finset.insert_subset he.2 hJ.1, ?_⟩
          rw [Finset.coe_insert, linearIndepOn_insert (by exact_mod_cast heJ)]
          exact ⟨hJ.2, hn⟩
        have := hmax (insert e J) (Finset.subset_insert e J) (Finset.insert_subset he.1 hJA) hI
        exact heJ (this ▸ Finset.mem_insert_self e J)
  have fr : ∀ J, IsBasisOf (LinI f D) A J →
      Module.finrank ℝ (Submodule.span ℝ (f '' (J : Set α))) = J.card := by
    intro J hJ
    have hli : LinearIndependent ℝ (fun j : (J : Set α) => f j) := hJ.2.1.2
    have : f '' (J : Set α) = Set.range (fun j : (J : Set α) => f j) := by ext; simp
    rw [this, finrank_span_eq_card hli]
    simp
  have f1 := fr J₁ h1
  have f2 := fr J₂ h2
  rw [key J₁ h1] at f1
  rw [key J₂ h2] at f2
  omega

end IC42

end

-- ===== Solutions/IC42M.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Corollary 4.2: optimality of the greedy output

`D` is the set `E'` of arcs on an `s`-`t`-path or a directed cycle when `t` is reachable from `s`,
and `∅` otherwise. If `J` is a maximum-weight forest inside `D` (independent incidence vectors),
then `O = (D \ J) ∪ {e ∉ D : w_e < 0}` is a minimum-weight identifying set of `X^flow_{G,s,t}`. -/

namespace IC42
open IdentifyControl IC46 IC41 CombOpt.MatroidPolytope

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Digraph V E)

/-- membership in `D` through reachability -/
def InD (s t : V) (e : E) : Prop :=
  Reach G s t ∧ ((Reach G s (G.tail e) ∧ Reach G (G.head e) t) ∨ Reach G (G.head e) (G.tail e))

lemma sum_neg_le (w : E → ℝ) (A N : Finset E) (hN : ∀ e ∈ N, w e < 0)
    (hA : ∀ e ∈ A, w e < 0 → e ∈ N) : ∑ e ∈ N, w e ≤ ∑ e ∈ A, w e := by
  classical
  have h1 : ∑ e ∈ A, w e = ∑ e ∈ A.filter (fun e => w e < 0), w e +
      ∑ e ∈ A.filter (fun e => ¬ w e < 0), w e := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h2 : 0 ≤ ∑ e ∈ A.filter (fun e => ¬ w e < 0), w e :=
    Finset.sum_nonneg (fun e he => by simp at he; linarith [he.2])
  have hsub : A.filter (fun e => w e < 0) ⊆ N := fun e he => by
    simp at he; exact hA e he.1 he.2
  have h3 : ∑ e ∈ N, w e ≤ ∑ e ∈ A.filter (fun e => w e < 0), w e := by
    rw [← Finset.sum_sdiff hsub]
    have : ∑ e ∈ N \ A.filter (fun e => w e < 0), w e ≤ 0 :=
      Finset.sum_nonpos (fun e he => (hN e (Finset.mem_sdiff.1 he).1).le)
    linarith
  linarith

theorem opt42 (s t : V) (w : E → ℝ) (D J O : Finset E)
    (hD : ∀ e, e ∈ D ↔ InD G s t e)
    (hJ : IsMaxWeightIndep (LinI (inc G) D) w J)
    (hO : ∀ e, e ∈ O ↔ e ∉ J ∧ (e ∈ D ∨ w e < 0)) :
    IsIdentifying (G.Xflow s t) O ∧
      ∀ S' : Finset E, IsIdentifying (G.Xflow s t) S' → ∑ e ∈ O, w e ≤ ∑ e ∈ S', w e := by
  classical
  have hJD : J ⊆ D := hJ.1.1
  have key : ∀ S' : Finset E, IsIdentifying (G.Xflow s t) S' → LinI (inc G) D (D \ S') := by
    intro S' hS'
    refine ⟨Finset.sdiff_subset, ?_⟩
    by_cases hst : Reach G s t
    · have hc := (main G s t ((path_iff_reach G s t).2 hst) S').1 hS'
      have hset : ((D \ S' : Finset E) : Set E) = G.arcsOnPathOrCycle s t \ (S' : Set E) := by
        ext e
        simp only [Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe, hD, InD, hst, true_and]
        rw [show e ∈ G.arcsOnPathOrCycle s t ↔ _ from mem_E'_iff G s t e]
      rw [← forest_iff, hset]; exact hc
    · have : D \ S' = ∅ := by
        ext e; simp [hD, InD, hst]
      rw [this]; simp
  refine ⟨?_, fun S' hS' => ?_⟩
  · by_cases hst : Reach G s t
    · rw [main G s t ((path_iff_reach G s t).2 hst) O]
      have hset : G.arcsOnPathOrCycle s t \ (O : Set E) = (J : Set E) := by
        ext e
        simp only [Set.mem_diff, Finset.mem_coe, hO]
        rw [show e ∈ G.arcsOnPathOrCycle s t ↔ _ from mem_E'_iff G s t e]
        constructor
        · rintro ⟨h1, h2⟩
          by_contra hJe
          exact h2 ⟨hJe, Or.inl ((hD e).2 ⟨hst, h1⟩)⟩
        · intro hJe
          exact ⟨((hD e).1 (hJD hJe)).2, fun h => h.1 hJe⟩
      rw [hset, forest_iff]; exact hJ.1.2
    · intro x hx; exact absurd hx (xflow_empty G hst x)
  · have hle := hJ.2 _ (key S' hS')
    unfold weight at hle
    set N := Finset.univ.filter (fun e => e ∉ D ∧ w e < 0) with hN
    have hOe : O = (D \ J) ∪ N := by
      ext e
      rw [hO, Finset.mem_union, Finset.mem_sdiff, hN, Finset.mem_filter]
      by_cases heD : e ∈ D
      · simp [heD]
      · have : e ∉ J := fun h => heD (hJD h)
        simp [heD, this]
    have hdisj : Disjoint (D \ J) N := by
      rw [Finset.disjoint_left]; intro e he hn
      rw [hN, Finset.mem_filter] at hn
      exact hn.2.1 (Finset.mem_sdiff.1 he).1
    have s1 : ∑ e ∈ O, w e = ∑ e ∈ D, w e - ∑ e ∈ J, w e + ∑ e ∈ N, w e := by
      rw [hOe, Finset.sum_union hdisj]
      have := Finset.sum_sdiff (f := w) hJD
      linarith
    have s2 : ∑ e ∈ S', w e = ∑ e ∈ S' ∩ D, w e + ∑ e ∈ S' \ D, w e := by
      rw [← Finset.sum_union (Finset.disjoint_left.2 (fun e h1 h2 =>
        (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2))]
      congr 1; ext e; by_cases h : e ∈ D <;> simp [h]
    have s3 : ∑ e ∈ D, w e = ∑ e ∈ D \ S', w e + ∑ e ∈ S' ∩ D, w e := by
      rw [← Finset.sum_union (Finset.disjoint_left.2 (fun e h1 h2 =>
        (Finset.mem_sdiff.1 h1).2 (Finset.mem_inter.1 h2).1))]
      congr 1; ext e; by_cases h : e ∈ S' <;> simp [h]
    have s4 : ∑ e ∈ N, w e ≤ ∑ e ∈ S' \ D, w e :=
      sum_neg_le w (S' \ D) N (fun e he => by rw [hN, Finset.mem_filter] at he; exact he.2.2)
        (fun e he hw => by
          rw [hN, Finset.mem_filter]; exact ⟨Finset.mem_univ _, (Finset.mem_sdiff.1 he).2, hw⟩)
    linarith

end IC42

end

-- ===== Solutions/IC42R.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Corollary 4.2: the relaxation invariant of the reachability matrix (abstract) -/

namespace IC42
open IdentifyControl IC46 IC41

variable {n m : ℕ} (G : Digraph (Fin n) (Fin m))

/-- matrix invariant after `r` rounds -/
structure RI (r : ℕ) (M : ℕ → ℕ → ℕ) : Prop where
  b01 : ∀ a b : Fin n, M a b = 0 ∨ M a b = 1
  snd : ∀ a b : Fin n, M a b = 1 → Reach G a b
  cmp : ∀ a b : Fin n, ∀ l, IsWalk G a b l → l.length ≤ r → M a b = 1

/-- during round `r + 1`, after the arcs `< k` -/
structure AI (r k : ℕ) (M : ℕ → ℕ → ℕ) : Prop where
  ri : RI G r M
  arc : ∀ e : Fin m, e.val < k → ∀ a : Fin n, ∀ l, IsWalk G a (G.tail e) l → l.length ≤ r →
    M a (G.head e) = 1

/-- relaxation along arc `e` -/
def relax (e : Fin m) (M : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ :=
  fun a b => if b = (G.head e).val ∧ M a (G.tail e).val = 1 then 1 else M a b

end IC42

namespace IC42
open IdentifyControl IC46 IC41
variable {n m : ℕ} (G : Digraph (Fin n) (Fin m))

end IC42

end

-- ===== Solutions/IC42V5.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2: one row and one arc of the relaxation -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P

variable {n m A sv tv : ℕ} {tl hd : ℕ → ℕ} {w : ℕ → ℝ}

end IC42P

end

-- ===== Solutions/IC42V6.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2: the relaxation rounds compute reachability -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P IC42 IC46

variable {n m A sv tv : ℕ} {tl hd : ℕ → ℕ} {w : ℕ → ℝ}

end IC42P

end

-- ===== Solutions/IC42V7.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2: the flags of `D` -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P IC42 IC46

variable {n m A sv tv : ℕ} {tl hd : ℕ → ℕ} {w : ℕ → ℝ}

/-- the flag computed for one arc -/
def dfl (f c a b : ℕ) : ℕ := if 0 < f then (if 0 < c then 1 else if 0 < a then (if 0 < b then 1 else 0) else 0) else 0

/-- the state during the `D` phase -/
structure DS (u sR : Mem) (k : ℕ) (v : Mem) : Prop where
  n27 : v.N 27 = k
  n37 : v.N 37 = RMBa m A + sv * n
  n38 : v.N 38 = rmv n m A sR sv tv
  fr : FrM (DBa n m A) (JBa n m A) sR v
  fl : ∀ e < k, v.N (DBa n m A + e) = dfl (rmv n m A sR sv tv) (rmv n m A sR (hd e) (tl e))
    (rmv n m A sR sv (tl e)) (rmv n m A sR (hd e) tv)

end IC42P

end

-- ===== Solutions/IC33V2.lean =====
section

set_option autoImplicit false

namespace IC33P
open IdentifyControl ICRAM Code IC61P Matrix

def vec (m : ℕ) (s : Mem) (a : ℕ) : Fin m → ℝ := fun t => s.R (a + t.val)

variable {m : ℕ}

lemma sum_range_dot (f g : ℕ → ℝ) :
    ∑ t ∈ Finset.range m, f t * g t = (fun t : Fin m => f t) ⬝ᵥ (fun t : Fin m => g t) := by
  simp only [dotProduct]
  exact (Fin.sum_univ_eq_sum_range (fun t => f t * g t) m).symm

theorem dot_spec (O : Oracle) (s : Mem) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1) (h4 : s.N 4 = m)
    (A B : ℕ) (h21 : s.N 21 = A) (h22 : s.N 22 = B) (hA : 8 ≤ A) (hB : 8 ≤ B) :
    ∃ s' t, Exec O 2 3 dotC s s' t ∧ s'.R 2 = vec m s A ⬝ᵥ vec m s B ∧
      (∀ y, y ≠ 2 → y ≠ 6 → y ≠ 7 → s'.R y = s.R y) ∧
      (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → s'.N x = s.N x) ∧ t ≤ m * 9 + 4 := by
  have e0 := exec_block O 2 3 [.rconst 2 0, .nconst 18 0] (by simp [Plain]) s
  set s0 := runB O [.rconst 2 0, .nconst 18 0] s with hs0
  have hN0 : ∀ x, x ≠ 18 → s0.N x = s.N x := fun x hx => by
    simp [hs0, runB, eff, Function.update_apply, hx]
  have hR0 : ∀ y, y ≠ 2 → s0.R y = s.R y := fun y hy => by
    simp [hs0, runB, eff, Function.update_apply, hy]
  let Inv : ℕ → Mem → Prop := fun j u => u.N 18 = j ∧
    u.R 2 = ∑ t ∈ Finset.range j, s.R (A + t) * s.R (B + t) ∧
    (∀ y, y ≠ 2 → y ≠ 6 → y ≠ 7 → u.R y = s.R y) ∧ (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → u.N x = s.N x)
  have hI0 : Inv 0 s0 := ⟨by simp [hs0, runB, eff], by simp [hs0, runB, eff],
    fun y a _ _ => hR0 y a, fun x a _ _ => hN0 x a⟩
  obtain ⟨s1, t1, e1, ⟨_, hR2, hRf, hNf⟩, ht1⟩ := for_rule O 2 3 18 4
    (block [.nadd 19 21 18, .nadd 20 22 18, .rload 6 19, .rload 7 20, .rmul 6 6 7, .radd 2 2 6,
      .nadd 18 18 3]) 0 m 7 Inv
    (fun j u h => by rw [h.2.2.2 2 (by omega) (by omega) (by omega), h.2.2.2 3 (by omega) (by omega)
      (by omega), h2, h3]; omega)
    (fun j u h => by rw [h.1]; simp)
    (fun j u h => by rw [h.2.2.2 4 (by omega) (by omega) (by omega), h4]; simp)
    (fun j u hj ⟨h18, hacc, hRu, hNu⟩ => by
      have ex := exec_block O 2 3 [.nadd 19 21 18, .nadd 20 22 18, .rload 6 19, .rload 7 20,
        .rmul 6 6 7, .radd 2 2 6, .nadd 18 18 3] (by simp [Plain]) u
      have u21 : u.N 21 = A := by rw [hNu 21 (by omega) (by omega) (by omega), h21]
      have u22 : u.N 22 = B := by rw [hNu 22 (by omega) (by omega) (by omega), h22]
      have u3 : u.N 3 = 1 := by rw [hNu 3 (by omega) (by omega) (by omega), h3]
      have uA : u.R (A + j) = s.R (A + j) := hRu _ (by omega) (by omega) (by omega)
      have uB : u.R (B + j) = s.R (B + j) := hRu _ (by omega) (by omega) (by omega)
      have q1 : A + j ≠ 6 := by omega
      have q2 : B + j ≠ 6 := by omega
      refine ⟨_, _, ex, ⟨?_, ?_, fun y a b c => ?_, fun x a b c => ?_⟩, by simp⟩
      · simp [runB, eff, Function.update_apply, h18, u3]
      · simp [runB, eff, Function.update_apply, h18, u21, u22, q1, q2, uA, uB, hacc,
          Finset.sum_range_succ]
      · simp [runB, eff, Function.update_apply, a, b, c, hRu y a b c]
      · simp [runB, eff, Function.update_apply, a, b, c, hNu x a b c]) 0 s0 (by omega) hI0
  refine ⟨s1, _, exec_seqs2 e0 e1, ?_, hRf, hNf, by simp at ht1 ⊢; omega⟩
  rw [hR2, sum_range_dot]; rfl

theorem axpy_spec (O : Oracle) (s : Mem) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1) (h4 : s.N 4 = m)
    (A B : ℕ) (h21 : s.N 21 = A) (h22 : s.N 22 = B) (hA : 8 ≤ A) (hB : 8 ≤ B)
    (hd : A + m ≤ B ∨ B + m ≤ A) :
    ∃ s' t, Exec O 2 3 axpyC s s' t ∧
      (∀ t < m, s'.R (A + t) = s.R (A + t) - s.R 5 * s.R (B + t)) ∧
      (∀ y, y ≠ 6 → y ≠ 7 → (y < A ∨ A + m ≤ y) → s'.R y = s.R y) ∧
      (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → s'.N x = s.N x) ∧ t ≤ m * 10 + 3 := by
  have e0 := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 18 0) s trivial
  set s0 := eff O (.nconst 18 0) s with hs0
  have hN0 : ∀ x, x ≠ 18 → s0.N x = s.N x := fun x hx => by
    simp [hs0, eff, Function.update_apply, hx]
  let Inv : ℕ → Mem → Prop := fun j u => u.N 18 = j ∧
    (∀ t < j, u.R (A + t) = s.R (A + t) - s.R 5 * s.R (B + t)) ∧
    (∀ y, y ≠ 6 → y ≠ 7 → (y < A ∨ A + j ≤ y) → u.R y = s.R y) ∧
    (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → u.N x = s.N x)
  have hI0 : Inv 0 s0 := ⟨by simp [hs0, eff], fun t ht => absurd ht (by omega),
    fun y _ _ _ => by simp [hs0, eff], fun x a _ _ => hN0 x a⟩
  obtain ⟨s1, t1, e1, ⟨_, hv, hRf, hNf⟩, ht1⟩ := for_rule O 2 3 18 4
    (block [.nadd 19 21 18, .nadd 20 22 18, .rload 6 19, .rload 7 20, .rmul 7 5 7,
      .rsub 6 6 7, .rstore 19 6, .nadd 18 18 3]) 0 m 8 Inv
    (fun j u h => by rw [h.2.2.2 2 (by omega) (by omega) (by omega), h.2.2.2 3 (by omega) (by omega)
      (by omega), h2, h3]; omega)
    (fun j u h => by rw [h.1]; simp)
    (fun j u h => by rw [h.2.2.2 4 (by omega) (by omega) (by omega), h4]; simp)
    (fun j u hj ⟨h18, hdone, hRu, hNu⟩ => by
      have ex := exec_block O 2 3 [.nadd 19 21 18, .nadd 20 22 18, .rload 6 19, .rload 7 20,
        .rmul 7 5 7, .rsub 6 6 7, .rstore 19 6, .nadd 18 18 3] (by simp [Plain]) u
      have u21 : u.N 21 = A := by rw [hNu 21 (by omega) (by omega) (by omega), h21]
      have u22 : u.N 22 = B := by rw [hNu 22 (by omega) (by omega) (by omega), h22]
      have u3 : u.N 3 = 1 := by rw [hNu 3 (by omega) (by omega) (by omega), h3]
      have uA : u.R (A + j) = s.R (A + j) := hRu _ (by omega) (by omega) (Or.inr (by omega))
      have uB : u.R (B + j) = s.R (B + j) := hRu _ (by omega) (by omega) (by omega)
      have u5 : u.R 5 = s.R 5 := hRu _ (by omega) (by omega) (Or.inl (by omega))
      have q1 : A + j ≠ 6 := by omega
      have q2 : B + j ≠ 6 := by omega
      have q3 : B + j ≠ 7 := by omega
      have q4 : A + j ≠ 7 := by omega
      have q5 : (5 : ℕ) ≠ 7 := by omega
      refine ⟨_, _, ex, ⟨?_, fun t ht => ?_, fun y a b c => ?_, fun x a b c => ?_⟩, by simp⟩
      · simp [runB, eff, Function.update_apply, h18, u3]
      · rcases Nat.lt_or_ge t j with htj | htj
        · have : A + t ≠ A + j := by omega
          have htj' : t ≠ j := by omega
          have q6 : A + t ≠ 6 := by omega
          have q7 : A + t ≠ 7 := by omega
          simp [runB, eff, Function.update_apply, h18, u21, this, Ne.symm this, q1, q4, q6, q7, hdone t htj, htj']
        · have : t = j := by omega
          subst this
          simp [runB, eff, Function.update_apply, h18, u21, u22, q1, q2, q3, uA, uB, u5]
      · have hy : y ≠ A + j := by omega
        simp [runB, eff, Function.update_apply, a, b, h18, u21, hy, Ne.symm hy]
        exact hRu y a b (by omega)
      · simp [runB, eff, Function.update_apply, a, b, c, hNu x a b c]) 0 s0 (by omega) hI0
  exact ⟨s1, _, exec_seqs2 e0 e1, hv, hRf, hNf, by simp at ht1 ⊢; omega⟩


theorem zero_spec (O : Oracle) (s : Mem) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1) (h4 : s.N 4 = m)
    (hr0 : s.R 0 = 0) (A : ℕ) (h21 : s.N 21 = A) (hA : 8 ≤ A) :
    ∃ s' t, Exec O 2 3 zeroC s s' t ∧ (∀ t < m, s'.R (A + t) = 0) ∧
      (∀ y, (y < A ∨ A + m ≤ y) → s'.R y = s.R y) ∧
      (∀ x, x ≠ 18 → x ≠ 19 → s'.N x = s.N x) ∧ t ≤ m * 5 + 3 := by
  have e0 := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 18 0) s trivial
  set s0 := eff O (.nconst 18 0) s with hs0
  have hN0 : ∀ x, x ≠ 18 → s0.N x = s.N x := fun x hx => by
    simp [hs0, eff, Function.update_apply, hx]
  let Inv : ℕ → Mem → Prop := fun j u => u.N 18 = j ∧ (∀ t < j, u.R (A + t) = 0) ∧
    (∀ y, (y < A ∨ A + j ≤ y) → u.R y = s.R y) ∧ (∀ x, x ≠ 18 → x ≠ 19 → u.N x = s.N x)
  have hI0 : Inv 0 s0 := ⟨by simp [hs0, eff], fun t ht => absurd ht (by omega),
    fun y _ => by simp [hs0, eff], fun x a _ => hN0 x a⟩
  obtain ⟨s1, t1, e1, ⟨_, hv, hRf, hNf⟩, ht1⟩ := for_rule O 2 3 18 4
    (block [.nadd 19 21 18, .rstore 19 0, .nadd 18 18 3]) 0 m 3 Inv
    (fun j u h => by rw [h.2.2.2 2 (by omega) (by omega), h.2.2.2 3 (by omega) (by omega), h2, h3]; omega)
    (fun j u h => by rw [h.1]; simp)
    (fun j u h => by rw [h.2.2.2 4 (by omega) (by omega), h4]; simp)
    (fun j u hj ⟨h18, hdone, hRu, hNu⟩ => by
      have ex := exec_block O 2 3 [.nadd 19 21 18, .rstore 19 0, .nadd 18 18 3] (by simp [Plain]) u
      have u21 : u.N 21 = A := by rw [hNu 21 (by omega) (by omega), h21]
      have u3 : u.N 3 = 1 := by rw [hNu 3 (by omega) (by omega), h3]
      have u0 : u.R 0 = 0 := by rw [hRu 0 (Or.inl (by omega)), hr0]
      refine ⟨_, _, ex, ⟨?_, fun t ht => ?_, fun y a => ?_, fun x a b => ?_⟩, by simp⟩
      · simp [runB, eff, Function.update_apply, h18, u3]
      · rcases Nat.lt_or_ge t j with htj | htj
        · have htj' : t ≠ j := by omega
          simp [runB, eff, Function.update_apply, h18, u21, htj', hdone t htj]
        · have : t = j := by omega
          subst this
          simp [runB, eff, Function.update_apply, h18, u21, u0]
      · have hy : y ≠ A + j := by omega
        simp [runB, eff, Function.update_apply, h18, u21, hy]
        exact hRu y (by omega)
      · simp [runB, eff, Function.update_apply, a, b, hNu x a b]) 0 s0 (by omega) hI0
  exact ⟨s1, _, exec_seqs2 e0 e1, hv, hRf, hNf, by simp at ht1 ⊢; omega⟩

theorem copy_spec (O : Oracle) (s : Mem) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1) (h4 : s.N 4 = m)
    (A B : ℕ) (h21 : s.N 21 = A) (h22 : s.N 22 = B) (hA : 8 ≤ A) (hB : 8 ≤ B)
    (hd : A + m ≤ B ∨ B + m ≤ A) :
    ∃ s' t, Exec O 2 3 copyC s s' t ∧ (∀ t < m, s'.R (A + t) = s.R (B + t)) ∧
      (∀ y, y ≠ 6 → (y < A ∨ A + m ≤ y) → s'.R y = s.R y) ∧
      (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → s'.N x = s.N x) ∧ t ≤ m * 7 + 3 := by
  have e0 := Exec.ins (O := O) (a := 2) (b := 3) (.nconst 18 0) s trivial
  set s0 := eff O (.nconst 18 0) s with hs0
  have hN0 : ∀ x, x ≠ 18 → s0.N x = s.N x := fun x hx => by
    simp [hs0, eff, Function.update_apply, hx]
  let Inv : ℕ → Mem → Prop := fun j u => u.N 18 = j ∧ (∀ t < j, u.R (A + t) = s.R (B + t)) ∧
    (∀ y, y ≠ 6 → (y < A ∨ A + j ≤ y) → u.R y = s.R y) ∧
    (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → u.N x = s.N x)
  have hI0 : Inv 0 s0 := ⟨by simp [hs0, eff], fun t ht => absurd ht (by omega),
    fun y _ _ => by simp [hs0, eff], fun x a _ _ => hN0 x a⟩
  obtain ⟨s1, t1, e1, ⟨_, hv, hRf, hNf⟩, ht1⟩ := for_rule O 2 3 18 4
    (block [.nadd 19 21 18, .nadd 20 22 18, .rload 6 20, .rstore 19 6, .nadd 18 18 3]) 0 m 5 Inv
    (fun j u h => by rw [h.2.2.2 2 (by omega) (by omega) (by omega), h.2.2.2 3 (by omega) (by omega)
      (by omega), h2, h3]; omega)
    (fun j u h => by rw [h.1]; simp)
    (fun j u h => by rw [h.2.2.2 4 (by omega) (by omega) (by omega), h4]; simp)
    (fun j u hj ⟨h18, hdone, hRu, hNu⟩ => by
      have ex := exec_block O 2 3 [.nadd 19 21 18, .nadd 20 22 18, .rload 6 20, .rstore 19 6,
        .nadd 18 18 3] (by simp [Plain]) u
      have u21 : u.N 21 = A := by rw [hNu 21 (by omega) (by omega) (by omega), h21]
      have u22 : u.N 22 = B := by rw [hNu 22 (by omega) (by omega) (by omega), h22]
      have u3 : u.N 3 = 1 := by rw [hNu 3 (by omega) (by omega) (by omega), h3]
      have uB : u.R (B + j) = s.R (B + j) := hRu _ (by omega) (by omega)
      refine ⟨_, _, ex, ⟨?_, fun t ht => ?_, fun y a b => ?_, fun x a b c => ?_⟩, by simp⟩
      · simp [runB, eff, Function.update_apply, h18, u3]
      · rcases Nat.lt_or_ge t j with htj | htj
        · have htj' : t ≠ j := by omega
          have q6 : A + t ≠ 6 := by omega
          simp [runB, eff, Function.update_apply, h18, u21, htj', q6, hdone t htj]
        · have : t = j := by omega
          subst this
          have q6 : A + t ≠ 6 := by omega
          simp [runB, eff, Function.update_apply, h18, u21, u22, uB, q6]
      · have hy : y ≠ A + j := by omega
        simp [runB, eff, Function.update_apply, a, h18, u21, hy]
        exact hRu y a (by omega)
      · simp [runB, eff, Function.update_apply, a, b, c, hNu x a b c]) 0 s0 (by omega) hI0
  exact ⟨s1, _, exec_seqs2 e0 e1, hv, hRf, hNf, by simp at ht1 ⊢; omega⟩

theorem test_spec (O : Oracle) (s : Mem) (h2 : s.N 2 = 0) (h3 : s.N 3 = 1) (h4 : s.N 4 = m)
    (hr0 : s.R 0 = 0) (A : ℕ) (h9 : s.N 9 = A) (hA : 8 ≤ A) :
    ∃ s' t, Exec O 2 3 testC s s' t ∧ (s'.N 23 = 0 ∨ s'.N 23 = 1) ∧
      (s'.N 23 = 0 ↔ vec m s A = 0) ∧ (∀ y, y ≠ 6 → s'.R y = s.R y) ∧
      (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 23 → s'.N x = s.N x) ∧ t ≤ m * 10 + 4 := by
  have e0 := exec_block O 2 3 [.nconst 23 0, .nconst 18 0] (by simp [Plain]) s
  set s0 := runB O [.nconst 23 0, .nconst 18 0] s with hs0
  have hN0 : ∀ x, x ≠ 18 → x ≠ 23 → s0.N x = s.N x := fun x a b => by
    simp [hs0, runB, eff, Function.update_apply, a, b]
  let Inv : ℕ → Mem → Prop := fun j u => u.N 18 = j ∧ (u.N 23 = 0 ∨ u.N 23 = 1) ∧
    (u.N 23 = 0 ↔ ∀ t < j, s.R (A + t) = 0) ∧ (∀ y, y ≠ 6 → u.R y = s.R y) ∧
    (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 23 → u.N x = s.N x)
  have hI0 : Inv 0 s0 := ⟨by simp [hs0, runB, eff], Or.inl (by simp [hs0, runB, eff]),
    by simp [hs0, runB, eff], fun y _ => by simp [hs0, runB, eff], fun x a _ b => hN0 x a b⟩
  obtain ⟨s1, t1, e1, ⟨_, h01, hiff, hRf, hNf⟩, ht1⟩ := for_rule O 2 3 18 4
    (seqs [block [.nadd 19 9 18, .rload 6 19], iteR 6 0 (nc 23 1) (iteR 0 6 (nc 23 1) skip),
      na 18 18 3]) 0 m 8 Inv
    (fun j u h => by rw [h.2.2.2.2 2 (by omega) (by omega) (by omega),
      h.2.2.2.2 3 (by omega) (by omega) (by omega), h2, h3]; omega)
    (fun j u h => by rw [h.1]; simp)
    (fun j u h => by rw [h.2.2.2.2 4 (by omega) (by omega) (by omega), h4]; simp)
    (fun j u hj ⟨h18, h01, hiff, hRu, hNu⟩ => by
      have ea := exec_block O 2 3 [.nadd 19 9 18, .rload 6 19] (by simp [Plain]) u
      set ua := runB O [.nadd 19 9 18, .rload 6 19] u with hua
      have u9 : u.N 9 = A := by rw [hNu 9 (by omega) (by omega) (by omega), h9]
      have q : A + j ≠ 6 := by omega
      have ha6 : ua.R 6 = s.R (A + j) := by
        simp [hua, runB, eff, Function.update_apply, u9, h18]; exact hRu _ q
      have ha0 : ua.R 0 = 0 := by simp [hua, runB, eff]; rw [hRu 0 (by omega), hr0]
      have haN : ∀ x, x ≠ 19 → ua.N x = u.N x := fun x hx => by
        simp [hua, runB, eff, Function.update_apply, hx]
      have haR : ∀ y, y ≠ 6 → ua.R y = u.R y := fun y hy => by
        simp [hua, runB, eff, Function.update_apply, hy]
      have hz : ua.N 2 < ua.N 3 := by
        rw [haN 2 (by omega), haN 3 (by omega), hNu 2 (by omega) (by omega) (by omega),
          hNu 3 (by omega) (by omega) (by omega), h2, h3]; omega
      -- the conditional
      have step : ∃ ub tb, Exec O 2 3 (iteR 6 0 (nc 23 1) (iteR 0 6 (nc 23 1) skip)) ua ub tb ∧
          (∀ x, x ≠ 23 → ub.N x = ua.N x) ∧ ub.R = ua.R ∧
          (ub.N 23 = 0 ∨ ub.N 23 = 1) ∧ (ub.N 23 = 0 ↔ ∀ t < j + 1, s.R (A + t) = 0) ∧ tb ≤ 5 := by
        have hset : ∀ x, x ≠ 23 → (eff O (.nconst 23 1) ua).N x = ua.N x := fun x hx => by
          simp [eff, Function.update_apply, hx]
        have hz' : (eff O (.nconst 23 1) ua).N 2 < (eff O (.nconst 23 1) ua).N 3 := by
          rw [hset 2 (by omega), hset 3 (by omega)]; exact hz
        have h23a : ua.N 23 = u.N 23 := haN 23 (by omega)
        by_cases c1 : s.R (A + j) < 0
        · refine ⟨_, _, Exec.iteR_t _ _ _ _ _ _ _ (by rw [ha6, ha0]; exact c1)
            (Exec.ins _ ua trivial), hset, by simp [eff], Or.inr (by simp [eff]), ?_, by omega⟩
          simp only [eff, Function.update_self]
          exact ⟨fun h => absurd h (by omega), fun h => absurd (h j (by omega)) (ne_of_lt c1)⟩
        by_cases c2 : 0 < s.R (A + j)
        · refine ⟨_, _, Exec.iteR_f _ _ _ _ _ _ _ (by rw [ha6, ha0]; exact c1)
            (Exec.iteR_t _ _ _ _ _ _ _ (by rw [ha6, ha0]; exact c2) (Exec.ins _ ua trivial)) hz',
            hset, by simp [eff], Or.inr (by simp [eff]), ?_, by omega⟩
          simp only [eff, Function.update_self]
          exact ⟨fun h => absurd h (by omega), fun h => absurd (h j (by omega)) (ne_of_gt c2)⟩
        · have h0 : s.R (A + j) = 0 := by linarith [not_lt.1 c1, not_lt.1 c2]
          refine ⟨ua, _, Exec.iteR_f _ _ _ _ _ _ _ (by rw [ha6, ha0]; exact c1)
            (Exec.iteR_f _ _ _ _ _ _ _ (by rw [ha6, ha0]; exact c2) (Exec.skip ua) hz) hz,
            fun _ _ => rfl, rfl, by rw [h23a]; exact h01, ?_, by omega⟩
          rw [h23a, hiff]
          constructor
          · intro h t ht
            rcases Nat.lt_or_ge t j with htj | htj
            · exact h t htj
            · have : t = j := by omega
              rw [this]; exact h0
          · intro h t ht; exact h t (by omega)
      obtain ⟨ub, tb, eb, hbN, hbR, hb01, hbiff, htb⟩ := step
      have ec := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 18 18 3) ub trivial
      have hcN : ∀ x, x ≠ 18 → (eff O (.nadd 18 18 3) ub).N x = ub.N x := fun x hx => by
        simp [eff, Function.update_apply, hx]
      refine ⟨_, _, exec_seqs3 ea eb ec, ⟨?_, by rw [hcN 23 (by omega)]; exact hb01,
        by rw [hcN 23 (by omega)]; exact hbiff, fun y hy => ?_, fun x a b c => ?_⟩, by simp; omega⟩
      · simp [eff, hbN 18 (by omega), haN 18 (by omega), h18, hbN 3 (by omega), haN 3 (by omega),
          hNu 3 (by omega) (by omega) (by omega), h3]
      · simp only [eff]; rw [hbR, haR y hy, hRu y hy]
      · by_cases hx : x = 23
        · omega
        · rw [hcN x a, hbN x hx, haN x b, hNu x a b c]) 0 s0 (by omega) hI0
  refine ⟨s1, _, exec_seqs2 e0 e1, h01, ?_, hRf, hNf, by simp at ht1 ⊢; omega⟩
  rw [hiff]
  constructor
  · intro h; funext t; exact h t.1 t.2
  · intro h t ht; have := congrFun h ⟨t, ht⟩; simpa [vec] using this

end IC33P

end

-- ===== Solutions/IC33G.lean =====
section

set_option autoImplicit false

namespace IC33
open Matrix

variable {m : ℕ}

def OrthoNZ (U : ℕ → Fin m → ℝ) (r : ℕ) : Prop :=
  (∀ i < r, U i ≠ 0) ∧ ∀ i < r, ∀ j < r, i ≠ j → U i ⬝ᵥ U j = 0

def spanU (U : ℕ → Fin m → ℝ) (r : ℕ) : Submodule ℝ (Fin m → ℝ) :=
  Submodule.span ℝ (U '' {i | i < r})

noncomputable def res (U : ℕ → Fin m → ℝ) (v : Fin m → ℝ) : ℕ → Fin m → ℝ
  | 0 => v
  | j + 1 => res U v j - ((res U v j ⬝ᵥ U j) / (U j ⬝ᵥ U j)) • U j

lemma spanU_mono (U : ℕ → Fin m → ℝ) {a b : ℕ} (h : a ≤ b) : spanU U a ≤ spanU U b :=
  Submodule.span_mono (Set.image_mono (fun i (hi : i < a) => (lt_of_lt_of_le hi h : i < b)))

lemma mem_spanU (U : ℕ → Fin m → ℝ) {i r : ℕ} (h : i < r) : U i ∈ spanU U r :=
  Submodule.subset_span ⟨i, h, rfl⟩

lemma res_props (U : ℕ → Fin m → ℝ) (r : ℕ) (hU : OrthoNZ U r) (v : Fin m → ℝ) :
    ∀ j ≤ r, (∀ i < j, res U v j ⬝ᵥ U i = 0) ∧ v - res U v j ∈ spanU U j := by
  intro j
  induction j with
  | zero => intro _; exact ⟨fun i hi => absurd hi (by omega), by simp [res]⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hnz : U j ⬝ᵥ U j ≠ 0 := fun h => hU.1 j (by omega) (dotProduct_self_eq_zero.1 h)
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [res, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      rcases Nat.lt_or_ge i j with hij | hij
      · rw [h1 i hij, hU.2 j (by omega) i (by omega) (by omega)]; simp
      · have : i = j := by omega
        subst this
        field_simp
        ring
    · have : v - res U v (j + 1) = (v - res U v j) + ((res U v j ⬝ᵥ U j) / (U j ⬝ᵥ U j)) • U j := by
        simp only [res]; abel
      rw [this]
      exact Submodule.add_mem _ (spanU_mono U (by omega) h2)
        (Submodule.smul_mem _ _ (mem_spanU U (by omega)))

lemma orth_span (U : ℕ → Fin m → ℝ) (r : ℕ) (x : Fin m → ℝ) (hx : ∀ i < r, x ⬝ᵥ U i = 0) :
    ∀ y ∈ spanU U r, x ⬝ᵥ y = 0 := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨i, hi, rfl⟩ := hy; exact hx i hi
  | zero => simp
  | add a b _ _ ha hb => rw [dotProduct_add, ha, hb]; simp
  | smul c a _ ha => rw [dotProduct_smul, ha]; simp

lemma res_zero_iff (U : ℕ → Fin m → ℝ) (r : ℕ) (hU : OrthoNZ U r) (v : Fin m → ℝ) :
    v ∈ spanU U r ↔ res U v r = 0 := by
  obtain ⟨h1, h2⟩ := res_props U r hU v r le_rfl
  constructor
  · intro hv
    have hm : res U v r ∈ spanU U r := by
      have := Submodule.sub_mem _ hv h2
      simpa using this
    exact dotProduct_self_eq_zero.1 (orth_span U r _ h1 _ hm)
  · intro h0
    rw [h0, sub_zero] at h2
    exact h2

/-- the family after appending `x` at slot `r` -/
def app (U : ℕ → Fin m → ℝ) (r : ℕ) (x : Fin m → ℝ) : ℕ → Fin m → ℝ :=
  fun i => if i = r then x else U i

lemma spanU_app (U : ℕ → Fin m → ℝ) (r : ℕ) (x : Fin m → ℝ) :
    spanU (app U r x) (r + 1) = spanU U r ⊔ Submodule.span ℝ {x} := by
  unfold spanU
  rw [← Submodule.span_union]
  congr 1
  ext y; constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i = r
    · right; simp [app, h]
    · left; exact ⟨i, by simp at hi ⊢; omega, by simp [app, h]⟩
  · rintro (⟨i, hi, rfl⟩ | h)
    · simp at hi
      exact ⟨i, by simp; omega, by simp [app, show i ≠ r by omega]⟩
    · rw [Set.mem_singleton_iff] at h
      exact ⟨r, by simp, by simp [app, h]⟩

lemma spanU_congr {U U' : ℕ → Fin m → ℝ} {r : ℕ} (h : ∀ i < r, U' i = U i) : spanU U' r = spanU U r := by
  unfold spanU; congr 1
  ext y; constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, (h i hi).symm⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, h i hi⟩

lemma ortho_congr {U U' : ℕ → Fin m → ℝ} {r : ℕ} (h : ∀ i < r, U' i = U i) (hU : OrthoNZ U r) :
    OrthoNZ U' r :=
  ⟨fun i hi => by rw [h i hi]; exact hU.1 i hi,
    fun i hi j hj hij => by rw [h i hi, h j hj]; exact hU.2 i hi j hj hij⟩

lemma res_congr {U U' : ℕ → Fin m → ℝ} (v : Fin m → ℝ) : ∀ r, (∀ i < r, U' i = U i) →
    res U' v r = res U v r := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro h
    simp only [res]
    rw [ih (fun i hi => h i (by omega)), h r (by omega)]

/-- one Gram–Schmidt step -/
lemma gs_step (U : ℕ → Fin m → ℝ) (r : ℕ) (hU : OrthoNZ U r) (v : Fin m → ℝ) :
    (res U v r = 0 → v ∈ spanU U r) ∧
    (res U v r ≠ 0 → OrthoNZ (app U r (res U v r)) (r + 1) ∧
      spanU (app U r (res U v r)) (r + 1) = spanU U r ⊔ Submodule.span ℝ {v}) := by
  obtain ⟨h1, h2⟩ := res_props U r hU v r le_rfl
  refine ⟨(res_zero_iff U r hU v).2, fun hne => ⟨⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩, ?_⟩⟩
  · by_cases h : i = r
    · simp [app, h, hne]
    · simp only [app, h, if_false]; exact hU.1 i (by omega)
  · simp only [app]
    by_cases hi' : i = r
    · have hj' : j ≠ r := by omega
      simp only [hi', hj', if_true, if_false]
      exact h1 j (by omega)
    · by_cases hj' : j = r
      · simp only [hi', hj', if_true, if_false]
        rw [dotProduct_comm]; exact h1 i (by omega)
      · simp only [hi', hj', if_false]; exact hU.2 i (by omega) j (by omega) hij
  · rw [spanU_app]
    apply le_antisymm
    · apply sup_le le_sup_left
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have hmem := Submodule.sub_mem _
        (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton v)) :
          v ∈ spanU U r ⊔ Submodule.span ℝ {v}) (Submodule.mem_sup_left h2)
      rwa [sub_sub_cancel] at hmem
    · apply sup_le le_sup_left
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have hmem := Submodule.add_mem _
        (Submodule.mem_sup_left h2 : v - res U v r ∈ spanU U r ⊔ Submodule.span ℝ {res U v r})
        (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
      rwa [sub_add_cancel] at hmem

end IC33

end

-- ===== Solutions/IC33V3.lean =====
section

set_option autoImplicit false

namespace IC33P
open IdentifyControl ICRAM Code IC61P Matrix IC33

section
variable (m k : ℕ)

abbrev Tn : ℕ := m + (k + 1) * m
abbrev Bb : ℕ := Tn m k + 16
abbrev UB : ℕ := Bb m k + Tn m k
abbrev RRa : ℕ := UB m k + (m + k) * m

end

variable {m k : ℕ} (w : Fin m → ℝ) (xs : Fin (k + 1) → Fin m → ℝ)

structure Lay (s : Mem) : Prop where
  z0 : s.N 2 = 0
  z1 : s.N 3 = 1
  hm : s.N 4 = m
  hk : s.N 5 = k
  b : s.N 6 = Bb m k
  ub : s.N 7 = UB m k
  ob : s.N 8 = 40 + m + m
  rr : s.N 9 = RRa m k
  x0 : s.N 12 = Bb m k + m
  jb : s.N 24 = 40
  pb : s.N 25 = 40 + m
  r0 : s.R 0 = 0
  r1 : s.R 1 = 1
  wt : ∀ e (h : e < m), s.R (Bb m k + e) = w ⟨e, h⟩
  xv : ∀ i (hi : i < k + 1) t (ht : t < m), s.R (Bb m k + m + i * m + t) = xs ⟨i, hi⟩ ⟨t, ht⟩

def LayN (x : ℕ) : Prop := (2 ≤ x ∧ x ≤ 9) ∨ x = 12 ∨ x = 24 ∨ x = 25

/-- the stored orthogonal vectors -/
def Uf (m k : ℕ) (s : Mem) : ℕ → Fin m → ℝ := fun j => vec m s (UB m k + j * m)

lemma exec_seqs7 {O : Oracle} {a b : ℕ} {c1 c2 c3 c4 c5 c6 c7 : Code} {s s1 s2 s3 s4 s5 s6 s7 : Mem}
    {t1 t2 t3 t4 t5 t6 t7 : ℕ} (h1 : Exec O a b c1 s s1 t1) (h2 : Exec O a b c2 s1 s2 t2)
    (h3 : Exec O a b c3 s2 s3 t3) (h4 : Exec O a b c4 s3 s4 t4) (h5 : Exec O a b c5 s4 s5 t5)
    (h6 : Exec O a b c6 s5 s6 t6) (h7 : Exec O a b c7 s6 s7 t7) :
    Exec O a b (seqs [c1, c2, c3, c4, c5, c6, c7]) s s7
      (t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + 0))))))) :=
  exec_seq' h1 (exec_seq' h2 (exec_seq' h3 (exec_seq' h4 (exec_seq' h5 (exec_seq' h6
    (exec_seq' h7 (Exec.skip _)))))))

def RFr (m k : ℕ) (s s' : Mem) : Prop :=
  ∀ y, (y ≤ 1 ∨ 8 ≤ y) → (y < RRa m k ∨ RRa m k + m ≤ y) → s'.R y = s.R y

end IC33P

end

-- ===== Solutions/IC42L.lean =====
section

set_option autoImplicit false

/-! # A Gram–Schmidt layer of generic dimension `d`

The vector primitives of the Corollary 3.3 program (`reduceC`, `testC`, `appendC`) with the
dimension `d` in cell 4, the orthogonal vectors at `UBa + j·d` (cell 7) and the residual at `RRa`
(cell 9): a copy of `IC33V3`/`IC33V4` with the layout of Corollary 3.3 replaced by `GLy`. -/

namespace IC42
open IdentifyControl ICRAM Code IC61P Matrix IC33 IC33P

variable {d UBa RRa K : ℕ}

structure GLy (d UBa RRa : ℕ) (s : Mem) : Prop where
  z0 : s.N 2 = 0
  z1 : s.N 3 = 1
  hm : s.N 4 = d
  ub : s.N 7 = UBa
  rr : s.N 9 = RRa
  r0 : s.R 0 = 0
  r1 : s.R 1 = 1

lemma gl_keep {s s' : Mem} (h : GLy d UBa RRa s)
    (hN : ∀ x, (x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 7 ∨ x = 9) → s'.N x = s.N x)
    (hR : ∀ y, y ≤ 1 → s'.R y = s.R y) : GLy d UBa RRa s' :=
  ⟨by rw [hN 2 (by omega), h.z0], by rw [hN 3 (by omega), h.z1], by rw [hN 4 (by omega), h.hm],
    by rw [hN 7 (by omega), h.ub], by rw [hN 9 (by omega), h.rr], by rw [hR 0 (by omega), h.r0],
    by rw [hR 1 (by omega), h.r1]⟩

/-- the stored orthogonal vectors -/
def GUf (d UBa : ℕ) (s : Mem) : ℕ → Fin d → ℝ := fun j => IC33P.vec d s (UBa + j * d)

def GRFr (d RRa : ℕ) (s s' : Mem) : Prop :=
  ∀ y, (y ≤ 1 ∨ 8 ≤ y) → (y < RRa ∨ RRa + d ≤ y) → s'.R y = s.R y

lemma gslot (hK : UBa + K * d ≤ RRa) {j : ℕ} (hj : j < K) : UBa + j * d + d ≤ RRa := by
  have := Nat.mul_le_mul_right d (show j + 1 ≤ K by omega); rw [Nat.add_mul, one_mul] at this
  omega

lemma guf_congr {s s' : Mem} (hK : UBa + K * d ≤ RRa) (n : ℕ) (hn : n ≤ K)
    (h : ∀ y, UBa ≤ y → y < RRa → s'.R y = s.R y) :
    ∀ j < n, GUf d UBa s' j = GUf d UBa s j := by
  intro j hj
  funext t
  simp only [GUf, IC33P.vec]
  have := gslot hK (show j < K by omega)
  have := t.2
  exact h _ (by omega) (by omega)

lemma gl_of_fr {s s' : Mem} (hUB : 8 ≤ UBa) (hK : UBa + K * d ≤ RRa) (h : GLy d UBa RRa s)
    (hR : GRFr d RRa s s')
    (hN : ∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → s'.N x = s.N x) :
    GLy d UBa RRa s' :=
  gl_keep h (fun x hx => hN x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega))
    (fun y hy => hR y (Or.inl hy) (Or.inl (by omega)))

theorem greduce_spec (hUB : 8 ≤ UBa) (hK : UBa + K * d ≤ RRa) (O : Oracle) (s : Mem) (hL : GLy d UBa RRa s) (cnt : ℕ) (h10 : s.N 10 = cnt)
    (hcnt : cnt ≤ K) :
    ∃ s' t, Exec O 2 3 reduceC s s' t ∧ GLy d UBa RRa s' ∧
      IC33P.vec d s' (RRa) = res (GUf d UBa s) (IC33P.vec d s (RRa)) cnt ∧ GRFr d RRa s s' ∧
      (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → s'.N x = s.N x) ∧
      t ≤ cnt * (d * 28 + 21) + 4 := by
  set R0 := RRa with hR0
  have e0 := exec_block O 2 3 [.nconst 16 0, .nadd 17 7 2] (by simp [Plain]) s
  set s0 := runB O [.nconst 16 0, .nadd 17 7 2] s with hs0
  have hN0 : ∀ x, x ≠ 16 → x ≠ 17 → s0.N x = s.N x := fun x a b => by
    simp [hs0, runB, eff, Function.update_apply, a, b]
  let Inv : ℕ → Mem → Prop := fun j u => u.N 16 = j ∧ u.N 17 = UBa + j * d ∧
    IC33P.vec d u R0 = res (GUf d UBa s) (IC33P.vec d s R0) j ∧ GRFr d RRa s u ∧
    (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → u.N x = s.N x)
  have hI0 : Inv 0 s0 := ⟨by simp [hs0, runB, eff], by simp [hs0, runB, eff, hL.ub, hL.z0],
    by funext t; simp [hs0, runB, eff, IC33P.vec, res], fun y _ _ => by simp [hs0, runB, eff],
    fun x a b _ _ _ _ _ => hN0 x a b⟩
  obtain ⟨s1, t1, e1, ⟨_, _, hv1, hR1, hN1⟩, ht1⟩ := for_rule O 2 3 16 10 redBody 0 cnt
    (d * 28 + 19) Inv
    (fun j u h => by rw [h.2.2.2.2 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), h.2.2.2.2 3 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), hL.z0, hL.z1]; omega)
    (fun j u h => by rw [h.1]; simp)
    (fun j u h => by rw [h.2.2.2.2 10 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), h10]; simp)
    (fun j u hj ⟨h16, h17, hvu, hRu, hNu⟩ => by
      have hLu : GLy d UBa RRa u := gl_of_fr hUB hK hL hRu hNu
      have hsl := gslot hK (show j < K by omega)
      set Uj := UBa + j * d with hUj
      have hUj8 : 8 ≤ Uj := by simp only [hUj]; omega
      have hR8 : 8 ≤ R0 := by simp only [hR0]; omega
      -- block 1
      have ea := exec_block O 2 3 [.nadd 21 9 2, .nadd 22 17 2] (by simp [Plain]) u
      set sa := runB O [.nadd 21 9 2, .nadd 22 17 2] u with hsa
      have aN : ∀ x, x ≠ 21 → x ≠ 22 → sa.N x = u.N x := fun x a b => by
        simp [hsa, runB, eff, Function.update_apply, a, b]
      have aR : sa.R = u.R := by simp [hsa, runB, eff]
      have a21 : sa.N 21 = R0 := by simp [hsa, runB, eff, hLu.rr, hLu.z0, hR0]
      have a22 : sa.N 22 = Uj := by simp [hsa, runB, eff, h17, hLu.z0]
      -- dot 1
      obtain ⟨sb, tb, eb, b2, bR, bN, htb⟩ := dot_spec O sa (by rw [aN 2 (by omega) (by omega), hLu.z0])
        (by rw [aN 3 (by omega) (by omega), hLu.z1]) (by rw [aN 4 (by omega) (by omega), hLu.hm])
        R0 Uj a21 a22 hR8 hUj8
      -- block 2
      have ec := exec_block O 2 3 [.radd 3 2 0, .nadd 21 17 2] (by simp [Plain]) sb
      set sc := runB O [.radd 3 2 0, .nadd 21 17 2] sb with hsc
      have cN : ∀ x, x ≠ 21 → sc.N x = sb.N x := fun x a => by
        simp [hsc, runB, eff, Function.update_apply, a]
      have cR : ∀ y, y ≠ 3 → sc.R y = sb.R y := fun y a => by
        simp [hsc, runB, eff, Function.update_apply, a]
      have c3 : sc.R 3 = sb.R 2 := by
        simp [hsc, runB, eff, bR 0 (by omega) (by omega) (by omega), aR, hLu.r0]
      have c21 : sc.N 21 = Uj := by
        simp [hsc, runB, eff, bN 17 (by omega) (by omega) (by omega), aN 17 (by omega) (by omega), h17,
          bN 2 (by omega) (by omega) (by omega), aN 2 (by omega) (by omega), hLu.z0]
      have c22 : sc.N 22 = Uj := by
        rw [cN 22 (by omega), bN 22 (by omega) (by omega) (by omega), a22]
      have cNu : ∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → sc.N x = u.N x := fun x a b c d f => by
        rw [cN x d, bN x a b c, aN x d f]
      -- dot 2
      obtain ⟨sd, td, ed, d2, dR, dN, htd⟩ := dot_spec O sc
        (by rw [cNu 2 (by omega) (by omega) (by omega) (by omega) (by omega), hLu.z0])
        (by rw [cNu 3 (by omega) (by omega) (by omega) (by omega) (by omega), hLu.z1])
        (by rw [cNu 4 (by omega) (by omega) (by omega) (by omega) (by omega), hLu.hm])
        Uj Uj c21 c22 hUj8 hUj8
      -- block 3
      have ee := exec_block O 2 3 [.rdiv 5 3 2, .nadd 21 9 2] (by simp [Plain]) sd
      set se := runB O [.rdiv 5 3 2, .nadd 21 9 2] sd with hse
      have eN : ∀ x, x ≠ 21 → se.N x = sd.N x := fun x a => by
        simp [hse, runB, eff, Function.update_apply, a]
      have eR : ∀ y, y ≠ 5 → se.R y = sd.R y := fun y a => by
        simp [hse, runB, eff, Function.update_apply, a]
      have e5 : se.R 5 = sd.R 3 / sd.R 2 := by simp [hse, runB, eff]
      have e21 : se.N 21 = R0 := by
        simp [hse, runB, eff, dN 9 (by omega) (by omega) (by omega), cNu 9 (by omega) (by omega)
          (by omega) (by omega) (by omega), hLu.rr, hR0, dN 2 (by omega) (by omega) (by omega),
          cNu 2 (by omega) (by omega) (by omega) (by omega) (by omega), hLu.z0]
      have e22 : se.N 22 = Uj := by rw [eN 22 (by omega), dN 22 (by omega) (by omega) (by omega), c22]
      have eNu : ∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → se.N x = u.N x := fun x a b c d f => by
        rw [eN x d, dN x a b c, cNu x a b c d f]
      -- axpy
      obtain ⟨sf, tf, ef, fv, fR, fN, htf⟩ := axpy_spec O se
        (by rw [eNu 2 (by omega) (by omega) (by omega) (by omega) (by omega), hLu.z0])
        (by rw [eNu 3 (by omega) (by omega) (by omega) (by omega) (by omega), hLu.z1])
        (by rw [eNu 4 (by omega) (by omega) (by omega) (by omega) (by omega), hLu.hm])
        R0 Uj e21 e22 hR8 hUj8 (Or.inr (by simp only [hR0]; omega))
      -- block 4
      have eg := exec_block O 2 3 [.nadd 16 16 3, .nadd 17 17 4] (by simp [Plain]) sf
      set sg := runB O [.nadd 16 16 3, .nadd 17 17 4] sf with hsg
      have gN : ∀ x, x ≠ 16 → x ≠ 17 → sg.N x = sf.N x := fun x a b => by
        simp [hsg, runB, eff, Function.update_apply, a, b]
      have gR : sg.R = sf.R := by simp [hsg, runB, eff]
      have fNu : ∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → sf.N x = u.N x :=
        fun x a b c d f => by rw [fN x a b c, eNu x a b c d f]
      -- real values in terms of u
      have hUu : ∀ t < d, se.R (Uj + t) = u.R (Uj + t) := fun t ht => by
        rw [eR _ (by omega), dR _ (by omega) (by omega) (by omega), cR _ (by omega),
          bR _ (by omega) (by omega) (by omega), aR]
      have hRRu : ∀ t < d, se.R (R0 + t) = u.R (R0 + t) := fun t ht => by
        rw [eR _ (by omega), dR _ (by omega) (by omega) (by omega), cR _ (by omega),
          bR _ (by omega) (by omega) (by omega), aR]
      have vU : IC33P.vec d u Uj = GUf d UBa s j := by
        funext t; simp only [IC33P.vec, Uf]
        exact hRu _ (by omega) (Or.inl (by have := t.2; omega))
      have hc : se.R 5 = (IC33P.vec d u R0 ⬝ᵥ IC33P.vec d u Uj) / (IC33P.vec d u Uj ⬝ᵥ IC33P.vec d u Uj) := by
        rw [e5, d2, dR 3 (by omega) (by omega) (by omega), c3, b2]
        have v1 : IC33P.vec d sa R0 = IC33P.vec d u R0 := by funext t; simp [IC33P.vec, aR]
        have v2 : IC33P.vec d sa Uj = IC33P.vec d u Uj := by funext t; simp [IC33P.vec, aR]
        have v3 : IC33P.vec d sc Uj = IC33P.vec d u Uj := by
          funext t; simp only [IC33P.vec]
          rw [cR _ (by omega), bR _ (by omega) (by omega) (by omega), aR]
        rw [v1, v2, v3]
      refine ⟨sg, _, exec_seqs7 ea eb ec ed ee ef eg, ⟨?_, ?_, ?_, fun y hy1 hy2 => ?_,
        fun x a b c d f g h => ?_⟩, ?_⟩
      · simp [hsg, runB, eff, fNu 16 (by omega) (by omega) (by omega) (by omega) (by omega), h16,
          fNu 3 (by omega) (by omega) (by omega) (by omega) (by omega), hLu.z1]
      · simp [hsg, runB, eff, Function.update_apply,
          fNu 17 (by omega) (by omega) (by omega) (by omega) (by omega), h17,
          fNu 4 (by omega) (by omega) (by omega) (by omega) (by omega), hLu.hm, hUj]; ring
      · funext t
        simp only [IC33P.vec, gR]
        rw [fv t t.2, hRRu t t.2, hUu t t.2, hc]
        have q1 : u.R (R0 + t) = IC33P.vec d u R0 t := rfl
        have q2 : u.R (Uj + t) = IC33P.vec d u Uj t := rfl
        rw [q1, q2, hvu, vU]
        simp [res]
      · rw [gR]
        have h5 : y ≠ 5 := by omega
        rw [fR y (by omega) (by omega) hy2, eR y h5, dR y (by omega) (by omega) (by omega),
          cR y (by omega), bR y (by omega) (by omega) (by omega), aR, hRu y hy1 hy2]
      · rw [gN x a b, fNu x c d f g h, hNu x a b c d f g h]
      · simp at htb htd htf ⊢; omega) 0 s0 (by omega) hI0
  refine ⟨s1, _, exec_seqs2 e0 e1, gl_of_fr hUB hK hL hR1 hN1, hv1, hR1, hN1, ?_⟩
  simp at ht1 ⊢; first | omega | (ring_nf at *; omega) | nlinarith


theorem gappend_spec (hUB : 8 ≤ UBa) (hK : UBa + K * d ≤ RRa) (O : Oracle) (s : Mem) (hL : GLy d UBa RRa s) (cnt : ℕ) (h10 : s.N 10 = cnt)
    (h11 : s.N 11 = UBa + cnt * d) (hcnt : cnt < K) :
    ∃ s' t, Exec O 2 3 appendC s s' t ∧ GLy d UBa RRa s' ∧ s'.N 10 = cnt + 1 ∧
      s'.N 11 = UBa + (cnt + 1) * d ∧
      (∀ j < cnt, GUf d UBa s' j = GUf d UBa s j) ∧ GUf d UBa s' cnt = IC33P.vec d s (RRa) ∧
      (∀ y, y ≠ 6 → (y < UBa ∨ RRa ≤ y) → s'.R y = s.R y) ∧
      (∀ x, x ≠ 10 → x ≠ 11 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → s'.N x = s.N x) ∧
      t ≤ d * 7 + 7 := by
  set A := UBa + cnt * d with hA
  have hsl := gslot hK hcnt
  have e0 := exec_block O 2 3 [.nadd 21 11 2, .nadd 22 9 2] (by simp [Plain]) s
  set s0 := runB O [.nadd 21 11 2, .nadd 22 9 2] s with hs0
  have hN0 : ∀ x, x ≠ 21 → x ≠ 22 → s0.N x = s.N x := fun x a b => by
    simp [hs0, runB, eff, Function.update_apply, a, b]
  have hR0 : s0.R = s.R := by simp [hs0, runB, eff]
  have a21 : s0.N 21 = A := by simp [hs0, runB, eff, h11, hL.z0, hA]
  have a22 : s0.N 22 = RRa := by simp [hs0, runB, eff, hL.rr, hL.z0]
  have hA8 : 8 ≤ A := by simp only [hA]; omega
  have hR8 : 8 ≤ RRa := by omega
  obtain ⟨s1, t1, e1, v1, R1, N1, ht1⟩ := copy_spec O s0 (by rw [hN0 2 (by omega) (by omega), hL.z0])
    (by rw [hN0 3 (by omega) (by omega), hL.z1]) (by rw [hN0 4 (by omega) (by omega), hL.hm])
    A (RRa) a21 a22 hA8 hR8 (Or.inl hsl)
  have e2 := exec_block O 2 3 [.nadd 10 10 3, .nadd 11 11 4] (by simp [Plain]) s1
  set s2 := runB O [.nadd 10 10 3, .nadd 11 11 4] s1 with hs2
  have hN2 : ∀ x, x ≠ 10 → x ≠ 11 → s2.N x = s1.N x := fun x a b => by
    simp [hs2, runB, eff, Function.update_apply, a, b]
  have hR2 : s2.R = s1.R := by simp [hs2, runB, eff]
  have N1s : ∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → s1.N x = s.N x :=
    fun x a b c d e => by rw [N1 x a b c, hN0 x d e]
  have Rs : ∀ y, y ≠ 6 → (y < A ∨ A + d ≤ y) → s2.R y = s.R y := fun y a b => by
    rw [hR2, R1 y a b, hR0]
  have hUA : UBa ≤ A := by simp only [hA]; omega
  have q10 : s2.N 10 = s1.N 10 + s1.N 3 := by simp [hs2, runB, eff]
  have q11 : s2.N 11 = s1.N 11 + s1.N 4 := by simp [hs2, runB, eff, Function.update_apply]
  refine ⟨s2, _, exec_seqs3 e0 e1 e2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine gl_keep hL (fun x hx => ?_) (fun y hy => ?_)
    · rw [hN2 x (by omega) (by omega), N1s x (by omega) (by omega) (by omega) (by omega) (by omega)]
    · exact Rs y (by omega) (Or.inl (by omega))
  · rw [q10, N1s 10 (by omega) (by omega) (by omega) (by omega) (by omega), h10,
      N1s 3 (by omega) (by omega) (by omega) (by omega) (by omega), hL.z1]
  · rw [q11, N1s 11 (by omega) (by omega) (by omega) (by omega) (by omega), h11,
      N1s 4 (by omega) (by omega) (by omega) (by omega) (by omega), hL.hm]; ring
  · intro j hj
    funext t
    simp only [GUf, IC33P.vec]
    have : j * d + t < cnt * d := by
      have := Nat.mul_le_mul_right d (show j + 1 ≤ cnt by omega); rw [Nat.add_mul, one_mul] at this
      have := t.2; omega
    exact Rs _ (by omega) (Or.inl (by simp only [hA]; omega))
  · funext t
    simp only [GUf, IC33P.vec]
    rw [hR2, v1 t t.2, hR0]
  · intro y hy1 hy2
    exact Rs y hy1 (by omega)
  · intro x a b c d f g h
    rw [hN2 x a b, N1s x c d f g h]
  · simp at ht1 ⊢; omega

/-- the Gram–Schmidt state: `cnt` orthogonal nonzero vectors spanning `V` -/
structure GGS (d UBa RRa : ℕ) (s : Mem) (cnt : ℕ) (V : Submodule ℝ (Fin d → ℝ)) : Prop where
  lay : GLy d UBa RRa s
  c10 : s.N 10 = cnt
  c11 : s.N 11 = UBa + cnt * d
  orth : OrthoNZ (GUf d UBa s) cnt
  sp : spanU (GUf d UBa s) cnt = V

theorem grt_spec (hUB : 8 ≤ UBa) (hK : UBa + K * d ≤ RRa) (O : Oracle) (s : Mem) (cnt : ℕ) (V : Submodule ℝ (Fin d → ℝ))
    (hG : GGS d UBa RRa s cnt V) (hcnt : cnt ≤ K) :
    ∃ s1 t1 s2 t2, Exec O 2 3 reduceC s s1 t1 ∧ Exec O 2 3 testC s1 s2 t2 ∧
      GGS d UBa RRa s2 cnt V ∧
      ((s2.N 23 = 0 ∧ IC33P.vec d s (RRa) ∈ V) ∨
       (s2.N 23 = 1 ∧ IC33P.vec d s (RRa) ∉ V ∧
        IC33P.vec d s2 (RRa) = res (GUf d UBa s2) (IC33P.vec d s (RRa)) cnt)) ∧
      GRFr d RRa s s2 ∧
      (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 →
        s2.N x = s.N x) ∧
      t1 + t2 ≤ cnt * (d * 28 + 21) + d * 10 + 8 := by
  have hL := hG.lay
  obtain ⟨s1, t1, e1, hL1, hv1, hR1, hN1, ht1⟩ := greduce_spec hUB hK O s hL cnt hG.c10 hcnt
  have hR8 : 8 ≤ RRa := by omega
  obtain ⟨s2, t2, e2, f01, fiff, R2, N2, ht2⟩ := test_spec O s1 hL1.z0 hL1.z1 hL1.hm hL1.r0
    (RRa) hL1.rr hR8
  have hRF : GRFr d RRa s s2 := fun y hy1 hy2 => by
    rw [R2 y (by omega), hR1 y hy1 hy2]
  have hNF : ∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 →
      s2.N x = s.N x := fun x a b c d f g h i => by
    rw [N2 x c d i, hN1 x a b c d f g h]
  have hUf : ∀ j < cnt, GUf d UBa s2 j = GUf d UBa s j :=
    guf_congr hK cnt hcnt (fun y hy1 hy2 => hRF y (Or.inr (by omega)) (Or.inl hy2))
  have hL2 : GLy d UBa RRa s2 := gl_keep hL (fun x hx => by
      exact hNF x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega))
    (fun y hy => hRF y (by omega) (Or.inl (by omega)))
  have hG2 : GGS d UBa RRa s2 cnt V := ⟨hL2,
    by rw [hNF 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), hG.c10],
    by rw [hNF 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), hG.c11],
    ortho_congr hUf hG.orth, by rw [spanU_congr hUf, hG.sp]⟩
  have hv2 : IC33P.vec d s2 (RRa) = IC33P.vec d s1 (RRa) := by
    funext t; simp only [IC33P.vec]; exact R2 _ (by omega)
  have key : IC33P.vec d s (RRa) ∈ V ↔ s2.N 23 = 0 := by
    rw [← hG.sp, res_zero_iff _ cnt hG.orth, fiff, ← hv1]
  refine ⟨s1, t1, s2, t2, e1, e2, hG2, ?_, hRF, hNF, by nlinarith⟩
  rcases f01 with h | h
  · exact Or.inl ⟨h, key.2 h⟩
  · exact Or.inr ⟨h, fun hm => by rw [key.1 hm] at h; exact absurd h (by omega),
    by rw [hv2, hv1, res_congr _ cnt hUf]⟩

theorem gapp_gs (hUB : 8 ≤ UBa) (hK : UBa + K * d ≤ RRa) (O : Oracle) (s : Mem) (cnt : ℕ) (V : Submodule ℝ (Fin d → ℝ))
    (hG : GGS d UBa RRa s cnt V) (hcnt : cnt < K) (v : Fin d → ℝ) (hv : v ∉ V)
    (hres : IC33P.vec d s (RRa) = res (GUf d UBa s) v cnt) :
    ∃ s' t, Exec O 2 3 appendC s s' t ∧ GGS d UBa RRa s' (cnt + 1) (V ⊔ Submodule.span ℝ {v}) ∧
      (∀ y, y ≠ 6 → (y < UBa ∨ RRa ≤ y) → s'.R y = s.R y) ∧
      (∀ x, x ≠ 10 → x ≠ 11 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → s'.N x = s.N x) ∧
      t ≤ d * 7 + 7 := by
  obtain ⟨s', t, e, hL', h10, h11, hUf, hUc, hR, hN, ht⟩ :=
    gappend_spec hUB hK O s hG.lay cnt hG.c10 hG.c11 hcnt
  have hne : res (GUf d UBa s) v cnt ≠ 0 := by
    intro h0
    exact hv (hG.sp ▸ (res_zero_iff _ cnt hG.orth v).2 h0)
  obtain ⟨ho, hsp⟩ := (gs_step (GUf d UBa s) cnt hG.orth v).2 hne
  have hag : ∀ i < cnt + 1, GUf d UBa s' i = app (GUf d UBa s) cnt (res (GUf d UBa s) v cnt) i := by
    intro i hi
    by_cases h : i = cnt
    · subst h; simp [app, hUc, hres]
    · simp only [app, h, if_false]; exact hUf i (by omega)
  refine ⟨s', t, e, ⟨hL', h10, h11, ortho_congr (fun i hi => hag i hi) ho, ?_⟩, hR, hN, ht⟩
  rw [spanU_congr hag, hsp, hG.sp]


end IC42

end

-- ===== Solutions/IC33V4.lean =====
section

set_option autoImplicit false

namespace IC33P
open IdentifyControl ICRAM Code IC61P Matrix IC33

variable {m k : ℕ} (w : Fin m → ℝ) (xs : Fin (k + 1) → Fin m → ℝ)

/-- the Gram–Schmidt state: `cnt` orthogonal nonzero vectors spanning `V` -/
structure GS (s : Mem) (cnt : ℕ) (V : Submodule ℝ (Fin m → ℝ)) : Prop where
  lay : Lay w xs s
  c10 : s.N 10 = cnt
  c11 : s.N 11 = UB m k + cnt * m
  orth : OrthoNZ (Uf m k s) cnt
  sp : spanU (Uf m k s) cnt = V

end IC33P

end

-- ===== Solutions/IC33M.lean =====
section

set_option autoImplicit false

namespace IC33
open IdentifyControl CombOpt.MatroidPolytope

/-! ### Greedy invariant (generic) -/

section Greedy
variable {α : Type} [Fintype α] [DecidableEq α] (I : Finset α → Prop) (c : α → ℝ)

structure GInvA (P J : Finset α) : Prop where
  reach : Relation.ReflTransGen (GreedyStep I c) ∅ J
  indep : I J
  sub : J ⊆ P
  rej : ∀ f ∈ P, f ∉ J → 0 < c f → ¬ I (insert f J)

lemma ginv_empty (h0 : I ∅) : GInvA I c ∅ ∅ :=
  ⟨Relation.ReflTransGen.refl, h0, le_refl _, fun f hf => absurd hf (by simp)⟩

lemma ginv_add (hdown : ∀ A B : Finset α, A ⊆ B → I B → I A) {P J : Finset α} (h : GInvA I c P J)
    {e : α} (heP : e ∉ P) (hmax : ∀ f, f ∉ P → c f ≤ c e) (hpos : 0 < c e) (hI : I (insert e J)) :
    GInvA I c (insert e P) (insert e J) := by
  have heJ : e ∉ J := fun h' => heP (h.sub h')
  refine ⟨h.reach.tail ⟨e, heJ, hpos, hI, fun f hfJ hfp hfI => ?_, rfl⟩, hI,
    Finset.insert_subset_insert e h.sub, fun f hf hfJ hfp hfI => ?_⟩
  · by_cases hfP : f ∈ P
    · exact absurd hfI (h.rej f hfP hfJ hfp)
    · exact hmax f hfP
  · rw [Finset.mem_insert] at hf hfJ
    push_neg at hfJ
    rcases hf with rfl | hf
    · exact hfJ.1 rfl
    · apply h.rej f hf hfJ.2 hfp
      exact hdown _ _ (Finset.insert_subset_insert f (Finset.subset_insert e J)) hfI

lemma ginv_skip (hdown : ∀ A B : Finset α, A ⊆ B → I B → I A) {P J : Finset α} (h : GInvA I c P J)
    {e : α} (heP : e ∉ P) (hrej : 0 < c e → ¬ I (insert e J)) : GInvA I c (insert e P) J := by
  refine ⟨h.reach, h.indep, h.sub.trans (Finset.subset_insert e P), fun f hf hfJ hfp => ?_⟩
  rw [Finset.mem_insert] at hf
  rcases hf with rfl | hf
  · exact hrej hfp
  · exact h.rej f hf hfJ hfp

lemma ginv_final {J : Finset α} (h : GInvA I c Finset.univ J) : IsGreedyOutput I c J :=
  ⟨h.reach, fun ⟨e, he, hp, hI⟩ => h.rej e (Finset.mem_univ e) he hp hI⟩

end Greedy

/-! ### The matroid `A_X` -/

section AX
variable {m k : ℕ} (xs : Fin (k + 1) → Fin m → ℝ)

def Dv : Fin k → Fin m → ℝ := fun i => xs i.succ - xs 0

noncomputable def nu : Fin k ⊕ Fin m → Fin m → ℝ := Sum.elim (Dv xs) (fun e => Pi.single e 1)

def Sj (J : Finset (Fin m)) : Set (Fin k ⊕ Fin m) := Set.range Sum.inl ∪ Sum.inr '' (J : Set (Fin m))

end AX

end IC33

end

-- ===== Solutions/IC33V5.lean =====
section

set_option autoImplicit false

namespace IC33P
open IdentifyControl ICRAM Code IC61P Matrix IC33

variable {m k : ℕ} (w : Fin m → ℝ) (xs : Fin (k + 1) → Fin m → ℝ)

lemma ex6 {O : Oracle} {a b : ℕ} {c1 c2 c3 c4 c5 c6 : Code} {s s1 s2 s3 s4 s5 s6 : Mem}
    {t1 t2 t3 t4 t5 t6 : ℕ} (h1 : Exec O a b c1 s s1 t1) (h2 : Exec O a b c2 s1 s2 t2)
    (h3 : Exec O a b c3 s2 s3 t3) (h4 : Exec O a b c4 s3 s4 t4) (h5 : Exec O a b c5 s4 s5 t5)
    (h6 : Exec O a b c6 s5 s6 t6) :
    Exec O a b (seqs [c1, c2, c3, c4, c5, c6]) s s6 (t1 + (t2 + (t3 + (t4 + (t5 + (t6 + 0)))))) :=
  exec_seq' h1 (exec_seq' h2 (exec_seq' h3 (exec_seq' h4 (exec_seq' h5 (exec_seq' h6 (Exec.skip _))))))

/-- the span of the first `j` difference vectors -/
noncomputable def Vd (j : ℕ) : Submodule ℝ (Fin m → ℝ) :=
  Submodule.span ℝ (Dv xs '' {i : Fin k | i.val < j})

structure DI (j : ℕ) (u : Mem) : Prop where
  n14 : u.N 14 = j
  n13 : u.N 13 = Bb m k + m + (j + 1) * m
  gs : ∃ cnt, cnt ≤ j ∧ GS w xs u cnt (Vd xs j)
  hi : ∀ x, 40 ≤ x → u.N x = 0

end IC33P

end

-- ===== Solutions/IC33V6.lean =====
section

set_option autoImplicit false

namespace IC33P
open IdentifyControl ICRAM Code IC61P Matrix IC33

variable {m k : ℕ} (w : Fin m → ℝ) (xs : Fin (k + 1) → Fin m → ℝ)

/-- the initial memory -/
noncomputable def mem33 : Mem :=
  ⟨fun i => (basisInput w xs).2.getD i 0, fun i => (basisInput w xs).1.getD i 0⟩

end IC33P

end

-- ===== Solutions/IC33V7.lean =====
section

set_option autoImplicit false

namespace IC33P
open IdentifyControl ICRAM Code IC61P Matrix IC33

variable {m k : ℕ} (w : Fin m → ℝ) (xs : Fin (k + 1) → Fin m → ℝ)

/-- flags `N[base + e] = [e ∈ P]` -/
def Flg (u : Mem) (base : ℕ) (P : Finset (Fin m)) : Prop :=
  ∀ e : Fin m, u.N (base + e.val) = if e ∈ P then 1 else 0

structure SI (u : Mem) (P : Finset (Fin m)) (i : ℕ) (v : Mem) : Prop where
  n29 : v.N 29 = i
  fN : ∀ x, x ≠ 27 → x ≠ 28 → x ≠ 29 → x ≠ 30 → x ≠ 31 → v.N x = u.N x
  fR : ∀ y, y ≠ 8 → y ≠ 9 → v.R y = u.R y
  st : (v.N 28 = 0 ∧ ∀ e : Fin m, e.val < i → e ∈ P) ∨
       (v.N 28 = 1 ∧ ∃ hb : v.N 27 < m, (⟨v.N 27, hb⟩ : Fin m) ∉ P ∧ v.R 8 = w ⟨v.N 27, hb⟩ ∧
          ∀ e : Fin m, e.val < i → e ∉ P → w e ≤ v.R 8)

theorem sbody_spec (O : Oracle) (u : Mem) (hL : Lay w xs u) (P : Finset (Fin m))
    (hP : Flg u (40 + m) P) (i : ℕ) (hi : i < m) (v : Mem) (hS : SI w u P i v) :
    ∃ v' t, Exec O 2 3 scanBody v v' t ∧ SI w u P (i + 1) v' ∧ t ≤ 16 := by
  -- block A
  have ea := exec_block O 2 3 [.nadd 30 25 29, .nload 31 30] (by simp [Plain]) v
  set va := runB O [.nadd 30 25 29, .nload 31 30] v with hva
  have v25 : v.N 25 = 40 + m := by rw [hS.fN 25 (by omega) (by omega) (by omega) (by omega) (by omega), hL.pb]
  have aN : ∀ x, x ≠ 30 → x ≠ 31 → va.N x = v.N x := fun x a b => by
    simp [hva, runB, eff, Function.update_apply, a, b]
  have aR : va.R = v.R := by simp [hva, runB, eff]
  have a31 : va.N 31 = if (⟨i, hi⟩ : Fin m) ∈ P then 1 else 0 := by
    have : va.N 31 = v.N (40 + m + i) := by
      simp [hva, runB, eff, Function.update_apply, v25, hS.n29]
      intro h; omega
    rw [this, hS.fN _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hP ⟨i, hi⟩
  have v2 : v.N 2 = 0 := by rw [hS.fN 2 (by omega) (by omega) (by omega) (by omega) (by omega), hL.z0]
  have v3 : v.N 3 = 1 := by rw [hS.fN 3 (by omega) (by omega) (by omega) (by omega) (by omega), hL.z1]
  have a2 : va.N 2 = 0 := by rw [aN 2 (by omega) (by omega), v2]
  have a3 : va.N 3 = 1 := by rw [aN 3 (by omega) (by omega), v3]
  -- the middle part
  have hmid : ∃ vd td, Exec O 2 3 (iteN 31 3 (seqs [block [.nadd 30 6 29, .rload 9 30],
      iteN 28 3 (block [.nadd 27 29 2, .radd 8 9 0, .nconst 28 1])
        (iteR 8 9 (block [.nadd 27 29 2, .radd 8 9 0]) skip)]) skip) va vd td ∧
      (∀ x, x ≠ 27 → x ≠ 28 → x ≠ 30 → x ≠ 31 → vd.N x = va.N x) ∧
      (∀ y, y ≠ 8 → y ≠ 9 → vd.R y = va.R y) ∧
      ((vd.N 28 = 0 ∧ ∀ e : Fin m, e.val < i + 1 → e ∈ P) ∨
       (vd.N 28 = 1 ∧ ∃ hb : vd.N 27 < m, (⟨vd.N 27, hb⟩ : Fin m) ∉ P ∧ vd.R 8 = w ⟨vd.N 27, hb⟩ ∧
          ∀ e : Fin m, e.val < i + 1 → e ∉ P → w e ≤ vd.R 8)) ∧ td ≤ 12 := by
    by_cases hiP : (⟨i, hi⟩ : Fin m) ∈ P
    · rw [if_pos hiP] at a31
      refine ⟨va, 0 + 2, Exec.iteN_f 31 3 _ skip va va 0 (by rw [a31, a3]; omega) (Exec.skip va)
        (by rw [a2, a3]; omega), fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, ?_, by omega⟩
      have h28 : va.N 28 = v.N 28 := aN 28 (by omega) (by omega)
      have h27 : va.N 27 = v.N 27 := aN 27 (by omega) (by omega)
      rcases hS.st with ⟨hf, hall⟩ | ⟨hf, hb, hnP, hR8, hmax⟩
      · left; refine ⟨by rw [h28, hf], fun e he => ?_⟩
        rcases Nat.lt_or_ge e.val i with h | h
        · exact hall e h
        · have : e = ⟨i, hi⟩ := Fin.ext (by simp; omega)
          rw [this]; exact hiP
      · right
        refine ⟨by rw [h28, hf], by rw [h27]; exact hb, by simp only [h27]; exact hnP,
          by simp only [h27, aR]; exact hR8, fun e he heP => ?_⟩
        rw [aR]
        rcases Nat.lt_or_ge e.val i with h | h
        · exact hmax e h heP
        · have : e = ⟨i, hi⟩ := Fin.ext (by simp; omega)
          rw [this] at heP; exact absurd hiP heP
    · rw [if_neg hiP] at a31
      have ec := exec_block O 2 3 [.nadd 30 6 29, .rload 9 30] (by simp [Plain]) va
      set vc := runB O [.nadd 30 6 29, .rload 9 30] va with hvc
      have cN : ∀ x, x ≠ 30 → vc.N x = va.N x := fun x a => by
        simp [hvc, runB, eff, Function.update_apply, a]
      have cR : ∀ y, y ≠ 9 → vc.R y = va.R y := fun y a => by
        simp [hvc, runB, eff, Function.update_apply, a]
      have c9 : vc.R 9 = w ⟨i, hi⟩ := by
        have h6 : va.N 6 = Bb m k := by
          rw [aN 6 (by omega) (by omega), hS.fN 6 (by omega) (by omega) (by omega) (by omega)
            (by omega), hL.b]
        have h29 : va.N 29 = i := by rw [aN 29 (by omega) (by omega), hS.n29]
        simp [hvc, runB, eff, Function.update_apply, h6, h29]
        rw [aR, hS.fR _ (by simp only [Bb]; omega) (by simp only [Bb]; omega), hL.wt i hi]
      have c2 : vc.N 2 = 0 := by rw [cN 2 (by omega), a2]
      have c3 : vc.N 3 = 1 := by rw [cN 3 (by omega), a3]
      have c0 : vc.R 0 = 0 := by
        rw [cR 0 (by omega), aR, hS.fR 0 (by omega) (by omega), hL.r0]
      have c29 : vc.N 29 = i := by rw [cN 29 (by omega), aN 29 (by omega) (by omega), hS.n29]
      have h28 : vc.N 28 = v.N 28 := by rw [cN 28 (by omega), aN 28 (by omega) (by omega)]
      -- the update block result
      have upd : ∀ (l : List Instr), (l = [.nadd 27 29 2, .radd 8 9 0, .nconst 28 1] ∨
          l = [.nadd 27 29 2, .radd 8 9 0]) →
          (runB O l vc).N 27 = i ∧ (runB O l vc).R 8 = w ⟨i, hi⟩ ∧
          (∀ x, x ≠ 27 → x ≠ 28 → (runB O l vc).N x = vc.N x) ∧
          (∀ y, y ≠ 8 → (runB O l vc).R y = vc.R y) := by
        intro l hl
        rcases hl with rfl | rfl
        · refine ⟨by simp [runB, eff, Function.update_apply, c29, c2],
            by simp [runB, eff, Function.update_apply, c9, c0], fun x a b => by
              simp [runB, eff, Function.update_apply, a, b], fun y a => by
              simp [runB, eff, Function.update_apply, a]⟩
        · refine ⟨by simp [runB, eff, Function.update_apply, c29, c2],
            by simp [runB, eff, Function.update_apply, c9, c0], fun x a b => by
              simp [runB, eff, Function.update_apply, a], fun y a => by
              simp [runB, eff, Function.update_apply, a]⟩
      have hnotlt : ¬ va.N 31 < va.N 3 → False := fun h => h (by rw [a31, a3]; omega)
      rcases hS.st with ⟨hf, hall⟩ | ⟨hf, hb, hnP, hR8, hmax⟩
      · -- first unprocessed element
        set l := [Instr.nadd 27 29 2, .radd 8 9 0, .nconst 28 1] with hl
        have ed := exec_block O 2 3 l (by simp [hl, Plain]) vc
        obtain ⟨d27, d8, dN, dR⟩ := upd l (Or.inl rfl)
        have d28 : (runB O l vc).N 28 = 1 := by simp [hl, runB, eff, Function.update_apply]
        refine ⟨runB O l vc, _, Exec.iteN_t 31 3 _ skip va _ _ (by rw [a31, a3]; omega)
          (exec_seqs2 ec (Exec.iteN_t 28 3 _ _ vc _ _ (by rw [h28, hf, c3]; omega) ed)),
          fun x a b c d => by rw [dN x a b, cN x c], fun y a b => by rw [dR y a, cR y b], ?_,
          by simp [hl]⟩
        right
        refine ⟨d28, by rw [d27]; exact hi, by simp only [d27]; exact hiP, by simp only [d27]; exact d8,
          fun e he heP => ?_⟩
        rw [d8]
        rcases Nat.lt_or_ge e.val i with h | h
        · exact absurd (hall e h) heP
        · have : e = ⟨i, hi⟩ := Fin.ext (by simp; omega)
          rw [this]
      · have hf' : ¬ vc.N 28 < vc.N 3 := by rw [h28, hf, c3]; omega
        have vc8 : vc.R 8 = v.R 8 := by rw [cR 8 (by omega), aR]
        have vc27 : vc.N 27 = v.N 27 := by rw [cN 27 (by omega), aN 27 (by omega) (by omega)]
        by_cases hlt : vc.R 8 < vc.R 9
        · set l := [Instr.nadd 27 29 2, .radd 8 9 0] with hl
          have ed := exec_block O 2 3 l (by simp [hl, Plain]) vc
          obtain ⟨d27, d8, dN, dR⟩ := upd l (Or.inr rfl)
          have dd2 : (runB O l vc).N 2 = 0 := by rw [dN 2 (by omega) (by omega), c2]
          have dd3 : (runB O l vc).N 3 = 1 := by rw [dN 3 (by omega) (by omega), c3]
          refine ⟨runB O l vc, _, Exec.iteN_t 31 3 _ skip va _ _ (by rw [a31, a3]; omega)
            (exec_seqs2 ec (Exec.iteN_f 28 3 _ _ vc _ _ hf' (Exec.iteR_t 8 9 _ _ vc _ _ hlt ed)
              (by rw [dd2, dd3]; omega))),
            fun x a b c d => by rw [dN x a b, cN x c], fun y a b => by rw [dR y a, cR y b], ?_,
            by simp [hl]⟩
          right
          have dd28 : (runB O l vc).N 28 = vc.N 28 := by simp [hl, runB, eff, Function.update_apply]
          refine ⟨by rw [dd28, h28, hf], by rw [d27]; exact hi,
            by simp only [d27]; exact hiP, by simp only [d27]; exact d8, fun e he heP => ?_⟩
          rw [d8]
          rcases Nat.lt_or_ge e.val i with h | h
          · have := hmax e h heP; rw [← vc8] at this; rw [c9] at hlt; linarith
          · have : e = ⟨i, hi⟩ := Fin.ext (by simp; omega)
            rw [this]
        · refine ⟨vc, _, Exec.iteN_t 31 3 _ skip va _ _ (by rw [a31, a3]; omega)
            (exec_seqs2 ec (Exec.iteN_f 28 3 _ _ vc _ _ hf' (Exec.iteR_f 8 9 _ _ vc _ _ hlt
              (Exec.skip vc) (by rw [c2, c3]; omega)) (by rw [c2, c3]; omega))),
            fun x a b c d => by rw [cN x c], fun y a b => by rw [cR y b], ?_, by simp⟩
          right
          refine ⟨by rw [h28, hf], by rw [vc27]; exact hb, by simp only [vc27]; exact hnP,
            by simp only [vc27, vc8]; exact hR8, fun e he heP => ?_⟩
          rw [vc8]
          rcases Nat.lt_or_ge e.val i with h | h
          · exact hmax e h heP
          · have : e = ⟨i, hi⟩ := Fin.ext (by simp; omega)
            rw [this]; rw [← vc8]; push_neg at hlt; rw [c9] at hlt; exact hlt
  obtain ⟨vd, td, ed, dN, dR, dst, htd⟩ := hmid
  have ef := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 29 29 3) vd trivial
  set vf := eff O (.nadd 29 29 3) vd with hvf
  have fN : ∀ x, x ≠ 29 → vf.N x = vd.N x := fun x a => by simp [hvf, eff, Function.update_apply, a]
  have fR : vf.R = vd.R := by simp [hvf, eff]
  refine ⟨vf, _, exec_seqs3 ea ed ef, ⟨?_, fun x a b c d f => ?_, fun y a b => ?_, ?_⟩, by
    simp at htd ⊢; omega⟩
  · have : vf.N 29 = vd.N 29 + vd.N 3 := by simp [hvf, eff]
    rw [this, dN 29 (by omega) (by omega) (by omega) (by omega), dN 3 (by omega) (by omega)
      (by omega) (by omega), aN 29 (by omega) (by omega), a3, hS.n29]
  · rw [fN x c, dN x a b d f, aN x d f, hS.fN x a b c d f]
  · rw [fR, dR y a b, aR, hS.fR y a b]
  · rw [fN 28 (by omega), fN 27 (by omega), fR]; exact dst

end IC33P

end

-- ===== Solutions/IC33V8.lean =====
section

set_option autoImplicit false

namespace IC33P
open IdentifyControl ICRAM Code IC61P Matrix IC33

variable {m k : ℕ} (w : Fin m → ℝ) (xs : Fin (k + 1) → Fin m → ℝ)

theorem scan_spec (O : Oracle) (u : Mem) (hL : Lay w xs u) (P : Finset (Fin m))
    (hP : Flg u (40 + m) P) (hPc : P.card < m) (h28 : u.N 28 = 0) (h29 : u.N 29 = 0) :
    ∃ u' t, Exec O 2 3 (whileN 29 4 scanBody) u u' t ∧
      (∀ x, x ≠ 27 → x ≠ 28 → x ≠ 29 → x ≠ 30 → x ≠ 31 → u'.N x = u.N x) ∧
      (∀ y, y ≠ 8 → y ≠ 9 → u'.R y = u.R y) ∧
      (∃ hb : u'.N 27 < m, (⟨u'.N 27, hb⟩ : Fin m) ∉ P ∧ u'.R 8 = w ⟨u'.N 27, hb⟩ ∧
        ∀ f, f ∉ P → w f ≤ u'.R 8) ∧ t ≤ m * 18 + 2 := by
  obtain ⟨u', t, e, hS, ht⟩ := for_rule O 2 3 29 4 scanBody 0 m 16 (SI w u P)
    (fun i v h => by
      rw [h.fN 2 (by omega) (by omega) (by omega) (by omega) (by omega),
        h.fN 3 (by omega) (by omega) (by omega) (by omega) (by omega), hL.z0, hL.z1]; omega)
    (fun i v h => by rw [h.n29]; simp)
    (fun i v h => by rw [h.fN 4 (by omega) (by omega) (by omega) (by omega) (by omega), hL.hm]; simp)
    (fun i v hi h => sbody_spec w xs O u hL P hP i hi v h) 0 u (by omega)
    ⟨h29, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, Or.inl ⟨h28, fun e he => absurd he (by omega)⟩⟩
  refine ⟨u', t, e, hS.fN, hS.fR, ?_, by simpa using ht⟩
  rcases hS.st with ⟨_, hall⟩ | ⟨_, hb, hnP, hR8, hmax⟩
  · exfalso
    have : P = Finset.univ := Finset.eq_univ_of_forall (fun e => hall e e.2)
    rw [this, Finset.card_univ, Fintype.card_fin] at hPc
    omega
  · exact ⟨hb, hnP, hR8, fun f hf => hmax f f.2 hf⟩

structure GI (r : ℕ) (u : Mem) : Prop where
  n26 : u.N 26 = r
  st : ∃ (P J : Finset (Fin m)) (cnt : ℕ), P.card = r ∧ GInvA (InAX xs) w P J ∧
    cnt ≤ k + J.card ∧ GS w xs u cnt (Submodule.span ℝ (nu xs '' Sj (k := k) J)) ∧
    Flg u (40 + m) P ∧ Flg u 40 J
  hi : ∀ x, 40 + m + m ≤ x → u.N x = 0

end IC33P

end

-- ===== Solutions/IC42S.lean =====
section

set_option autoImplicit false

/-! # The scan for the unprocessed element of maximum weight, generic bases

A copy of `IC33P.sbody_spec`/`IC33P.scan_spec` with the processed flags at `PB` (cell 25), the
weights at `WB` (cell 6) and the number of elements in cell 13. -/

namespace IC42
open IdentifyControl ICRAM Code IC61P IC33P

variable {m PB WB : ℕ} (w : Fin m → ℝ)

theorem sbody_g (O : Oracle) (u : Mem) (hz0 : u.N 2 = 0) (hz1 : u.N 3 = 1) (h25 : u.N 25 = PB) (h6 : u.N 6 = WB) (hWB : 10 ≤ WB) (hPB : 32 ≤ PB)
    (hwt : ∀ e (h : e < m), u.R (WB + e) = w ⟨e, h⟩) (hr0 : u.R 0 = 0) (P : Finset (Fin m))
    (hP : Flg u PB P) (i : ℕ) (hi : i < m) (v : Mem) (hS : SI w u P i v) :
    ∃ v' t, Exec O 2 3 scanBody v v' t ∧ SI w u P (i + 1) v' ∧ t ≤ 16 := by
  -- block A
  have ea := exec_block O 2 3 [.nadd 30 25 29, .nload 31 30] (by simp [Plain]) v
  set va := runB O [.nadd 30 25 29, .nload 31 30] v with hva
  have v25 : v.N 25 = PB := by rw [hS.fN 25 (by omega) (by omega) (by omega) (by omega) (by omega), h25]
  have aN : ∀ x, x ≠ 30 → x ≠ 31 → va.N x = v.N x := fun x a b => by
    simp [hva, runB, eff, Function.update_apply, a, b]
  have aR : va.R = v.R := by simp [hva, runB, eff]
  have a31 : va.N 31 = if (⟨i, hi⟩ : Fin m) ∈ P then 1 else 0 := by
    have : va.N 31 = v.N (PB + i) := by
      simp [hva, runB, eff, Function.update_apply, v25, hS.n29]
      intro h; omega
    rw [this, hS.fN _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hP ⟨i, hi⟩
  have v2 : v.N 2 = 0 := by rw [hS.fN 2 (by omega) (by omega) (by omega) (by omega) (by omega), hz0]
  have v3 : v.N 3 = 1 := by rw [hS.fN 3 (by omega) (by omega) (by omega) (by omega) (by omega), hz1]
  have a2 : va.N 2 = 0 := by rw [aN 2 (by omega) (by omega), v2]
  have a3 : va.N 3 = 1 := by rw [aN 3 (by omega) (by omega), v3]
  -- the middle part
  have hmid : ∃ vd td, Exec O 2 3 (iteN 31 3 (seqs [block [.nadd 30 6 29, .rload 9 30],
      iteN 28 3 (block [.nadd 27 29 2, .radd 8 9 0, .nconst 28 1])
        (iteR 8 9 (block [.nadd 27 29 2, .radd 8 9 0]) skip)]) skip) va vd td ∧
      (∀ x, x ≠ 27 → x ≠ 28 → x ≠ 30 → x ≠ 31 → vd.N x = va.N x) ∧
      (∀ y, y ≠ 8 → y ≠ 9 → vd.R y = va.R y) ∧
      ((vd.N 28 = 0 ∧ ∀ e : Fin m, e.val < i + 1 → e ∈ P) ∨
       (vd.N 28 = 1 ∧ ∃ hb : vd.N 27 < m, (⟨vd.N 27, hb⟩ : Fin m) ∉ P ∧ vd.R 8 = w ⟨vd.N 27, hb⟩ ∧
          ∀ e : Fin m, e.val < i + 1 → e ∉ P → w e ≤ vd.R 8)) ∧ td ≤ 12 := by
    by_cases hiP : (⟨i, hi⟩ : Fin m) ∈ P
    · rw [if_pos hiP] at a31
      refine ⟨va, 0 + 2, Exec.iteN_f 31 3 _ skip va va 0 (by rw [a31, a3]; omega) (Exec.skip va)
        (by rw [a2, a3]; omega), fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, ?_, by omega⟩
      have h28 : va.N 28 = v.N 28 := aN 28 (by omega) (by omega)
      have h27 : va.N 27 = v.N 27 := aN 27 (by omega) (by omega)
      rcases hS.st with ⟨hf, hall⟩ | ⟨hf, hb, hnP, hR8, hmax⟩
      · left; refine ⟨by rw [h28, hf], fun e he => ?_⟩
        rcases Nat.lt_or_ge e.val i with h | h
        · exact hall e h
        · have : e = ⟨i, hi⟩ := Fin.ext (by simp; omega)
          rw [this]; exact hiP
      · right
        refine ⟨by rw [h28, hf], by rw [h27]; exact hb, by simp only [h27]; exact hnP,
          by simp only [h27, aR]; exact hR8, fun e he heP => ?_⟩
        rw [aR]
        rcases Nat.lt_or_ge e.val i with h | h
        · exact hmax e h heP
        · have : e = ⟨i, hi⟩ := Fin.ext (by simp; omega)
          rw [this] at heP; exact absurd hiP heP
    · rw [if_neg hiP] at a31
      have ec := exec_block O 2 3 [.nadd 30 6 29, .rload 9 30] (by simp [Plain]) va
      set vc := runB O [.nadd 30 6 29, .rload 9 30] va with hvc
      have cN : ∀ x, x ≠ 30 → vc.N x = va.N x := fun x a => by
        simp [hvc, runB, eff, Function.update_apply, a]
      have cR : ∀ y, y ≠ 9 → vc.R y = va.R y := fun y a => by
        simp [hvc, runB, eff, Function.update_apply, a]
      have c9 : vc.R 9 = w ⟨i, hi⟩ := by
        have h6 : va.N 6 = WB := by
          rw [aN 6 (by omega) (by omega), hS.fN 6 (by omega) (by omega) (by omega) (by omega)
            (by omega), h6]
        have h29 : va.N 29 = i := by rw [aN 29 (by omega) (by omega), hS.n29]
        simp [hvc, runB, eff, Function.update_apply, h6, h29]
        rw [aR, hS.fR _ (by omega) (by omega), hwt i hi]
      have c2 : vc.N 2 = 0 := by rw [cN 2 (by omega), a2]
      have c3 : vc.N 3 = 1 := by rw [cN 3 (by omega), a3]
      have c0 : vc.R 0 = 0 := by
        rw [cR 0 (by omega), aR, hS.fR 0 (by omega) (by omega), hr0]
      have c29 : vc.N 29 = i := by rw [cN 29 (by omega), aN 29 (by omega) (by omega), hS.n29]
      have h28 : vc.N 28 = v.N 28 := by rw [cN 28 (by omega), aN 28 (by omega) (by omega)]
      -- the update block result
      have upd : ∀ (l : List Instr), (l = [.nadd 27 29 2, .radd 8 9 0, .nconst 28 1] ∨
          l = [.nadd 27 29 2, .radd 8 9 0]) →
          (runB O l vc).N 27 = i ∧ (runB O l vc).R 8 = w ⟨i, hi⟩ ∧
          (∀ x, x ≠ 27 → x ≠ 28 → (runB O l vc).N x = vc.N x) ∧
          (∀ y, y ≠ 8 → (runB O l vc).R y = vc.R y) := by
        intro l hl
        rcases hl with rfl | rfl
        · refine ⟨by simp [runB, eff, Function.update_apply, c29, c2],
            by simp [runB, eff, Function.update_apply, c9, c0], fun x a b => by
              simp [runB, eff, Function.update_apply, a, b], fun y a => by
              simp [runB, eff, Function.update_apply, a]⟩
        · refine ⟨by simp [runB, eff, Function.update_apply, c29, c2],
            by simp [runB, eff, Function.update_apply, c9, c0], fun x a b => by
              simp [runB, eff, Function.update_apply, a], fun y a => by
              simp [runB, eff, Function.update_apply, a]⟩
      have hnotlt : ¬ va.N 31 < va.N 3 → False := fun h => h (by rw [a31, a3]; omega)
      rcases hS.st with ⟨hf, hall⟩ | ⟨hf, hb, hnP, hR8, hmax⟩
      · -- first unprocessed element
        set l := [Instr.nadd 27 29 2, .radd 8 9 0, .nconst 28 1] with hl
        have ed := exec_block O 2 3 l (by simp [hl, Plain]) vc
        obtain ⟨d27, d8, dN, dR⟩ := upd l (Or.inl rfl)
        have d28 : (runB O l vc).N 28 = 1 := by simp [hl, runB, eff, Function.update_apply]
        refine ⟨runB O l vc, _, Exec.iteN_t 31 3 _ skip va _ _ (by rw [a31, a3]; omega)
          (exec_seqs2 ec (Exec.iteN_t 28 3 _ _ vc _ _ (by rw [h28, hf, c3]; omega) ed)),
          fun x a b c d => by rw [dN x a b, cN x c], fun y a b => by rw [dR y a, cR y b], ?_,
          by simp [hl]⟩
        right
        refine ⟨d28, by rw [d27]; exact hi, by simp only [d27]; exact hiP, by simp only [d27]; exact d8,
          fun e he heP => ?_⟩
        rw [d8]
        rcases Nat.lt_or_ge e.val i with h | h
        · exact absurd (hall e h) heP
        · have : e = ⟨i, hi⟩ := Fin.ext (by simp; omega)
          rw [this]
      · have hf' : ¬ vc.N 28 < vc.N 3 := by rw [h28, hf, c3]; omega
        have vc8 : vc.R 8 = v.R 8 := by rw [cR 8 (by omega), aR]
        have vc27 : vc.N 27 = v.N 27 := by rw [cN 27 (by omega), aN 27 (by omega) (by omega)]
        by_cases hlt : vc.R 8 < vc.R 9
        · set l := [Instr.nadd 27 29 2, .radd 8 9 0] with hl
          have ed := exec_block O 2 3 l (by simp [hl, Plain]) vc
          obtain ⟨d27, d8, dN, dR⟩ := upd l (Or.inr rfl)
          have dd2 : (runB O l vc).N 2 = 0 := by rw [dN 2 (by omega) (by omega), c2]
          have dd3 : (runB O l vc).N 3 = 1 := by rw [dN 3 (by omega) (by omega), c3]
          refine ⟨runB O l vc, _, Exec.iteN_t 31 3 _ skip va _ _ (by rw [a31, a3]; omega)
            (exec_seqs2 ec (Exec.iteN_f 28 3 _ _ vc _ _ hf' (Exec.iteR_t 8 9 _ _ vc _ _ hlt ed)
              (by rw [dd2, dd3]; omega))),
            fun x a b c d => by rw [dN x a b, cN x c], fun y a b => by rw [dR y a, cR y b], ?_,
            by simp [hl]⟩
          right
          have dd28 : (runB O l vc).N 28 = vc.N 28 := by simp [hl, runB, eff, Function.update_apply]
          refine ⟨by rw [dd28, h28, hf], by rw [d27]; exact hi,
            by simp only [d27]; exact hiP, by simp only [d27]; exact d8, fun e he heP => ?_⟩
          rw [d8]
          rcases Nat.lt_or_ge e.val i with h | h
          · have := hmax e h heP; rw [← vc8] at this; rw [c9] at hlt; linarith
          · have : e = ⟨i, hi⟩ := Fin.ext (by simp; omega)
            rw [this]
        · refine ⟨vc, _, Exec.iteN_t 31 3 _ skip va _ _ (by rw [a31, a3]; omega)
            (exec_seqs2 ec (Exec.iteN_f 28 3 _ _ vc _ _ hf' (Exec.iteR_f 8 9 _ _ vc _ _ hlt
              (Exec.skip vc) (by rw [c2, c3]; omega)) (by rw [c2, c3]; omega))),
            fun x a b c d => by rw [cN x c], fun y a b => by rw [cR y b], ?_, by simp⟩
          right
          refine ⟨by rw [h28, hf], by rw [vc27]; exact hb, by simp only [vc27]; exact hnP,
            by simp only [vc27, vc8]; exact hR8, fun e he heP => ?_⟩
          rw [vc8]
          rcases Nat.lt_or_ge e.val i with h | h
          · exact hmax e h heP
          · have : e = ⟨i, hi⟩ := Fin.ext (by simp; omega)
            rw [this]; rw [← vc8]; push_neg at hlt; rw [c9] at hlt; exact hlt
  obtain ⟨vd, td, ed, dN, dR, dst, htd⟩ := hmid
  have ef := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 29 29 3) vd trivial
  set vf := eff O (.nadd 29 29 3) vd with hvf
  have fN : ∀ x, x ≠ 29 → vf.N x = vd.N x := fun x a => by simp [hvf, eff, Function.update_apply, a]
  have fR : vf.R = vd.R := by simp [hvf, eff]
  refine ⟨vf, _, exec_seqs3 ea ed ef, ⟨?_, fun x a b c d f => ?_, fun y a b => ?_, ?_⟩, by
    simp at htd ⊢; omega⟩
  · have : vf.N 29 = vd.N 29 + vd.N 3 := by simp [hvf, eff]
    rw [this, dN 29 (by omega) (by omega) (by omega) (by omega), dN 3 (by omega) (by omega)
      (by omega) (by omega), aN 29 (by omega) (by omega), a3, hS.n29]
  · rw [fN x c, dN x a b d f, aN x d f, hS.fN x a b c d f]
  · rw [fR, dR y a b, aR, hS.fR y a b]
  · rw [fN 28 (by omega), fN 27 (by omega), fR]; exact dst


theorem scan_g (O : Oracle) (u : Mem) (hz0 : u.N 2 = 0) (hz1 : u.N 3 = 1) (h25 : u.N 25 = PB) (h6 : u.N 6 = WB) (hWB : 10 ≤ WB) (hPB : 32 ≤ PB)
    (hwt : ∀ e (h : e < m), u.R (WB + e) = w ⟨e, h⟩) (hr0 : u.R 0 = 0) (h13 : u.N 13 = m) (P : Finset (Fin m))
    (hP : Flg u PB P) (hPc : P.card < m) (h28 : u.N 28 = 0) (h29 : u.N 29 = 0) :
    ∃ u' t, Exec O 2 3 (whileN 29 13 scanBody) u u' t ∧
      (∀ x, x ≠ 27 → x ≠ 28 → x ≠ 29 → x ≠ 30 → x ≠ 31 → u'.N x = u.N x) ∧
      (∀ y, y ≠ 8 → y ≠ 9 → u'.R y = u.R y) ∧
      (∃ hb : u'.N 27 < m, (⟨u'.N 27, hb⟩ : Fin m) ∉ P ∧ u'.R 8 = w ⟨u'.N 27, hb⟩ ∧
        ∀ f, f ∉ P → w f ≤ u'.R 8) ∧ t ≤ m * 18 + 2 := by
  obtain ⟨u', t, e, hS, ht⟩ := for_rule O 2 3 29 13 scanBody 0 m 16 (SI w u P)
    (fun i v h => by
      rw [h.fN 2 (by omega) (by omega) (by omega) (by omega) (by omega),
        h.fN 3 (by omega) (by omega) (by omega) (by omega) (by omega), hz0, hz1]; omega)
    (fun i v h => by rw [h.n29]; simp)
    (fun i v h => by rw [h.fN 13 (by omega) (by omega) (by omega) (by omega) (by omega), h13]; simp)
    (fun i v hi h => sbody_g w O u hz0 hz1 h25 h6 hWB hPB hwt hr0 P hP i hi v h) 0 u (by omega)
    ⟨h29, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, Or.inl ⟨h28, fun e he => absurd he (by omega)⟩⟩
  refine ⟨u', t, e, hS.fN, hS.fR, ?_, by simpa using ht⟩
  rcases hS.st with ⟨_, hall⟩ | ⟨_, hb, hnP, hR8, hmax⟩
  · exfalso
    have : P = Finset.univ := Finset.eq_univ_of_forall (fun e => hall e e.2)
    rw [this, Finset.card_univ, Fintype.card_fin] at hPc
    omega
  · exact ⟨hb, hnP, hR8, fun f hf => hmax f f.2 hf⟩


end IC42

end

-- ===== Solutions/IC42V8.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2: the incidence vector of an arc in the residual -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P IC42 IC46

lemma addR (O : Oracle) (z : Mem) (h : z.N 19 ≠ 6) :
    (runB O [.rload 6 19, .radd 6 6 1, .rstore 19 6] z).N = z.N ∧
    (runB O [.rload 6 19, .radd 6 6 1, .rstore 19 6] z).R (z.N 19) = z.R (z.N 19) + z.R 1 ∧
    ∀ y, y ≠ 6 → y ≠ z.N 19 → (runB O [.rload 6 19, .radd 6 6 1, .rstore 19 6] z).R y = z.R y := by
  refine ⟨by simp [runB, eff], ?_, fun y a b => ?_⟩
  · simp only [runB, eff, Function.update_self]
    rw [Function.update_of_ne (by omega)]
  · simp only [runB, eff]
    rw [Function.update_of_ne b, Function.update_of_ne a, Function.update_of_ne a]

lemma subR (O : Oracle) (z : Mem) (h : z.N 19 ≠ 6) :
    (runB O [.rload 6 19, .rsub 6 6 1, .rstore 19 6] z).N = z.N ∧
    (runB O [.rload 6 19, .rsub 6 6 1, .rstore 19 6] z).R (z.N 19) = z.R (z.N 19) - z.R 1 ∧
    ∀ y, y ≠ 6 → y ≠ z.N 19 → (runB O [.rload 6 19, .rsub 6 6 1, .rstore 19 6] z).R y = z.R y := by
  refine ⟨by simp [runB, eff], ?_, fun y a b => ?_⟩
  · simp only [runB, eff, Function.update_self]
    rw [Function.update_of_ne (by omega)]
  · simp only [runB, eff]
    rw [Function.update_of_ne b, Function.update_of_ne a, Function.update_of_ne a]

lemma incL_eq : incL = [.nadd 30 33 27, .nload 31 30, .nadd 30 34 27, .nload 37 30, .nadd 19 9 37] ++
    [.rload 6 19, .radd 6 6 1, .rstore 19 6] ++ [.nadd 19 9 31] ++
    [.rload 6 19, .rsub 6 6 1, .rstore 19 6] := rfl

theorem incL_spec (O : Oracle) (z : Mem) (RR TB HB b tlv hdv : ℕ) (h9 : z.N 9 = RR)
    (h33 : z.N 33 = TB) (h34 : z.N 34 = HB) (h27 : z.N 27 = b) (htlz : z.N (TB + b) = tlv)
    (hhdz : z.N (HB + b) = hdv) (hTB : 47 ≤ TB) (hHB : 47 ≤ HB) (hRR : 8 ≤ RR) (h1 : z.R 1 = 1) :
    (∀ x, x ≠ 30 → x ≠ 31 → x ≠ 37 → x ≠ 19 → (runB O incL z).N x = z.N x) ∧
    (∀ t, (runB O incL z).R (RR + t) =
      z.R (RR + t) + (if t = hdv then 1 else 0) - (if t = tlv then 1 else 0)) ∧
    (∀ y, y ≠ 6 → y ≠ RR + hdv → y ≠ RR + tlv → (runB O incL z).R y = z.R y) := by
  rw [incL_eq, runB_append, runB_append, runB_append]
  set z1 := runB O [.nadd 30 33 27, .nload 31 30, .nadd 30 34 27, .nload 37 30, .nadd 19 9 37] z
    with hz1
  have q1 : z1.N 19 = RR + hdv ∧ z1.N 31 = tlv ∧ z1.N 9 = RR := by
    simp only [hz1, runB, eff]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    rw [h33, h27, h34, h9]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    rw [hhdz, htlz]; exact ⟨rfl, rfl, trivial⟩
  have g1 : ∀ x, x ≠ 30 → x ≠ 31 → x ≠ 37 → x ≠ 19 → z1.N x = z.N x := fun x a b c d => by
    simp only [hz1, runB, eff]; simp (disch := omega) only [Function.update_of_ne]
  have R1 : z1.R = z.R := by simp [hz1, runB, eff]
  obtain ⟨a1, a2, a3⟩ := addR O z1 (by rw [q1.1]; omega)
  set z2 := runB O [.rload 6 19, .radd 6 6 1, .rstore 19 6] z1 with hz2
  set z3 := runB O [.nadd 19 9 31] z2 with hz3
  have b19 : z3.N 19 = RR + tlv := by
    simp only [hz3, runB, eff, Function.update_self]; rw [a1, q1.2.2, q1.2.1]
  have bN : ∀ x, x ≠ 19 → z3.N x = z2.N x := fun x a => by
    simp only [hz3, runB, eff]; rw [Function.update_of_ne a]
  have bR : z3.R = z2.R := by simp [hz3, runB, eff]
  obtain ⟨c1, c2, c3⟩ := subR O z3 (by rw [b19]; omega)
  set z4 := runB O [.rload 6 19, .rsub 6 6 1, .rstore 19 6] z3 with hz4
  have z2R1 : z2.R 1 = 1 := by rw [a3 1 (by omega) (by rw [q1.1]; omega), R1, h1]
  rw [q1.1] at a2 a3
  rw [b19] at c2 c3
  refine ⟨fun x a b c d => ?_, fun t => ?_, fun y a b c => ?_⟩
  · rw [c1, bN x d, a1, g1 x a b c d]
  · by_cases ht : t = tlv
    · subst ht
      rw [c2, bR, z2R1]
      by_cases hh : t = hdv
      · subst hh; rw [a2, R1, h1]; simp
      · rw [a3 _ (by omega) (by omega), R1]; simp [hh]
    · rw [c3 _ (by omega) (by omega), bR]
      by_cases hh : t = hdv
      · subst hh; rw [a2, R1, h1]; simp [ht]
      · rw [a3 _ (by omega) (by omega), R1]; simp [hh, ht]
  · rw [c3 y a c, bR, a3 y a b, R1]

end IC42P

end

-- ===== Solutions/IC42V9.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2: one round of the greedy algorithm -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P IC42 IC46 IC33 CombOpt.MatroidPolytope

lemma ggs_keep {d UBa RRa K : ℕ} (hK : UBa + K * d ≤ RRa) {s s' : Mem} {cnt : ℕ}
    {V : Submodule ℝ (Fin d → ℝ)} (hG : GGS d UBa RRa s cnt V) (hcnt : cnt ≤ K)
    (hN : ∀ x, (x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11) → s'.N x = s.N x)
    (hR : ∀ y, (y ≤ 1 ∨ (UBa ≤ y ∧ y < RRa)) → s'.R y = s.R y) : GGS d UBa RRa s' cnt V := by
  have hUf : ∀ j < cnt, GUf d UBa s' j = GUf d UBa s j :=
    guf_congr hK cnt hcnt (fun y h1 h2 => hR y (Or.inr ⟨h1, h2⟩))
  exact ⟨gl_keep hG.lay (fun x hx => hN x (by omega)) (fun y hy => hR y (Or.inl hy)),
    by rw [hN 10 (by omega), hG.c10], by rw [hN 11 (by omega), hG.c11], ortho_congr hUf hG.orth,
    by rw [spanU_congr hUf, hG.sp]⟩

variable {n m A sv tv : ℕ} {tl hd : ℕ → ℕ} {w : ℕ → ℝ}

/-- the arcs with a positive `D` flag -/
def Dset (m : ℕ) (dv : ℕ → ℕ) : Finset (Fin m) := Finset.univ.filter (fun e => 0 < dv e.val)

/-- the weights on `Fin m` -/
def cw (m : ℕ) (w : ℕ → ℝ) : Fin m → ℝ := fun e => w e.val

lemma linI_insert (G : Digraph (Fin n) (Fin m)) (D J : Finset (Fin m)) (hJ : LinI (inc G) D J)
    (b : Fin m) (hb : b ∉ J) :
    LinI (inc G) D (insert b J) ↔ b ∈ D ∧ inc G b ∉ Submodule.span ℝ (inc G '' (J : Set (Fin m))) := by
  unfold LinI
  rw [Finset.insert_subset_iff, Finset.coe_insert, linearIndepOn_insert (by exact_mod_cast hb)]
  exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, hJ.1⟩, hJ.2, h.2⟩⟩

lemma span_inc_insert (G : Digraph (Fin n) (Fin m)) (J : Finset (Fin m)) (b : Fin m) :
    Submodule.span ℝ (inc G '' ((insert b J : Finset (Fin m)) : Set (Fin m))) =
      Submodule.span ℝ (inc G '' (J : Set (Fin m))) ⊔ Submodule.span ℝ {inc G b} := by
  rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]

/-- the greedy invariant after `r` rounds -/
structure GI (G : Digraph (Fin n) (Fin m)) (dv : ℕ → ℕ) (r : ℕ) (u : Mem) : Prop where
  n26 : u.N 26 = r
  lay : Lay n m A sv tv tl hd w u
  df : ∀ e < m, u.N (DBa n m A + e) = dv e
  st : ∃ (P J : Finset (Fin m)) (cnt : ℕ), P.card = r ∧ GInvA (LinI (inc G) (Dset m dv)) (cw m w) P J ∧
    cnt ≤ J.card ∧
    GGS n (m + 16 + m) (RRa n m) u cnt (Submodule.span ℝ (inc G '' (J : Set (Fin m)))) ∧
    Flg u (PBa n m A) P ∧ Flg u (JBa n m A) J

theorem tryArc_spec (O : Oracle) (G : Digraph (Fin n) (Fin m)) (dv : ℕ → ℕ)
    (htl : ∀ e : Fin m, tl e.val = (G.tail e).val) (hhd : ∀ e : Fin m, hd e.val = (G.head e).val)
    (u3 : Mem) (b : Fin m) (hL3 : Lay n m A sv tv tl hd w u3) (h27 : u3.N 27 = b.val)
    (J : Finset (Fin m)) (cnt : ℕ) (hcnt : cnt ≤ J.card) (hJm : J.card < m)
    (hJ : LinI (inc G) (Dset m dv) J) (hbJ : b ∉ J) (hbD : b ∈ Dset m dv)
    (hG : GGS n (m + 16 + m) (RRa n m) u3 cnt (Submodule.span ℝ (inc G '' (J : Set (Fin m)))))
    (hFJ : Flg u3 (JBa n m A) J) :
    ∃ u4 t4 J' cnt', Exec O 2 3 tryArc u3 u4 t4 ∧
      ((J' = J ∧ ¬ LinI (inc G) (Dset m dv) (insert b J)) ∨
        (J' = insert b J ∧ LinI (inc G) (Dset m dv) (insert b J))) ∧ cnt' ≤ J'.card ∧
      GGS n (m + 16 + m) (RRa n m) u4 cnt' (Submodule.span ℝ (inc G '' (J' : Set (Fin m)))) ∧
      Flg u4 (JBa n m A) J' ∧
      (∀ x, x ≠ 10 → x ≠ 11 → ¬ (16 ≤ x ∧ x ≤ 23) → x ≠ 30 → x ≠ 31 → x ≠ 37 →
        x ≠ JBa n m A + b.val → u4.N x = u3.N x) ∧
      (∀ y, (y ≤ 1 ∨ (m + 16 ≤ y ∧ y < m + 16 + m)) → u4.R y = u3.R y) ∧
      t4 ≤ cnt * (n * 28 + 21) + n * 22 + 36 := by
  have hA := hL3.ha
  have hn1 := hL3.hn
  have hRR : RRa n m = m + 16 + m + m * n := rfl
  have hJB : JBa n m A = A + 50 + m + m + n * n + m := rfl
  have hA64 : 64 ≤ A := by omega
  have hK : m + 16 + m + m * n ≤ RRa n m := le_of_eq hRR.symm
  have hUB : 8 ≤ m + 16 + m := by omega
  have hcm : cnt ≤ m := by omega
  -- p1
  have ep1 := exec_block O 2 3 [.nadd 21 9 2] (by simp [Plain]) u3
  set p1 := runB O [.nadd 21 9 2] u3 with hp1
  have P1N : ∀ x, x ≠ 21 → p1.N x = u3.N x := fun x a => by
    simp only [hp1, runB, eff]; rw [Function.update_of_ne a]
  have P1R : p1.R = u3.R := by simp [hp1, runB, eff]
  have p1_21 : p1.N 21 = RRa n m := by simp [hp1, runB, eff, hL3.rr, hL3.z0]
  -- zero
  obtain ⟨p2, tz, ez, zv, zR, zN, htz⟩ := zero_spec (m := n) O p1 (by rw [P1N 2 (by omega), hL3.z0])
    (by rw [P1N 3 (by omega), hL3.z1]) (by rw [P1N 4 (by omega), hL3.d4]) (by rw [P1R, hL3.r0])
    (RRa n m) p1_21 (by omega)
  have p2N : ∀ x, x ≠ 18 → x ≠ 19 → x ≠ 21 → p2.N x = u3.N x := fun x a c d => by
    rw [zN x a c, P1N x d]
  have p2R : ∀ y, y < RRa n m → p2.R y = u3.R y := fun y hy => by rw [zR y (Or.inl hy), P1R]
  -- incidence vector
  obtain ⟨iN, iR, iR'⟩ := incL_spec O p2 (RRa n m) (A + 50) (A + 50 + m) b.val (tl b.val) (hd b.val)
    (by rw [p2N 9 (by omega) (by omega) (by omega), hL3.rr])
    (by rw [p2N 33 (by omega) (by omega) (by omega), hL3.tb])
    (by rw [p2N 34 (by omega) (by omega) (by omega), hL3.hb])
    (by rw [p2N 27 (by omega) (by omega) (by omega), h27])
    (by rw [p2N _ (by omega) (by omega) (by omega), hL3.tl _ b.2])
    (by rw [p2N _ (by omega) (by omega) (by omega), hL3.hd _ b.2]) (by omega) (by omega) (by omega)
    (by rw [p2R 1 (by omega), hL3.r1])
  have ep3 := exec_block O 2 3 incL (by simp [incL, Plain]) p2
  set p3 := runB O incL p2 with hp3
  have hv3 : IC33P.vec n p3 (RRa n m) = inc G b := by
    funext t
    simp only [IC33P.vec, inc, IC41.coef]
    rw [iR, zv t t.2, htl b, hhd b]
    have e1 : (t.val = (G.head b).val) ↔ (G.head b = t) := by rw [Fin.ext_iff, eq_comm]
    have e2 : (t.val = (G.tail b).val) ↔ (G.tail b = t) := by rw [Fin.ext_iff, eq_comm]
    by_cases h1 : G.head b = t <;> by_cases h2 : G.tail b = t <;> simp [h1, h2, e1, e2]
  have p3N : ∀ x, x ≠ 18 → x ≠ 19 → x ≠ 21 → x ≠ 30 → x ≠ 31 → x ≠ 37 → p3.N x = u3.N x :=
    fun x a c d f g h => by rw [iN x f g h c, p2N x a c d]
  have p3R : ∀ y, y ≠ 6 → y < RRa n m → p3.R y = u3.R y := fun y a c => by
    rw [iR' y a (by omega) (by omega), p2R y c]
  have hG3 : GGS n (m + 16 + m) (RRa n m) p3 cnt (Submodule.span ℝ (inc G '' (J : Set (Fin m)))) :=
    ggs_keep hK hG hcm (fun x hx => p3N x (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)) (fun y hy => p3R y (by omega) (by omega))
  obtain ⟨s1, t1, s2, t2, er, et, hGs2, hfl, hRF2, hN2, ht12⟩ := grt_spec hUB hK O p3 cnt _ hG3 hcm
  rw [hv3] at hfl
  have s2N : ∀ x, ¬ (16 ≤ x ∧ x ≤ 23) → x ≠ 30 → x ≠ 31 → x ≠ 37 → s2.N x = u3.N x :=
    fun x a c d f => by
      rw [hN2 x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        p3N x (by omega) (by omega) (by omega) c d f]
  have s2R : ∀ y, (y ≤ 1 ∨ (m + 16 ≤ y ∧ y < m + 16 + m)) → s2.R y = u3.R y := fun y hy => by
    rw [hRF2 y (by omega) (Or.inl (by omega)), p3R y (by omega) (by omega)]
  have hLs2 := hGs2.lay
  rcases hfl with ⟨h23, hmem⟩ | ⟨h23, hnm, hres⟩
  · have hnI : ¬ LinI (inc G) (Dset m dv) (insert b J) := fun h =>
      ((linI_insert G _ J hJ b hbJ).1 h).2 hmem
    refine ⟨s2, _, J, cnt, ex6 ep1 ez ep3 er et (Exec.iteN_f 2 23 _ skip s2 s2 0
        (by rw [hLs2.z0, h23]; omega) (Exec.skip _) (by rw [hLs2.z0, hLs2.z1]; omega)),
      Or.inl ⟨rfl, hnI⟩, hcnt, hGs2, fun e => ?_, fun x a c d f g h _ => s2N x d f g h, s2R, ?_⟩
    · rw [s2N _ (by omega) (by omega) (by omega) (by omega)]; exact hFJ e
    · simp [incL] at htz ht12 ⊢; omega
  · have hIn : LinI (inc G) (Dset m dv) (insert b J) := (linI_insert G _ J hJ b hbJ).2 ⟨hbD, hnm⟩
    obtain ⟨s4, t4', e4', hG4, hR4, hN4, ht4'⟩ := gapp_gs hUB hK O s2 cnt _ hGs2 (by omega) _ hnm hres
    have s4N : ∀ x, x ≠ 10 → x ≠ 11 → ¬ (16 ≤ x ∧ x ≤ 23) → x ≠ 30 → x ≠ 31 → x ≠ 37 →
        s4.N x = u3.N x := fun x a c d f g h => by
      rw [hN4 x a c (by omega) (by omega) (by omega) (by omega) (by omega), s2N x d f g h]
    have hL4 := hG4.lay
    have ep5 := exec_block O 2 3 [.nadd 30 24 27, .nstore 30 3] (by simp [Plain]) s4
    set s5 := runB O [.nadd 30 24 27, .nstore 30 3] s4 with hs5
    have s4_27 : s4.N 27 = b.val := by
      rw [s4N 27 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h27]
    have s4_24 : s4.N 24 = JBa n m A := by
      rw [s4N 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hL3.jb]
    have N5 : ∀ x, x ≠ 30 → x ≠ JBa n m A + b.val → s5.N x = s4.N x := fun x a c => by
      simp only [hs5, runB, eff]
      rw [Function.update_self, s4_24, s4_27, Function.update_of_ne c, Function.update_of_ne a]
    have N5b : s5.N (JBa n m A + b.val) = 1 := by
      simp only [hs5, runB, eff]
      rw [Function.update_self, s4_24, s4_27, Function.update_self, Function.update_of_ne (by omega),
        hL4.z1]
    have R5 : s5.R = s4.R := by simp [hs5, runB, eff]
    refine ⟨s5, _, insert b J, cnt + 1, ex6 ep1 ez ep3 er et (Exec.iteN_t 2 23 _ skip s2 s5 _
        (by rw [hLs2.z0, h23]; omega) (exec_seqs2 e4' ep5)),
      Or.inr ⟨rfl, hIn⟩, by rw [Finset.card_insert_of_notMem hbJ]; omega, ?_, fun e => ?_,
      fun x a c d f g h i => ?_, fun y hy => ?_, ?_⟩
    · rw [span_inc_insert]
      exact ggs_keep hK hG4 (by omega)
        (fun x hx => N5 x (by omega) (by omega)) (fun y _ => by rw [R5])
    · by_cases he : e = b
      · rw [he, N5b]; simp
      · rw [N5 _ (by omega) (fun h => he (Fin.ext (by omega))),
          s4N _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hFJ e]
        simp [he]
    · rw [N5 x f i, s4N x a c d f g h]
    · rw [R5, hR4 y (by omega) (Or.inl (by omega)), s2R y hy]
    · simp [incL] at htz ht12 ht4' ⊢; omega

theorem gbody_spec (O : Oracle) (G : Digraph (Fin n) (Fin m)) (dv : ℕ → ℕ)
    (htl : ∀ e : Fin m, tl e.val = (G.tail e).val) (hhd : ∀ e : Fin m, hd e.val = (G.head e).val)
    (r : ℕ) (hr : r < m) (u : Mem)
    (hI : GI (A := A) (sv := sv) (tv := tv) (tl := tl) (hd := hd) (w := w) G dv r u) :
    ∃ u' t, Exec O 2 3 gBody u u' t ∧
      GI (A := A) (sv := sv) (tv := tv) (tl := tl) (hd := hd) (w := w) G dv (r + 1) u' ∧
      t ≤ m * (n * 28 + 40) + n * 22 + 80 := by
  obtain ⟨P, J, cnt, hPc, hGI, hcnt, hG, hFP, hFJ⟩ := hI.st
  have hL := hI.lay
  have hA := hL.ha
  have hn1 := hL.hn
  have hJB : JBa n m A = A + 50 + m + m + n * n + m := rfl
  have hPB : PBa n m A = A + 50 + m + m + n * n + m + m := rfl
  have hDB : DBa n m A = A + 50 + m + m + n * n := rfl
  have hA64 : 64 ≤ A := by omega
  have hJP : J.card ≤ r := hPc ▸ Finset.card_le_card hGI.sub
  have hK : m + 16 + m + m * n ≤ RRa n m := le_of_eq rfl
  have hcm : cnt ≤ m := by omega
  have hdown : ∀ X Y : Finset (Fin m), X ⊆ Y → LinI (inc G) (Dset m dv) Y →
      LinI (inc G) (Dset m dv) X := fun X Y h hY => ⟨h.trans hY.1, hY.2.mono (by exact_mod_cast h)⟩
  -- step 1
  have e1 := exec_block O 2 3 [.nconst 28 0, .nconst 29 0] (by simp [Plain]) u
  set u1 := runB O [.nconst 28 0, .nconst 29 0] u with hu1
  have N1 : ∀ x, x ≠ 28 → x ≠ 29 → u1.N x = u.N x := fun x a c => by
    simp only [hu1, runB, eff]; rw [Function.update_of_ne c, Function.update_of_ne a]
  have R1 : u1.R = u.R := by simp [hu1, runB, eff]
  have u1_28 : u1.N 28 = 0 := by
    simp only [hu1, runB, eff]; rw [Function.update_of_ne (by omega), Function.update_self]
  have u1_29 : u1.N 29 = 0 := by simp only [hu1, runB, eff]; rw [Function.update_self]
  -- step 2: scan
  obtain ⟨u2, t2, e2, N2, R2, ⟨hb, hbP, hR8, hmax⟩, ht2⟩ := scan_g (cw m w) O u1
    (by rw [N1 2 (by omega) (by omega), hL.z0]) (by rw [N1 3 (by omega) (by omega), hL.z1])
    (by rw [N1 25 (by omega) (by omega), hL.pb]) (by rw [N1 6 (by omega) (by omega), hL.wb])
    (by omega) (by omega) (fun e he => by rw [R1, hL.wt e he]; rfl) (by rw [R1, hL.r0])
    (by rw [N1 13 (by omega) (by omega), hL.m13]) P (fun e => by
      rw [N1 _ (by omega) (by omega)]; exact hFP e) (by omega) u1_28 u1_29
  set b : Fin m := ⟨u2.N 27, hb⟩ with hbdef
  have N2u : ∀ x, x ≠ 27 → x ≠ 28 → x ≠ 29 → x ≠ 30 → x ≠ 31 → u2.N x = u.N x :=
    fun x a c d f g => by rw [N2 x a c d f g, N1 x c d]
  have R2u : ∀ y, y ≠ 8 → y ≠ 9 → u2.R y = u.R y := fun y a c => by rw [R2 y a c, R1]
  -- step 3: mark `b`
  have e3 := exec_block O 2 3 [.nadd 30 25 27, .nstore 30 3] (by simp [Plain]) u2
  set u3 := runB O [.nadd 30 25 27, .nstore 30 3] u2 with hu3
  have u2_25 : u2.N 25 = PBa n m A := by
    rw [N2u 25 (by omega) (by omega) (by omega) (by omega) (by omega), hL.pb]
  have u2_27 : u2.N 27 = b.val := rfl
  have u2_3 : u2.N 3 = 1 := by rw [N2u 3 (by omega) (by omega) (by omega) (by omega) (by omega), hL.z1]
  have N3 : ∀ x, x ≠ 30 → x ≠ PBa n m A + b.val → u3.N x = u2.N x := fun x a c => by
    simp only [hu3, runB, eff]
    rw [Function.update_self, u2_25, u2_27, Function.update_of_ne c, Function.update_of_ne a]
  have N3b : u3.N (PBa n m A + b.val) = 1 := by
    simp only [hu3, runB, eff]
    rw [Function.update_self, u2_25, u2_27, Function.update_self, Function.update_of_ne (by omega), u2_3]
  have R3 : u3.R = u2.R := by simp [hu3, runB, eff]
  have N3u : ∀ x, x ≠ 27 → x ≠ 28 → x ≠ 29 → x ≠ 30 → x ≠ 31 → x ≠ PBa n m A + b.val →
      u3.N x = u.N x := fun x a c d f g h => by rw [N3 x f h, N2u x a c d f g]
  have hFP3 : Flg u3 (PBa n m A) (insert b P) := by
    intro e
    by_cases he : e = b
    · rw [he, N3b]; simp
    · rw [N3u _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun h => he (Fin.ext (by omega))), hFP e]
      simp [he]
  have hFJ3 : Flg u3 (JBa n m A) J := fun e => by
    rw [N3u _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hFJ e
  have hL3 : Lay n m A sv tv tl hd w u3 := lay_keep hL
    (fun x hx => by unfold LayN at hx
                    exact N3u x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun y hy => by rw [R3, R2u y (by omega) (by omega)])
    (fun y h1 h2 => N3u y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hG3 : GGS n (m + 16 + m) (RRa n m) u3 cnt (Submodule.span ℝ (inc G '' (J : Set (Fin m)))) :=
    ggs_keep hK hG hcm (fun x hx => N3u x (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)) (fun y hy => by rw [R3, R2u y (by omega) (by omega)])
  have u3_27 : u3.N 27 = b.val := by rw [N3 27 (by omega) (by omega)]
  have u3R0 : u3.R 0 = 0 := by rw [R3, R2u 0 (by omega) (by omega), hL.r0]
  have u3R8 : u3.R 8 = cw m w b := by rw [R3, hR8]
  have hbJ : b ∉ J := fun h => hbP (hGI.sub h)
  have hmax' : ∀ f, f ∉ P → cw m w f ≤ cw m w b := fun f hf => hR8 ▸ hmax f hf
  -- step 4
  have hstep4 : ∃ u4 t4 J' cnt', Exec O 2 3 (iteR 0 8 (seqs [block [.nadd 30 36 27, .nload 31 30],
      iteN 2 31 tryArc skip]) skip) u3 u4 t4 ∧
      GInvA (LinI (inc G) (Dset m dv)) (cw m w) (insert b P) J' ∧ cnt' ≤ J'.card ∧
      GGS n (m + 16 + m) (RRa n m) u4 cnt' (Submodule.span ℝ (inc G '' (J' : Set (Fin m)))) ∧
      Flg u4 (JBa n m A) J' ∧
      (∀ x, x ≠ 10 → x ≠ 11 → ¬ (16 ≤ x ∧ x ≤ 23) → x ≠ 30 → x ≠ 31 → x ≠ 37 →
        x ≠ JBa n m A + b.val → u4.N x = u3.N x) ∧
      (∀ y, (y ≤ 1 ∨ (m + 16 ≤ y ∧ y < m + 16 + m)) → u4.R y = u3.R y) ∧
      t4 ≤ m * (n * 28 + 21) + n * 22 + 44 := by
    by_cases hpos : 0 < cw m w b
    swap
    · exact ⟨u3, 0 + 2, J, cnt, Exec.iteR_f 0 8 _ skip u3 u3 0 (by rw [u3R0, u3R8]; exact hpos)
        (Exec.skip _) (by rw [hL3.z0, hL3.z1]; omega),
        ginv_skip _ _ hdown hGI hbP (fun h => absurd h hpos), hcnt, hG3, hFJ3,
        fun _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl, by omega⟩
    have ea := exec_block O 2 3 [.nadd 30 36 27, .nload 31 30] (by simp [Plain]) u3
    set q := runB O [.nadd 30 36 27, .nload 31 30] u3 with hq
    have qN : ∀ x, x ≠ 30 → x ≠ 31 → q.N x = u3.N x := fun x a c => by
      simp only [hq, runB, eff]; rw [Function.update_of_ne c, Function.update_of_ne a]
    have qR : q.R = u3.R := by simp [hq, runB, eff]
    have u3_36 : u3.N 36 = DBa n m A := hL3.db
    have q31 : q.N 31 = dv b.val := by
      simp only [hq, runB, eff]
      rw [Function.update_self, Function.update_self, u3_36, u3_27, Function.update_of_ne (by omega),
        N3u _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hI.df _ b.2]
    have hLq : Lay n m A sv tv tl hd w q := lay_keep hL3
      (fun x hx => by unfold LayN at hx; exact qN x (by omega) (by omega)) (fun y _ => by rw [qR])
      (fun y h1 h2 => qN y (by omega) (by omega))
    have hGq : GGS n (m + 16 + m) (RRa n m) q cnt (Submodule.span ℝ (inc G '' (J : Set (Fin m)))) :=
      ggs_keep hK hG3 hcm (fun x hx => qN x (by omega) (by omega)) (fun y _ => by rw [qR])
    by_cases hdpos : 0 < dv b.val
    swap
    · have hbD : b ∉ Dset m dv := by simp [Dset, hdpos]
      refine ⟨q, _, J, cnt, Exec.iteR_t 0 8 _ skip u3 q _ (by rw [u3R0, u3R8]; exact hpos)
          (exec_seqs2 ea (Exec.iteN_f 2 31 tryArc skip q q 0 (by rw [hLq.z0, q31]; omega)
            (Exec.skip _) (by rw [hLq.z0, hLq.z1]; omega))),
        ginv_skip _ _ hdown hGI hbP (fun _ h => hbD (h.1 (Finset.mem_insert_self b J))), hcnt, hGq,
        fun e => by rw [qN _ (by omega) (by omega)]; exact hFJ3 e,
        fun x _ _ _ f g _ _ => qN x f g, fun y _ => by rw [qR], by simp⟩
    have hbD : b ∈ Dset m dv := by simp [Dset, hdpos]
    obtain ⟨u4, t4, J', cnt', e4, hJ', hc', hG4, hFJ4, hN4, hR4, ht4⟩ :=
      tryArc_spec O G dv htl hhd q b hLq (by rw [qN 27 (by omega) (by omega), u3_27]) J cnt hcnt
        (by omega) hGI.indep hbJ hbD hGq (fun e => by rw [qN _ (by omega) (by omega)]; exact hFJ3 e)
    refine ⟨u4, _, J', cnt', Exec.iteR_t 0 8 _ skip u3 u4 _ (by rw [u3R0, u3R8]; exact hpos)
        (exec_seqs2 ea (Exec.iteN_t 2 31 tryArc skip q u4 _ (by rw [hLq.z0, q31]; omega) e4)),
      ?_, hc', hG4, hFJ4, fun x a c d f g h i => by rw [hN4 x a c d f g h i, qN x f g],
      fun y hy => by rw [hR4 y hy, qR], ?_⟩
    · rcases hJ' with ⟨rfl, hn⟩ | ⟨rfl, hy⟩
      · exact ginv_skip _ _ hdown hGI hbP (fun _ => hn)
      · exact ginv_add _ _ hdown hGI hbP hmax' hpos hy
    · have : cnt * (n * 28 + 21) ≤ m * (n * 28 + 21) := Nat.mul_le_mul_right _ hcm
      simp at ht4 ⊢; omega
  obtain ⟨u4, t4, J', cnt', e4, hGI4, hc4, hG4, hFJ4, hN4, hR4, ht4⟩ := hstep4
  have N4u : ∀ x, x ≠ 10 → x ≠ 11 → ¬ (16 ≤ x ∧ x ≤ 23) → x ≠ 27 → x ≠ 28 → x ≠ 29 → x ≠ 30 →
      x ≠ 31 → x ≠ 37 → x ≠ JBa n m A + b.val → x ≠ PBa n m A + b.val → u4.N x = u.N x :=
    fun x a c d f g h i j k l o => by rw [hN4 x a c d i j k l, N3u x f g h i j o]
  -- step 5
  have e5 := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 26 26 3) u4 trivial
  set u5 := eff O (.nadd 26 26 3) u4 with hu5
  have N5 : ∀ x, x ≠ 26 → u5.N x = u4.N x := fun x a => by
    simp only [hu5, eff]; rw [Function.update_of_ne a]
  have R5 : u5.R = u4.R := by simp [hu5, eff]
  have N5u : ∀ x, x ≠ 10 → x ≠ 11 → ¬ (16 ≤ x ∧ x ≤ 23) → x ≠ 26 → x ≠ 27 → x ≠ 28 → x ≠ 29 →
      x ≠ 30 → x ≠ 31 → x ≠ 37 → x ≠ JBa n m A + b.val → x ≠ PBa n m A + b.val → u5.N x = u.N x :=
    fun x a c d f g h i j k l o p => by rw [N5 x f, N4u x a c d g h i j k l o p]
  have R5u : ∀ y, (y ≤ 1 ∨ (m + 16 ≤ y ∧ y < m + 16 + m)) → u5.R y = u.R y := fun y hy => by
    rw [R5, hR4 y hy, R3, R2u y (by omega) (by omega)]
  have hc' : cnt' ≤ m := by
    have := Finset.card_le_univ J'; simp at this; omega
  refine ⟨u5, _, exec_seqs5 e1 e2 e3 e4 e5, ⟨?_, ?_, fun e he => ?_, ⟨insert b P, J', cnt', ?_, hGI4, hc4,
    ggs_keep hK hG4 hc' (fun x hx => N5 x (by omega)) (fun y _ => by rw [R5]),
    fun e => ?_, fun e => by rw [N5 _ (by omega)]; exact hFJ4 e⟩⟩, ?_⟩
  · have : u5.N 26 = u4.N 26 + u4.N 3 := by simp [hu5, eff]
    rw [this, N4u 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega), N4u 3 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hI.n26, hL.z1]
  · exact lay_keep hL (fun x hx => by
      unfold LayN at hx
      exact N5u x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)) R5u
      (fun y h1 h2 => N5u y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega))
  · rw [N5u _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hI.df e he
  · rw [Finset.card_insert_of_notMem hbP, hPc]
  · rw [N5 _ (by omega), hN4 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)]; exact hFP3 e
  · have : m * (n * 28 + 40) = m * (n * 28 + 21) + 19 * m := by ring
    simp at ht2 ht4 ⊢; omega

end IC42P

end

-- ===== Solutions/IC42V10.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2: initialisation and the greedy phase -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P IC42 IC46 IC33 CombOpt.MatroidPolytope

variable {n m A sv tv : ℕ} {tl hd : ℕ → ℕ} {w : ℕ → ℝ}

lemma zblk (O : Oracle) (v : Mem) (J P i : ℕ) (h24 : v.N 24 = J) (h25 : v.N 25 = P) (h14 : v.N 14 = i)
    (h2 : v.N 2 = 0) (h3 : v.N 3 = 1) (hJ : 31 ≤ J) (hP : 31 ≤ P) (hJP : J ≠ P) :
    (∀ x, x ≠ 14 → x ≠ 30 → x ≠ J + i → x ≠ P + i →
      (runB O [.nadd 30 24 14, .nstore 30 2, .nadd 30 25 14, .nstore 30 2, .nadd 14 14 3] v).N x = v.N x) ∧
    (runB O [.nadd 30 24 14, .nstore 30 2, .nadd 30 25 14, .nstore 30 2, .nadd 14 14 3] v).N (J + i) = 0 ∧
    (runB O [.nadd 30 24 14, .nstore 30 2, .nadd 30 25 14, .nstore 30 2, .nadd 14 14 3] v).N (P + i) = 0 ∧
    (runB O [.nadd 30 24 14, .nstore 30 2, .nadd 30 25 14, .nstore 30 2, .nadd 14 14 3] v).N 14 = i + 1 ∧
    (runB O [.nadd 30 24 14, .nstore 30 2, .nadd 30 25 14, .nstore 30 2, .nadd 14 14 3] v).R = v.R := by
  refine ⟨fun x a b c d => ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [runB, eff, Function.update_apply, h24, h25, h14, h2, h3] <;> split_ifs <;> omega

structure ZI (u0 : Mem) (i : ℕ) (v : Mem) : Prop where
  n14 : v.N 14 = i
  fN : ∀ x, x ≠ 14 → x ≠ 30 → (x < JBa n m A ∨ JBa n m A + m + m ≤ x) → v.N x = u0.N x
  fR : v.R = u0.R
  z : ∀ e < i, v.N (JBa n m A + e) = 0 ∧ v.N (PBa n m A + e) = 0

theorem ginit_spec (O : Oracle) (G : Digraph (Fin n) (Fin m)) (dv : ℕ → ℕ) (u0 : Mem)
    (hL : Lay n m A sv tv tl hd w u0) (hdf : ∀ e < m, u0.N (DBa n m A + e) = dv e) :
    ∃ u' t, Exec O 2 3 ginit u0 u' t ∧
      GI (A := A) (sv := sv) (tv := tv) (tl := tl) (hd := hd) (w := w) G dv 0 u' ∧ t ≤ m * 7 + 6 := by
  have hA := hL.ha
  have hJB : JBa n m A = A + 50 + m + m + n * n + m := rfl
  have hPB : PBa n m A = A + 50 + m + m + n * n + m + m := rfl
  have hDB : DBa n m A = A + 50 + m + m + n * n := rfl
  have e0 := exec_block O 2 3 [.nconst 14 0] (by simp [Plain]) u0
  set v0 := runB O [.nconst 14 0] u0 with hv0
  have N0 : ∀ x, x ≠ 14 → v0.N x = u0.N x := fun x a => by
    simp only [hv0, runB, eff]; rw [Function.update_of_ne a]
  have R0 : v0.R = u0.R := by simp [hv0, runB, eff]
  obtain ⟨v1, t1, e1, hZ, ht1⟩ := for_rule O 2 3 14 13 _ 0 m 5
    (ZI (n := n) (m := m) (A := A) u0)
    (fun i v h => by
      rw [h.fN 2 (by omega) (by omega) (Or.inl (by omega)), h.fN 3 (by omega) (by omega)
        (Or.inl (by omega)), hL.z0, hL.z1]; omega)
    (fun i v h => by rw [h.n14]; simp)
    (fun i v h => by rw [h.fN 13 (by omega) (by omega) (Or.inl (by omega)), hL.m13]; simp)
    (fun i v hi h => by
      have h24 : v.N 24 = JBa n m A := by rw [h.fN 24 (by omega) (by omega) (Or.inl (by omega)), hL.jb]
      have h25 : v.N 25 = PBa n m A := by rw [h.fN 25 (by omega) (by omega) (Or.inl (by omega)), hL.pb]
      have h2 : v.N 2 = 0 := by rw [h.fN 2 (by omega) (by omega) (Or.inl (by omega)), hL.z0]
      have h3 : v.N 3 = 1 := by rw [h.fN 3 (by omega) (by omega) (Or.inl (by omega)), hL.z1]
      obtain ⟨zN, zJ, zP, z14, zR⟩ := zblk O v _ _ i h24 h25 h.n14 h2 h3 (by omega) (by omega)
        (by omega)
      refine ⟨_, _, exec_block O 2 3 _ (by simp [Plain]) v, ⟨z14, fun x a b c => ?_, by rw [zR, h.fR],
        fun e he => ?_⟩, by simp⟩
      · rw [zN x a b (by omega) (by omega), h.fN x a b c]
      · by_cases hei : e = i
        · subst hei; exact ⟨zJ, zP⟩
        · rw [zN _ (by omega) (by omega) (by omega) (by omega),
            zN _ (by omega) (by omega) (by omega) (by omega)]
          exact h.z e (by omega)) 0 v0 (by omega)
    ⟨by simp [hv0, runB, eff], fun x a _ _ => N0 x a, R0, fun e he => absurd he (by omega)⟩
  have e2 := exec_block O 2 3 [.nconst 10 0, .nadd 11 7 2, .nconst 26 0] (by simp [Plain]) v1
  set v2 := runB O [.nconst 10 0, .nadd 11 7 2, .nconst 26 0] v1 with hv2
  have N2 : ∀ x, x ≠ 10 → x ≠ 11 → x ≠ 26 → v2.N x = v1.N x := fun x a b c => by
    simp only [hv2, runB, eff]
    rw [Function.update_of_ne c, Function.update_of_ne b, Function.update_of_ne a]
  have R2 : v2.R = v1.R := by simp [hv2, runB, eff]
  have v2_10 : v2.N 10 = 0 := by
    simp only [hv2, runB, eff]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  have v2_26 : v2.N 26 = 0 := by simp only [hv2, runB, eff]; rw [Function.update_self]
  have v1N : ∀ x, x ≠ 14 → x ≠ 30 → (x < JBa n m A ∨ JBa n m A + m + m ≤ x) → v1.N x = u0.N x :=
    hZ.fN
  have v2_11 : v2.N 11 = m + 16 + m := by
    simp only [hv2, runB, eff]
    rw [Function.update_of_ne (by omega), Function.update_self, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), v1N 7 (by omega) (by omega) (Or.inl (by omega)),
      v1N 2 (by omega) (by omega) (Or.inl (by omega)), hL.ub, hL.z0, add_zero]
  have v2u : ∀ x, x ≠ 10 → x ≠ 11 → x ≠ 14 → x ≠ 26 → x ≠ 30 →
      (x < JBa n m A ∨ JBa n m A + m + m ≤ x) → v2.N x = u0.N x := fun x a b c d f g => by
    rw [N2 x a b d, v1N x c f g]
  have hL2 : Lay n m A sv tv tl hd w v2 := lay_keep hL
    (fun x hx => by
      unfold LayN at hx
      exact v2u x (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)))
    (fun y _ => by rw [R2, hZ.fR])
    (fun y h1 h2 => v2u y (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)))
  refine ⟨v2, _, exec_seqs3 e0 e1 e2, ⟨v2_26, hL2, fun e he => ?_, ⟨∅, ∅, 0, by simp,
    ginv_empty _ _ ⟨Finset.empty_subset _, by simp⟩, by simp, ⟨⟨hL2.z0, hL2.z1, hL2.d4, hL2.ub,
      hL2.rr, hL2.r0, hL2.r1⟩, v2_10, by rw [v2_11]; omega, by simp [OrthoNZ], by simp [spanU]⟩,
    fun e => ?_, fun e => ?_⟩⟩, ?_⟩
  · rw [v2u _ (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))]
    exact hdf e he
  · rw [N2 _ (by omega) (by omega) (by omega), (hZ.z e.val e.2).2]; simp
  · rw [N2 _ (by omega) (by omega) (by omega), (hZ.z e.val e.2).1]; simp
  · simp at ht1 ⊢; omega

theorem gphase_spec (O : Oracle) (G : Digraph (Fin n) (Fin m)) (dv : ℕ → ℕ)
    (htl : ∀ e : Fin m, tl e.val = (G.tail e).val) (hhd : ∀ e : Fin m, hd e.val = (G.head e).val)
    (u : Mem) (hI : GI (A := A) (sv := sv) (tv := tv) (tl := tl) (hd := hd) (w := w) G dv 0 u) :
    ∃ u' t, Exec O 2 3 (whileN 26 13 gBody) u u' t ∧
      GI (A := A) (sv := sv) (tv := tv) (tl := tl) (hd := hd) (w := w) G dv m u' ∧
      t ≤ m * (m * (n * 28 + 40) + n * 22 + 82) + 2 := by
  obtain ⟨u', t, e, hI', ht⟩ := for_rule O 2 3 26 13 gBody 0 m _
    (GI (A := A) (sv := sv) (tv := tv) (tl := tl) (hd := hd) (w := w) G dv)
    (fun j v h => by rw [h.lay.z0, h.lay.z1]; omega)
    (fun j v h => by rw [h.n26]; simp) (fun j v h => by rw [h.lay.m13]; simp)
    (fun j v hj h => gbody_spec O G dv htl hhd j hj v h) 0 u (by omega) hI
  exact ⟨u', t, e, hI', by simpa using ht⟩

end IC42P

end

-- ===== Solutions/IC42V11.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2: the output loop -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P IC42 IC46 IC33 CombOpt.MatroidPolytope

variable {n m A sv tv : ℕ} {tl hd : ℕ → ℕ} {w : ℕ → ℝ}

/-- the output flag of arc `e` -/
noncomputable def oval (J : Finset (Fin m)) (dv : ℕ → ℕ) (w : ℕ → ℝ) (e : Fin m) : ℕ :=
  if e ∈ J then 0 else if 0 < dv e.val then 1 else if w e.val < 0 then 1 else 0

lemma nst_eff (O : Oracle) (z : Mem) (k a : ℕ) (h : z.N 37 = a) :
    (∀ x, x ≠ a → (eff O (.nstore 37 k) z).N x = z.N x) ∧ (eff O (.nstore 37 k) z).N a = z.N k ∧
      (eff O (.nstore 37 k) z).R = z.R := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩ <;> simp [eff, h, Function.update_apply] <;> intro h' <;> omega

lemma omid (O : Oracle) (va : Mem) (D W a i j dvi : ℕ) (wi : ℝ) (a2 : va.N 2 = 0) (a3 : va.N 3 = 1)
    (a31 : va.N 31 = j) (a37 : va.N 37 = a) (h36 : va.N 36 = D) (h14 : va.N 14 = i) (h6 : va.N 6 = W)
    (hD : va.N (D + i) = dvi) (hDne : D + i ≠ 30) (hW : va.R (W + i) = wi) (hR0 : va.R 0 = 0)
    (ha2 : a ≠ 2) (ha3 : a ≠ 3) :
    ∃ vd td, Exec O 2 3 (iteN 2 31 (nst 37 2) (seqs [block [.nadd 30 36 14, .nload 31 30],
      iteN 2 31 (nst 37 3) (seqs [block [.nadd 30 6 14, .rload 9 30],
        iteR 9 0 (nst 37 3) (nst 37 2)])])) va vd td ∧
      (∀ x, x ≠ 30 → x ≠ 31 → x ≠ a → vd.N x = va.N x) ∧
      (∀ y, y ≠ 9 → vd.R y = va.R y) ∧
      vd.N a = (if 0 < j then 0 else if 0 < dvi then 1 else if wi < 0 then 1 else 0) ∧ td ≤ 12 := by
  by_cases hj : 0 < j
  · obtain ⟨sN, sa, sR⟩ := nst_eff O va 2 _ a37
    refine ⟨_, _, Exec.iteN_t 2 31 _ _ va _ _ (by rw [a2, a31]; omega) (Exec.ins _ va trivial),
      fun x _ _ c => sN x c, fun y _ => by rw [sR], ?_, by omega⟩
    rw [sa, a2]; simp [hj]
  have eb := exec_block O 2 3 [.nadd 30 36 14, .nload 31 30] (by simp [Plain]) va
  set vb := runB O [.nadd 30 36 14, .nload 31 30] va with hvb
  have bN : ∀ x, x ≠ 30 → x ≠ 31 → vb.N x = va.N x := fun x a b => by
    simp only [hvb, runB, eff]; rw [Function.update_of_ne b, Function.update_of_ne a]
  have bR : vb.R = va.R := by simp [hvb, runB, eff]
  have b31 : vb.N 31 = dvi := by
    simp only [hvb, runB, eff]
    rw [Function.update_self, Function.update_self, h36, h14, Function.update_of_ne hDne, hD]
  have b37 : vb.N 37 = a := by rw [bN 37 (by omega) (by omega), a37]
  have b2 : vb.N 2 = 0 := by rw [bN 2 (by omega) (by omega), a2]
  have b3 : vb.N 3 = 1 := by rw [bN 3 (by omega) (by omega), a3]
  by_cases hdp : 0 < dvi
  · obtain ⟨sN, sa, sR⟩ := nst_eff O vb 3 _ b37
    refine ⟨_, _, Exec.iteN_f 2 31 _ _ va _ _ (by rw [a2, a31]; omega)
      (exec_seqs2 eb (Exec.iteN_t 2 31 _ _ vb _ _ (by rw [b2, b31]; omega) (Exec.ins _ vb trivial)))
      (by rw [sN 2 ha2.symm, sN 3 ha3.symm, b2, b3]; omega), fun x a b c => by rw [sN x c, bN x a b],
      fun y _ => by rw [sR, bR], ?_, by simp⟩
    rw [sa, b3]; simp [hj, hdp]
  have ec := exec_block O 2 3 [.nadd 30 6 14, .rload 9 30] (by simp [Plain]) vb
  set vc := runB O [.nadd 30 6 14, .rload 9 30] vb with hvc
  have cN : ∀ x, x ≠ 30 → vc.N x = vb.N x := fun x a => by
    simp only [hvc, runB, eff]; rw [Function.update_of_ne a]
  have cR : ∀ y, y ≠ 9 → vc.R y = vb.R y := fun y a => by
    simp only [hvc, runB, eff]; rw [Function.update_of_ne a]
  have c9 : vc.R 9 = wi := by
    simp only [hvc, runB, eff]
    rw [Function.update_self, Function.update_self, bN 6 (by omega) (by omega),
      bN 14 (by omega) (by omega), h6, h14, bR, hW]
  have c0 : vc.R 0 = 0 := by rw [cR 0 (by omega), bR, hR0]
  have c37 : vc.N 37 = a := by rw [cN 37 (by omega), b37]
  have c2 : vc.N 2 = 0 := by rw [cN 2 (by omega), b2]
  have c3 : vc.N 3 = 1 := by rw [cN 3 (by omega), b3]
  by_cases hw : wi < 0
  · obtain ⟨sN, sa, sR⟩ := nst_eff O vc 3 _ c37
    have p : (eff O (.nstore 37 3) vc).N 2 < (eff O (.nstore 37 3) vc).N 3 := by
      rw [sN 2 ha2.symm, sN 3 ha3.symm, c2, c3]; omega
    refine ⟨_, _, Exec.iteN_f 2 31 _ _ va _ _ (by rw [a2, a31]; omega)
      (exec_seqs2 eb (Exec.iteN_f 2 31 _ _ vb _ _ (by rw [b2, b31]; omega)
        (exec_seqs2 ec (Exec.iteR_t 9 0 _ _ vc _ _ (by rw [c9, c0]; exact hw)
          (Exec.ins _ vc trivial))) p)) p,
      fun x a b c => by rw [sN x c, cN x a, bN x a b], fun y hy => by rw [sR, cR y hy, bR], ?_, by simp⟩
    rw [sa, c3]; simp [hj, hdp, hw]
  · obtain ⟨sN, sa, sR⟩ := nst_eff O vc 2 _ c37
    have p : (eff O (.nstore 37 2) vc).N 2 < (eff O (.nstore 37 2) vc).N 3 := by
      rw [sN 2 ha2.symm, sN 3 ha3.symm, c2, c3]; omega
    refine ⟨_, _, Exec.iteN_f 2 31 _ _ va _ _ (by rw [a2, a31]; omega)
      (exec_seqs2 eb (Exec.iteN_f 2 31 _ _ vb _ _ (by rw [b2, b31]; omega)
        (exec_seqs2 ec (Exec.iteR_f 9 0 _ _ vc _ _ (by rw [c9, c0]; exact hw)
          (Exec.ins _ vc trivial) p)) p)) p,
      fun x a b c => by rw [sN x c, cN x a, bN x a b], fun y hy => by rw [sR, cR y hy, bR], ?_, by simp⟩
    rw [sa, c2]; simp [hj, hdp, hw]

structure OI (u0 : Mem) (J : Finset (Fin m)) (dv : ℕ → ℕ) (i : ℕ) (v : Mem) : Prop where
  n14 : v.N 14 = i
  fN : ∀ x, x ≠ 14 → x ≠ 30 → x ≠ 31 → x ≠ 37 → (x < OBa n m A ∨ OBa n m A + m ≤ x) → v.N x = u0.N x
  fR : ∀ y, y ≠ 9 → v.R y = u0.R y
  out : ∀ e : Fin m, e.val < i → v.N (OBa n m A + e.val) = oval J dv w e

theorem obody_spec (O : Oracle) (u0 : Mem) (hL : Lay n m A sv tv tl hd w u0) (J : Finset (Fin m))
    (dv : ℕ → ℕ) (hJ : Flg u0 (JBa n m A) J) (hdf : ∀ e < m, u0.N (DBa n m A + e) = dv e)
    (i : ℕ) (hi : i < m) (v : Mem) (hO : OI (n := n) (A := A) (w := w) u0 J dv i v) :
    ∃ v' t, Exec O 2 3 outBody v v' t ∧ OI (n := n) (A := A) (w := w) u0 J dv (i + 1) v' ∧ t ≤ 16 := by
  have hA := hL.ha
  have hJB : JBa n m A = A + 50 + m + m + n * n + m := rfl
  have hOB : OBa n m A = A + 50 + m + m + n * n + m + m + m := rfl
  have hDB : DBa n m A = A + 50 + m + m + n * n := rfl
  have vN : ∀ x, x ≠ 14 → x ≠ 30 → x ≠ 31 → x ≠ 37 → x < OBa n m A → v.N x = u0.N x :=
    fun x a b c d f => hO.fN x a b c d (Or.inl f)
  have v24 : v.N 24 = JBa n m A := by
    rw [vN 24 (by omega) (by omega) (by omega) (by omega) (by omega), hL.jb]
  have v8 : v.N 8 = OBa n m A := by rw [vN 8 (by omega) (by omega) (by omega) (by omega) (by omega), hL.ob]
  have v36 : v.N 36 = DBa n m A := by
    rw [vN 36 (by omega) (by omega) (by omega) (by omega) (by omega), hL.db]
  have v6 : v.N 6 = m + 16 := by rw [vN 6 (by omega) (by omega) (by omega) (by omega) (by omega), hL.wb]
  have v2 : v.N 2 = 0 := by rw [vN 2 (by omega) (by omega) (by omega) (by omega) (by omega), hL.z0]
  have v3 : v.N 3 = 1 := by rw [vN 3 (by omega) (by omega) (by omega) (by omega) (by omega), hL.z1]
  have hJi : v.N (JBa n m A + i) = if (⟨i, hi⟩ : Fin m) ∈ J then 1 else 0 := by
    rw [vN _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hJ ⟨i, hi⟩
  have hDi : v.N (DBa n m A + i) = dv i := by
    rw [vN _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hdf i hi
  have hWi : v.R (m + 16 + i) = w i := by rw [hO.fR _ (by omega), hL.wt i hi]
  have hR0 : v.R 0 = 0 := by rw [hO.fR _ (by omega), hL.r0]
  -- block a
  have ea := exec_block O 2 3 [.nadd 30 24 14, .nload 31 30, .nadd 37 8 14] (by simp [Plain]) v
  set va := runB O [.nadd 30 24 14, .nload 31 30, .nadd 37 8 14] v with hva
  have aN : ∀ x, x ≠ 30 → x ≠ 31 → x ≠ 37 → va.N x = v.N x := fun x a b c => by
    simp only [hva, runB, eff]
    rw [Function.update_of_ne c, Function.update_of_ne b, Function.update_of_ne a]
  have aR : va.R = v.R := by simp [hva, runB, eff]
  have a31 : va.N 31 = if (⟨i, hi⟩ : Fin m) ∈ J then 1 else 0 := by
    simp only [hva, runB, eff]
    rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self, v24, hO.n14,
      Function.update_of_ne (by omega), hJi]
  have a37 : va.N 37 = OBa n m A + i := by
    simp only [hva, runB, eff]
    rw [Function.update_self, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), v8, hO.n14]
  have a2 : va.N 2 = 0 := by rw [aN 2 (by omega) (by omega) (by omega), v2]
  have a3 : va.N 3 = 1 := by rw [aN 3 (by omega) (by omega) (by omega), v3]
  obtain ⟨vd, td, ed, dN, dR, dout, htd⟩ := omid O va (DBa n m A) (m + 16) _ i _ (dv i) (w i) a2 a3 a31 a37
    (by rw [aN 36 (by omega) (by omega) (by omega), v36])
    (by rw [aN 14 (by omega) (by omega) (by omega), hO.n14])
    (by rw [aN 6 (by omega) (by omega) (by omega), v6])
    (by rw [aN _ (by omega) (by omega) (by omega), hDi]) (by omega) (by rw [aR, hWi]) (by rw [aR, hR0])
    (by omega) (by omega)
  replace dout : vd.N (OBa n m A + i) = oval J dv w ⟨i, hi⟩ := by
    rw [dout]; by_cases hiJ : (⟨i, hi⟩ : Fin m) ∈ J <;> simp [oval, hiJ]
  have ef := Exec.ins (O := O) (a := 2) (b := 3) (.nadd 14 14 3) vd trivial
  set vf := eff O (.nadd 14 14 3) vd with hvf
  have fN : ∀ x, x ≠ 14 → vf.N x = vd.N x := fun x a => by
    simp only [hvf, eff]; rw [Function.update_of_ne a]
  have fR : vf.R = vd.R := by simp [hvf, eff]
  refine ⟨vf, _, exec_seqs3 ea ed ef, ⟨?_, fun x a b c d f => ?_, fun y hy => ?_, fun e he => ?_⟩,
    by simp at htd ⊢; omega⟩
  · have : vf.N 14 = vd.N 14 + vd.N 3 := by simp [hvf, eff]
    rw [this, dN 14 (by omega) (by omega) (by omega), dN 3 (by omega) (by omega) (by omega),
      aN 14 (by omega) (by omega) (by omega), a3, hO.n14]
  · rw [fN x a, dN x b c (by omega), aN x b c d, hO.fN x a b c d f]
  · rw [fR, dR y hy, aR, hO.fR y hy]
  · rw [fN _ (by omega)]
    by_cases he' : e.val = i
    · have : e = ⟨i, hi⟩ := Fin.ext he'
      subst this
      exact dout
    · rw [dN _ (by omega) (by omega) (by omega), aN _ (by omega) (by omega) (by omega)]
      exact hO.out e (by omega)

theorem out_spec (O : Oracle) (u0 : Mem) (hL : Lay n m A sv tv tl hd w u0) (J : Finset (Fin m))
    (dv : ℕ → ℕ) (hJ : Flg u0 (JBa n m A) J) (hdf : ∀ e < m, u0.N (DBa n m A + e) = dv e) :
    ∃ s' t1 t2 t3 t4, Exec O 2 3 (block [.nconst 14 0]) u0 (runB O [.nconst 14 0] u0) t1 ∧
      Exec O 2 3 (whileN 14 13 outBody) (runB O [.nconst 14 0] u0) s' t2 ∧
      ∃ s'', Exec O 2 3 (block [.nadd 4 13 2]) s' (runB O [.nadd 4 13 2] s') t3 ∧
      Exec O 2 3 epi (runB O [.nadd 4 13 2] s') s'' t4 ∧
      (∀ e : Fin m, s''.N e.val = oval J dv w e) ∧ t1 + t2 + t3 + t4 ≤ m * 24 + 100 := by
  have hA := hL.ha
  have hOB : OBa n m A = A + 50 + m + m + n * n + m + m + m := rfl
  have e0 := exec_block O 2 3 [.nconst 14 0] (by simp [Plain]) u0
  set v0 := runB O [.nconst 14 0] u0 with hv0
  have N0 : ∀ x, x ≠ 14 → v0.N x = u0.N x := fun x a => by
    simp only [hv0, runB, eff]; rw [Function.update_of_ne a]
  have R0 : v0.R = u0.R := by simp [hv0, runB, eff]
  obtain ⟨v', t, e, hO, ht⟩ := for_rule O 2 3 14 13 outBody 0 m 16
    (OI (n := n) (A := A) (w := w) u0 J dv)
    (fun i v h => by
      rw [h.fN 2 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)),
        h.fN 3 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)), hL.z0, hL.z1]; omega)
    (fun i v h => by rw [h.n14]; simp)
    (fun i v h => by
      rw [h.fN 13 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)), hL.m13]; simp)
    (fun i v hi h => obody_spec O u0 hL J dv hJ hdf i hi v h) 0 v0 (by omega)
    ⟨by simp [hv0, runB, eff], fun x a _ _ _ _ => N0 x a, fun y _ => by rw [R0],
      fun e he => absurd he (by omega)⟩
  have vN : ∀ x, x ≠ 14 → x ≠ 30 → x ≠ 31 → x ≠ 37 → x < OBa n m A → v'.N x = u0.N x :=
    fun x a b c d f => hO.fN x a b c d (Or.inl f)
  have e3 := exec_block O 2 3 [.nadd 4 13 2] (by simp [Plain]) v'
  set v3 := runB O [.nadd 4 13 2] v' with hv3
  have N3 : ∀ x, x ≠ 4 → v3.N x = v'.N x := fun x a => by
    simp only [hv3, runB, eff]; rw [Function.update_of_ne a]
  have v3_4 : v3.N 4 = m := by
    simp only [hv3, runB, eff]
    rw [Function.update_self, vN 13 (by omega) (by omega) (by omega) (by omega) (by omega),
      vN 2 (by omega) (by omega) (by omega) (by omega) (by omega), hL.m13, hL.z0, add_zero]
  obtain ⟨s'', t4, e4, hout, ht4⟩ := epi_g O m (OBa n m A) v3
    (by rw [N3 2 (by omega), vN 2 (by omega) (by omega) (by omega) (by omega) (by omega), hL.z0])
    (by rw [N3 3 (by omega), vN 3 (by omega) (by omega) (by omega) (by omega) (by omega), hL.z1])
    v3_4 (by rw [N3 8 (by omega), vN 8 (by omega) (by omega) (by omega) (by omega) (by omega), hL.ob])
    (by omega)
  refine ⟨v', _, t, _, t4, e0, e, s'', e3, e4, fun e' => ?_, ?_⟩
  · rw [hout e'.val e'.2, N3 _ (by omega)]; exact hO.out e' e'.2
  · simp at ht ⊢; omega

end IC42P

end

-- ===== Solutions/IC42Main.lean =====
section

set_option autoImplicit false

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P IC42 IC46 IC33 CombOpt.MatroidPolytope

section Input
variable (G : DigraphInst) (s t : Fin G.n) (w : Fin G.arcs.length → ℝ)

/-- the initial memory -/
noncomputable def mem42 : Mem :=
  ⟨fun i => (graphInput G s t w).2.getD i 0, fun i => (graphInput G s t w).1.getD i 0⟩

lemma mem42_tl (e : Fin G.arcs.length) : (mem42 G s t w).N (4 + e.val) = (G.arcs.get e).1.val := by
  simp only [mem42, graphInput]
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simp),
    show 4 + e.val - [G.n, G.arcs.length, s.val, t.val].length = e.val by simp]
  simp [List.getD_eq_getElem?_getD]
lemma mem42_hd (e : Fin G.arcs.length) :
    (mem42 G s t w).N (4 + G.arcs.length + e.val) = (G.arcs.get e).2.val := by
  simp only [mem42, graphInput]
  rw [List.getD_append_right _ _ _ _ (by simp; omega),
    show 4 + G.arcs.length + e.val - ([G.n, G.arcs.length, s.val, t.val] ++
      G.arcs.map (fun p => p.1.val)).length = e.val by simp; omega]
  simp [List.getD_eq_getElem?_getD]
lemma mem42_w (e : Fin G.arcs.length) : (mem42 G s t w).R e.val = w e := by
  simp only [mem42, graphInput, vecList]
  simp [List.getD_eq_getElem?_getD]

end Input

lemma oval_ne_zero {m : ℕ} (J : Finset (Fin m)) (dv : ℕ → ℕ) (w : ℕ → ℝ) (e : Fin m) :
    oval J dv w e ≠ 0 ↔ e ∉ J ∧ (0 < dv e.val ∨ w e.val < 0) := by
  unfold oval
  by_cases h1 : e ∈ J <;> by_cases h2 : 0 < dv e.val <;> by_cases h3 : w e.val < 0 <;> simp [h1, h2, h3]

end IC42P

end

-- ===== Solutions/IC42CA.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2, phase A as a statement about the compiled program -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P IC42 IC46 IC33

lemma reach_rtg {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (G : Digraph V E)
    (u v : V) : Reach G u v ↔
      Relation.ReflTransGen (fun a b => ∃ f, G.tail f = a ∧ G.head f = b) u v := by
  constructor
  · rintro ⟨l, hl⟩
    induction l generalizing u with
    | nil => rw [isWalk_nil] at hl; subst hl; exact Relation.ReflTransGen.refl
    | cons a l ih =>
      obtain ⟨h1, h2⟩ := hl
      exact Relation.ReflTransGen.head ⟨a, h1, rfl⟩ (ih _ h2)
  · intro h
    induction h with
    | refl => exact Reach.refl G u
    | tail _ hbc ih =>
      obtain ⟨f, h1, h2⟩ := hbc
      subst h1 h2
      exact Reach.trans G ih (Reach.arc G f)

end IC42P

namespace IdentifyControl
open ICRAM Code IC61P IC33P IC42 IC46 IC33 IC42P

end IdentifyControl

end

-- ===== Solutions/IC42CB.lean =====
section

set_option autoImplicit false

/-! # Corollary 4.2, phase B as a statement about the compiled program -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P

lemma codeAt_B : CodeAt P42 progA.size (compile 2 3 progA.size progB) := by
  have h : CodeAt P42 0 (compile 2 3 0 progA ++ compile 2 3 (0 + progA.size) progB) := by
    intro k _; rw [Nat.zero_add]; rfl
  have := h.right
  rw [length_compile, Nat.zero_add] at this
  exact this

lemma len_P42 : P42.length = progA.size + progB.size := length_compile 2 3 (seq progA progB) 0

end IC42P

namespace IdentifyControl
open ICRAM Code IC61P IC33P IC42 IC46 IC33 IC42P CombOpt.MatroidPolytope

theorem cor42_phaseB (G : DigraphInst) (s t : Fin G.n) (w : Fin G.arcs.length → ℝ) (u : ICRAM.Mem)
    (hL : IC42P.Lay G.n G.arcs.length (64 * (G.arcs.length + G.n)) s.val t.val
      (fun e => (graphInput G s t w).1.getD (4 + e) 0)
      (fun e => (graphInput G s t w).1.getD (4 + G.arcs.length + e) 0)
      (fun e => (graphInput G s t w).2.getD e 0) u)
    (hD : ∀ e : Fin G.arcs.length,
      0 < u.N (IC42P.DBa G.n G.arcs.length (64 * (G.arcs.length + G.n)) + e.val) ↔
        (Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
            s t ∧
          ((Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
              s (G.toDigraph.tail e) ∧
            Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
              (G.toDigraph.head e) t) ∨
           Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
              (G.toDigraph.head e) (G.toDigraph.tail e)))) :
    ∃ (T : ℕ) (u' : ICRAM.Mem),
      (step IC42P.P42 noOracle)^[T] ⟨IC42P.progA.size, u.R, u.N⟩ = ⟨IC42P.P42.length, u'.R, u'.N⟩ ∧
      T ≤ (G.arcs.length * 7 + 6) +
        (G.arcs.length * (G.arcs.length * (G.n * 28 + 40) + G.n * 22 + 82) + 2) +
        (G.arcs.length * 24 + 100) ∧
      ∀ O : Finset (Fin G.arcs.length), (∀ e, e ∈ O ↔ u'.N e.val ≠ 0) →
        IsIdentifying (G.toDigraph.Xflow s t) O ∧
        ∀ S' : Finset (Fin G.arcs.length), IsIdentifying (G.toDigraph.Xflow s t) S' →
          ∑ e ∈ O, w e ≤ ∑ e ∈ S', w e
 := by
  set O := noOracle
  set Gd := G.toDigraph with hGd
  have htl : ∀ e : Fin G.arcs.length, (mem42 G s t w).N (4 + e.val) = (Gd.tail e).val :=
    fun e => mem42_tl G s t w e
  have hhd : ∀ e : Fin G.arcs.length, (mem42 G s t w).N (4 + G.arcs.length + e.val) = (Gd.head e).val :=
    fun e => mem42_hd G s t w e
  set dv : ℕ → ℕ := fun e => u.N (DBa G.n G.arcs.length (64 * (G.arcs.length + G.n)) + e) with hdv
  obtain ⟨s5, t5, e5, hGI5, ht5⟩ := ginit_spec O Gd dv u hL (fun e _ => rfl)
  obtain ⟨s6, t6, e6, hGI6, ht6⟩ := gphase_spec O Gd _ htl hhd s5 hGI5
  obtain ⟨P6, J, cnt6, hPc, hGInv, _, _, _, hFJ⟩ := hGI6.st
  have hPu : P6 = Finset.univ := Finset.eq_univ_of_card _ (by rw [hPc]; simp)
  rw [hPu] at hGInv
  have hMW := greedy_maxWeight _ (isMatroid_linI _ _) _ J (ginv_final _ _ hGInv)
  obtain ⟨s7, t7a, t7b, t7c, t7d, e7a, e7b, s8, e7c, e7d, hout, ht7⟩ :=
    out_spec O s6 hGI6.lay J _ hFJ hGI6.df
  have ex : Exec O 2 3 progB u s8 (t5 + (t6 + (t7a + (t7b + (t7c + (t7d + 0)))))) :=
    exec_seq' e5 (exec_seq' e6 (exec_seq' e7a (exec_seq' e7b (exec_seq' e7c (exec_seq' e7d
      (Exec.skip _))))))
  have hrun := exec_compile O 2 3 progB _ _ _ ex P42 progA.size codeAt_B
  rw [← len_P42] at hrun
  have hw : cw G.arcs.length (fun e => (graphInput G s t w).2.getD e 0) = w := by
    funext e; exact mem42_w G s t w e
  rw [hw] at hMW
  refine ⟨_, s8, hrun, by omega, fun Os hOs => opt42 Gd s t w _ J Os (fun e => ?_) hMW (fun e => ?_)⟩
  · simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and, InD, hdv]
    rw [hD e, reach_rtg, reach_rtg, reach_rtg, reach_rtg]
  · rw [hOs e, hout e, oval_ne_zero, show (graphInput G s t w).2.getD e.val 0 = w e from mem42_w G s t w e]
    simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and]

end IdentifyControl

end

open IdentifyControl

theorem solution (G : DigraphInst) (s t : Fin G.n) (w : Fin G.arcs.length → ℝ) (u : ICRAM.Mem)
    (hL : IC42P.Lay G.n G.arcs.length (64 * (G.arcs.length + G.n)) s.val t.val
      (fun e => (graphInput G s t w).1.getD (4 + e) 0)
      (fun e => (graphInput G s t w).1.getD (4 + G.arcs.length + e) 0)
      (fun e => (graphInput G s t w).2.getD e 0) u)
    (hD : ∀ e : Fin G.arcs.length,
      0 < u.N (IC42P.DBa G.n G.arcs.length (64 * (G.arcs.length + G.n)) + e.val) ↔
        (Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
            s t ∧
          ((Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
              s (G.toDigraph.tail e) ∧
            Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
              (G.toDigraph.head e) t) ∨
           Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
              (G.toDigraph.head e) (G.toDigraph.tail e)))) :
    ∃ (T : ℕ) (u' : ICRAM.Mem),
      (step IC42P.P42 noOracle)^[T] ⟨IC42P.progA.size, u.R, u.N⟩ = ⟨IC42P.P42.length, u'.R, u'.N⟩ ∧
      T ≤ (G.arcs.length * 7 + 6) +
        (G.arcs.length * (G.arcs.length * (G.n * 28 + 40) + G.n * 22 + 82) + 2) +
        (G.arcs.length * 24 + 100) ∧
      ∀ O : Finset (Fin G.arcs.length), (∀ e, e ∈ O ↔ u'.N e.val ≠ 0) →
        IsIdentifying (G.toDigraph.Xflow s t) O ∧
        ∀ S' : Finset (Fin G.arcs.length), IsIdentifying (G.toDigraph.Xflow s t) S' →
          ∑ e ∈ O, w e ≤ ∑ e ∈ S', w e
 :=
  IdentifyControl.cor42_phaseB G s t w u hL hD
