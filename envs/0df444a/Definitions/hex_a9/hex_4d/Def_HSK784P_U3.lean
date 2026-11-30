-- Prove2me | Definitions.hex_a9.hex_4d.Def_HSK784P_U3
-- name    : HSK784P_U3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T08:49:13.311129+00:00
-- url     : https://prove2.me/theorems/a94d01df-08c1-55c8-8e68-87927e0cc2bc
-- title:
--   d-Hitting Set element kernel: proof library unit U3
-- statement:
--   Library unit `HSK784P_U3` of the machine-checked proof of Theorem 1.1 of Sheng–Xiao, *A Near-Linear Element-Kernel for d-Hitting Set*: the pure kernelization function (core-rule kernel, greedy packing, two-level hashing, the CNF $\Phi_F$ and the variable-pair reduction), its correctness and size analysis (Lemmas 2.2, 2.4, 3.2, 4.2–4.5), its polynomial-time computability, and its implementation on the log-cost RAM with fair coins (structured-command compiler, bootstrap/preprocessing, multitape Turing machine simulator, output decoder). The unit consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   Sheng–Xiao, A Near-Linear Element-Kernel for d-Hitting Set (STOC 2027 #784, mission resources), Theorem 1.1 and Sections 2-4

import Definitions.hex_a7.hex_8b.Def_HSK784_U0

section
namespace HSK.RAM
open TimeSpaceMA Turing.MultiTapeTM
structure DS where
  st : Bool
  x : ℕ
  pw : ℕ
  acc : List ℕ
def dstep (D : DS) (b : Bool) : DS :=
  if D.st then ⟨false, D.x + (if b then D.pw else 0), D.pw + D.pw, D.acc⟩
  else if b then ⟨true, D.x, D.pw, D.acc⟩ else ⟨false, 0, 1, D.acc ++ [D.x]⟩
def drun (w : List Bool) : DS := w.foldl dstep ⟨false, 0, 1, []⟩
theorem dfold_bits (n : ℕ) : ∀ x pw acc,
    (n.bits.flatMap (fun b => [true, b])).foldl dstep ⟨false, x, pw, acc⟩ =
      ⟨false, x + pw * n, pw * 2 ^ n.bits.length, acc⟩ := by
  induction n using Nat.binaryRec' with
  | zero => intro x pw acc; simp [Nat.zero_bits]
  | bit b n hb ih =>
    intro x pw acc
    rw [Nat.bits_append_bit n b hb]
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, dstep,
      if_true, Bool.false_eq_true, if_false]
    rw [ih]
    cases b <;> simp [Nat.bit_val, pow_succ] <;> exact ⟨by ring, by ring⟩
theorem dfold_frame (n : ℕ) (acc : List ℕ) :
    (frame n.bits).foldl dstep ⟨false, 0, 1, acc⟩ = ⟨false, 0, 1, acc ++ [n]⟩ := by
  unfold frame
  rw [List.foldl_append, dfold_bits]
  simp [dstep]
theorem dfold_encList (l : List ℕ) : ∀ acc,
    (encList encNat l).foldl dstep ⟨false, 0, 1, acc⟩ = ⟨false, 0, 1, acc ++ l⟩ := by
  induction l with
  | nil => intro acc; simp
  | cons n l ih =>
    intro acc
    rw [encList_cons, List.foldl_append, encNat_apply, dfold_frame, ih]
    simp
theorem drun_encOut (l : List ℕ) : drun (HSK.encOut l) = ⟨false, 0, 1, l⟩ := by
  have := dfold_encList l []
  show List.foldl dstep _ (encList encNat l) = _
  simpa using this
def DB (D : DS) (n : ℕ) : Prop :=
  D.x < D.pw ∧ 1 ≤ D.pw ∧ D.pw ≤ 2 ^ n ∧ D.acc.length ≤ n
theorem DB_step (D : DS) (n : ℕ) (b : Bool) (h : DB D n) : DB (dstep D b) (n + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold dstep
  cases hs : D.st <;> cases b <;> simp [DB, pow_succ] <;> omega
theorem DB_fold (w : List Bool) : ∀ D n, DB D n → DB (w.foldl dstep D) (n + w.length) := by
  induction w with
  | nil => intro D n h; simpa using h
  | cons b w ih =>
    intro D n h
    have := ih _ _ (DB_step D n b h)
    simpa [Nat.add_assoc, Nat.add_comm 1] using this
theorem DB_drun (w : List Bool) : DB (drun w) w.length := by
  have := DB_fold w ⟨false, 0, 1, []⟩ 0 (by simp [DB])
  simpa [drun] using this
theorem drun_take_succ (w : List Bool) (j : ℕ) (hj : j < w.length) :
    drun (w.take (j + 1)) = dstep (drun (w.take j)) w[j]! := by
  unfold drun
  rw [List.take_add_one, List.getElem?_eq_getElem hj, getElem!_pos w j hj, List.foldl_append]
  rfl
theorem encOut_ne_true (l : List ℕ) : HSK.encOut l ≠ [true] := by
  show encList encNat l ≠ [true]
  cases l with
  | nil => simp
  | cons n l =>
    rw [encList_cons, encNat_apply]
    unfold frame
    cases n.bits with
    | nil => simp
    | cons b w => simp
theorem le_encOut_length (l : List ℕ) : ∀ n ∈ l, n < 2 ^ (HSK.encOut l).length := by
  show ∀ n ∈ l, n < 2 ^ (encList encNat l).length
  induction l with
  | nil => simp
  | cons m l ih =>
    intro n hn
    rw [encList_cons, List.length_append, encNat_apply]
    have hf : ∀ k : ℕ, k < 2 ^ ((frame k.bits).length) := by
      intro k
      have h1 := Nat.lt_size_self k
      have h2 : k.size ≤ (frame k.bits).length := by
        rw [← Nat.size_eq_bits_len]; unfold frame; simp [List.length_flatMap]; omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
    rcases List.mem_cons.1 hn with h | h
    · subst h
      exact lt_of_lt_of_le (hf n) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (ih n h) (Nat.pow_le_pow_right (by norm_num) (by omega))
end HSK.RAM

end

section
namespace HSK.RAM
open TimeSpaceMA
def Runs (τ : ℕ → Bool) (J : ℕ) (c : Cmd) (s : St) (P : St → Prop) (k : ℕ) : Prop :=
  ∃ t k', Exec τ J c s t k' ∧ k' ≤ k ∧ P t
def bc (E J : ℕ) : ℕ := 1 + 6 * E + J
def ops (is : List Instr) : Cmd := Cmd.seqs (is.map Cmd.op)
variable {τ : ℕ → Bool} {J E : ℕ}
theorem Runs.mono {c s P Q k k'} (h : Runs τ J c s P k) (hk : k ≤ k')
    (hPQ : ∀ t, P t → Q t) : Runs τ J c s Q k' := by
  obtain ⟨t, k1, h1, h2, h3⟩ := h
  exact ⟨t, k1, h1, by omega, hPQ t h3⟩
theorem Runs.le {c s P k k'} (h : Runs τ J c s P k) (hk : k ≤ k') : Runs τ J c s P k' :=
  h.mono hk (fun _ h => h)
theorem runs_skip {s P} (h : P s) : Runs τ J .skip s P 0 := ⟨s, 0, Exec.skip s, le_rfl, h⟩
theorem runs_seq {a b s P k1 k2} (h : Runs τ J a s (fun m => Runs τ J b m P k2) k1) :
    Runs τ J (.seq a b) s P (k1 + k2) := by
  obtain ⟨m, u, hu, hk, t, v, hv, hk2, hP⟩ := h
  exact ⟨t, u + v, Exec.seq hu hv, by omega, hP⟩
theorem runs_seq' {a b s Q P k1 k2} (h1 : Runs τ J a s Q k1)
    (h2 : ∀ m, Q m → Runs τ J b m P k2) : Runs τ J (.seq a b) s P (k1 + k2) :=
  runs_seq (h1.mono le_rfl h2)
theorem runs_seqs' {c cs s Q P k1 k2} (h1 : Runs τ J c s Q k1)
    (h2 : ∀ m, Q m → Runs τ J (Cmd.seqs cs) m P k2) : Runs τ J (Cmd.seqs (c :: cs)) s P (k1 + k2) :=
  runs_seq (h1.mono le_rfl h2)
theorem q_sz {v : ℕ} (h : v < 2 ^ E) : v.size ≤ E := Nat.size_le.2 h
theorem St.eta' (s : St) : (⟨s.mem, s.cur⟩ : St) = s := rfl
theorem runs_const {s P} (d c : ℕ) (hP : P ⟨Function.update s.mem d c, s.cur⟩)
    (hd : d < 2 ^ E) (hc : c < 2 ^ E) : Runs τ J (.op (.const d c)) s P (bc E J) := by
  refine ⟨_, _, Exec.op (i := .const d c) s trivial, ?_, hP⟩
  have := q_sz hd; have := q_sz hc; simp only [exec1, bc]; omega
theorem runs_add {s P} (d a b u v : ℕ) (hP : P ⟨Function.update s.mem d (u + v), s.cur⟩)
    (hu : s.mem a = u) (hv : s.mem b = v)
    (hd : d < 2 ^ E) (ha : a < 2 ^ E) (hb : b < 2 ^ E) (huv : u + v < 2 ^ E) :
    Runs τ J (.op (.add d a b)) s P (bc E J) := by
  subst hu hv
  refine ⟨_, _, Exec.op (i := .add d a b) s trivial, ?_, hP⟩
  have := q_sz hd; have := q_sz ha; have := q_sz hb; have := q_sz huv
  have := q_sz (E := E) (v := s.mem a) (by omega); have := q_sz (E := E) (v := s.mem b) (by omega)
  simp only [exec1, bc]; omega
theorem runs_monus {s P} (d a b u v : ℕ) (hP : P ⟨Function.update s.mem d (u - v), s.cur⟩)
    (hu : s.mem a = u) (hv : s.mem b = v)
    (hd : d < 2 ^ E) (ha : a < 2 ^ E) (hb : b < 2 ^ E) (hu' : u < 2 ^ E) (hv' : v < 2 ^ E) :
    Runs τ J (.op (.monus d a b)) s P (bc E J) := by
  subst hu hv
  refine ⟨_, _, Exec.op (i := .monus d a b) s trivial, ?_, hP⟩
  have := q_sz hd; have := q_sz ha; have := q_sz hb; have := q_sz hu'; have := q_sz hv'
  have := q_sz (E := E) (v := s.mem a - s.mem b) (by omega)
  simp only [exec1, bc]; omega
theorem runs_load {s P} (d a u v : ℕ) (hP : P ⟨Function.update s.mem d v, s.cur⟩)
    (hu : s.mem a = u) (hv : s.mem u = v)
    (hd : d < 2 ^ E) (ha : a < 2 ^ E) (hu' : u < 2 ^ E) (hv' : v < 2 ^ E) :
    Runs τ J (.op (.load d a)) s P (bc E J) := by
  subst hu hv
  refine ⟨_, _, Exec.op (i := .load d a) s trivial, ?_, hP⟩
  have := q_sz hd; have := q_sz ha; have := q_sz hu'; have := q_sz hv'
  simp only [exec1, bc]; omega
theorem runs_store {s P} (a b u v : ℕ) (hP : P ⟨Function.update s.mem u v, s.cur⟩)
    (hu : s.mem a = u) (hv : s.mem b = v)
    (ha : a < 2 ^ E) (hb : b < 2 ^ E) (hu' : u < 2 ^ E) (hv' : v < 2 ^ E) :
    Runs τ J (.op (.store a b)) s P (bc E J) := by
  subst hu hv
  refine ⟨_, _, Exec.op (i := .store a b) s trivial, ?_, hP⟩
  have := q_sz ha; have := q_sz hb; have := q_sz hu'; have := q_sz hv'
  simp only [exec1, bc]; omega
theorem q_jc_le {s : St} {x y : ℕ} (hx : x < 2 ^ E) (hy : y < 2 ^ E) (hmx : s.mem x < 2 ^ E)
    (hmy : s.mem y < 2 ^ E) : jc J s x y ≤ bc E J := by
  have := q_sz hx; have := q_sz hy; have := q_sz hmx; have := q_sz hmy
  simp only [jc, bc]; omega
theorem jc0_le {s : St} (h0 : s.mem 0 < 2 ^ E) : jc J s 0 0 ≤ bc E J := by
  have := q_sz h0
  simp only [jc, bc, Nat.size_zero]; omega
theorem runs_ite {x y a b s P k} (hT : s.mem x ≤ s.mem y → Runs τ J a s P k)
    (hF : ¬ s.mem x ≤ s.mem y → Runs τ J b s (fun t => P t ∧ t.mem 0 < 2 ^ E) k)
    (hx : x < 2 ^ E) (hy : y < 2 ^ E) (hmx : s.mem x < 2 ^ E) (hmy : s.mem y < 2 ^ E) :
    Runs τ J (.ite x y a b) s P (k + 2 * bc E J) := by
  have hj := q_jc_le (J := J) hx hy hmx hmy
  by_cases h : s.mem x ≤ s.mem y
  · obtain ⟨t, k1, h1, h2, h3⟩ := hT h
    exact ⟨t, _, Exec.iteT h h1, by omega, h3⟩
  · obtain ⟨t, k1, h1, h2, h3, h4⟩ := hF h
    have := jc0_le (J := J) h4
    exact ⟨t, _, Exec.iteF h h1, by omega, h3⟩
theorem runs_loop {x y body} (Inv : ℕ → St → Prop) (n cb : ℕ) (hx : x < 2 ^ E) (hy : y < 2 ^ E)
    (hb : ∀ i s, i ≤ n → Inv i s → s.mem x < 2 ^ E ∧ s.mem y < 2 ^ E ∧ s.mem 0 < 2 ^ E)
    (hstep : ∀ i s, i < n → Inv i s → ¬ s.mem x ≤ s.mem y ∧ Runs τ J body s (Inv (i + 1)) cb)
    (hend : ∀ s, Inv n s → s.mem x ≤ s.mem y) :
    ∀ s, Inv 0 s → Runs τ J (.loop x y body) s (Inv n) (n * (cb + 2 * bc E J) + bc E J) := by
  suffices H : ∀ r i s, i + r = n → Inv i s →
      Runs τ J (.loop x y body) s (Inv n) (r * (cb + 2 * bc E J) + bc E J) by
    intro s hs; exact H n 0 s (by omega) hs
  intro r
  induction r with
  | zero =>
    intro i s hi hs
    have hi' : i = n := by omega
    subst hi'
    obtain ⟨h1, h2, _⟩ := hb i s le_rfl hs
    exact ⟨s, _, Exec.loopE (hend s hs), by have := q_jc_le (J := J) hx hy h1 h2; omega, hs⟩
  | succ r ih =>
    intro i s hi hs
    obtain ⟨hne, t, k1, h1, h2, h3⟩ := hstep i s (by omega) hs
    obtain ⟨u, k2, h4, h5, h6⟩ := ih (i + 1) t (by omega) h3
    obtain ⟨hx1, hy1, _⟩ := hb i s (by omega) hs
    obtain ⟨_, _, h0t⟩ := hb (i + 1) t (by omega) h3
    have := q_jc_le (J := J) hx hy hx1 hy1
    have := jc0_le (J := J) h0t
    refine ⟨u, _, Exec.loopI hne h1 h4, ?_, h6⟩
    rw [Nat.succ_mul]; omega
theorem runs_ops_nil {s P} (h : P s) : Runs τ J (ops []) s P 0 := runs_skip h
theorem runs_ops_cons {i is s P k} (h : Runs τ J (.op i) s (fun m => Runs τ J (ops is) m P k)
    (bc E J)) : Runs τ J (ops (i :: is)) s P (bc E J + k) := runs_seq h
theorem runs_ops_cons' {i is s P} (h : Runs τ J (.op i) s
    (fun m => Runs τ J (ops is) m P (is.length * bc E J)) (bc E J)) :
    Runs τ J (ops (i :: is)) s P ((i :: is).length * bc E J) :=
  (runs_seq h).le (by simp [List.length_cons, Nat.succ_mul]; omega)
theorem runs_ops_nil' {s P} (h : P s) :
    Runs τ J (ops []) s P (([] : List Instr).length * bc E J) := (runs_skip h).le (by simp)
theorem runs_seqs_cons {c cs s P k1 k2} (h : Runs τ J c s (fun m => Runs τ J (Cmd.seqs cs) m P k2)
    k1) : Runs τ J (Cmd.seqs (c :: cs)) s P (k1 + k2) := runs_seq h
theorem runs_seqs_nil {s P} (h : P s) : Runs τ J (Cmd.seqs []) s P 0 := runs_skip h
theorem runs_rep4 (w : ℕ) (P : St → Prop) : ∀ (n : ℕ) (s : St) (v : ℕ), s.mem 0 = v → s.mem 4 = w →
    v + n * w < 2 ^ E → 4 < 2 ^ E → P ⟨Function.update s.mem 0 (v + n * w), s.cur⟩ →
    Runs τ J (ops (List.replicate n (.add 0 0 4))) s P (n * bc E J) := by
  intro n
  induction n with
  | zero =>
    intro s v h0 _ _ _ hP
    refine (runs_ops_nil (s := s) (P := P) ?_).le (by simp)
    simp only [Nat.zero_mul, Nat.add_zero] at hP
    rw [← h0, Function.update_eq_self] at hP
    exact hP
  | succ n ih =>
    intro s v h0 h4 hb h4E hP
    refine (runs_ops_cons (E := E) (runs_add (E := E) 0 0 4 v w (ih _ (v + w) ?_ ?_ ?_ h4E ?_) h0 h4 ?_ ?_ ?_ ?_)).le ?_
    · simp
    · simp [h4]
    · rw [Nat.succ_mul] at hb; omega
    · simp only [Function.update_idem]
      convert hP using 3; ring
    · omega
    · omega
    · omega
    · rw [Nat.succ_mul] at hb; omega
    · rw [Nat.succ_mul]; omega
end HSK.RAM

end

section
namespace HSK.RAM
open TimeSpaceMA
def mkZ (kk c : ℕ) : Cmd :=
  .seq (ops [.const 0 c, .add 0 0 3]) (ops (List.replicate (kk + 1) (.add 0 0 4)))
def phase1a (kk : ℕ) : Cmd :=
  Cmd.seqs [mkZ kk (66 + kk), .op (.store 0 4), mkZ kk (68 + kk), .op (.store 0 3),
    mkZ kk (70 + kk),
    ops [.monus 4 4 4, .add 4 4 0, .const 3 2, .monus 3 4 3, .load 0 3, .const 3 kk, .add 0 0 3,
      .const 3 70, .monus 3 4 3]]
def body1 (kk : ℕ) : Cmd :=
  ops [.const 3 3, .monus 3 4 3, .store 3 0, .const 3 2, .monus 3 4 3, .load 3 3, .load 0 0,
    .const 3 3, .monus 3 4 3, .load 3 3, .add 3 4 3, .store 3 0, .const 0 3, .monus 0 4 0,
    .load 0 0, .const 3 (kk + 1), .add 0 0 3, .const 3 70, .monus 3 4 3]
def loop1 (kk : ℕ) : Cmd := .loop 3 0 (body1 kk)
variable {τ : ℕ → Bool} {J E : ℕ}
theorem runs_mkZ (kk c : ℕ) (s : St) (P : St → Prop) (TB OUT : ℕ) (h3 : s.mem 3 = TB)
    (h4 : s.mem 4 = OUT) (hb : c + TB + (kk + 1) * OUT < 2 ^ E) (h64 : 64 < 2 ^ E)
    (hP : P ⟨Function.update s.mem 0 (c + TB + (kk + 1) * OUT), s.cur⟩) :
    Runs τ J (mkZ kk c) s P ((kk + 3) * bc E J) := by
  unfold mkZ
  refine (runs_seq (k1 := ([Instr.const 0 c, .add 0 0 3]).length * bc E J)
    (k2 := (kk + 1) * bc E J) ?_).le (by simp; ring_nf; omega)
  refine runs_ops_cons' (E := E) (runs_const 0 c ?_ (by omega) (by omega))
  refine runs_ops_cons' (E := E) (runs_add 0 0 3 c TB ?_ (by simp) (by simp [h3]) (by omega)
    (by omega) (by omega) (by omega))
  refine runs_ops_nil' ?_
  refine runs_rep4 OUT P (kk + 1) _ (c + TB) (by simp) (by simp [h4]) hb (by omega) ?_
  simp only [Function.update_idem]
  exact hP
theorem runs_addw {s : St} {P : St → Prop} (d a b u v w : ℕ)
    (hP : P ⟨Function.update s.mem d w, s.cur⟩) (hu : s.mem a = u) (hv : s.mem b = v)
    (hw : u + v = w) (hd : d < 2 ^ E) (ha : a < 2 ^ E) (hb : b < 2 ^ E) (huv : u + v < 2 ^ E) :
    Runs τ J (.op (.add d a b)) s P (bc E J) := by
  subst hw; exact runs_add d a b u v hP hu hv hd ha hb huv
theorem runs_monusw {s : St} {P : St → Prop} (d a b u v w : ℕ)
    (hP : P ⟨Function.update s.mem d w, s.cur⟩) (hu : s.mem a = u) (hv : s.mem b = v)
    (hw : u - v = w) (hd : d < 2 ^ E) (ha : a < 2 ^ E) (hb : b < 2 ^ E) (hu' : u < 2 ^ E)
    (hv' : v < 2 ^ E) : Runs τ J (.op (.monus d a b)) s P (bc E J) := by
  subst hw; exact runs_monus d a b u v hP hu hv hd ha hb hu' hv'
theorem runs_phase1a (kk : ℕ) (s : St) (TB OUT Z : ℕ) (hZ : Z = 70 + TB + kk + (kk + 1) * OUT)
    (h0 : s.mem 0 = 0) (h3 : s.mem 3 = TB) (h4 : s.mem 4 = OUT) (hb : 2 * Z + 200 < 2 ^ E) :
    Runs τ J (phase1a kk) s (fun t => t.mem 0 = TB + kk ∧ t.mem 3 = Z - 70 ∧ t.mem 4 = Z ∧
      t.mem (Z - 2) = TB ∧ t.mem (Z - 4) = OUT ∧ t.cur = s.cur ∧
      ∀ c, c < Z - 4 → c ≠ 0 → c ≠ 3 → c ≠ 4 → t.mem c = s.mem c) ((3 * kk + 20) * bc E J) := by
  have hO : OUT ≤ (kk + 1) * OUT := Nat.le_mul_of_pos_left _ (by omega)
  unfold phase1a
  refine Runs.le (k := (kk + 3) * bc E J + (bc E J + ((kk + 3) * bc E J + (bc E J +
    ((kk + 3) * bc E J + ((List.length [Instr.monus 4 4 4, .add 4 4 0, .const 3 2, .monus 3 4 3,
      .load 0 3, .const 3 kk, .add 0 0 3, .const 3 70, .monus 3 4 3]) * bc E J + 0))))))
    ?_ (by simp; ring_nf; omega)
  refine runs_seqs' (runs_mkZ (E := E) kk (66 + kk) s (· = _) TB OUT h3 h4 (by omega) (by omega)
    rfl) (fun m1 hm1 => ?_)
  subst hm1
  refine runs_seqs' (runs_store (E := E) (P := (· = _)) 0 4 (Z - 4) OUT rfl ?_ ?_ ?_ ?_ ?_ ?_)
    (fun m2 hm2 => ?_)
  rotate_left 6
  subst hm2
  refine runs_seqs' (runs_mkZ (E := E) kk (68 + kk) _ (· = _) TB OUT ?_ ?_ (by omega) (by omega)
    rfl) (fun m3 hm3 => ?_)
  rotate_left 2
  subst hm3
  refine runs_seqs' (runs_store (E := E) (P := (· = _)) 0 3 (Z - 2) TB rfl ?_ ?_ ?_ ?_ ?_ ?_)
    (fun m4 hm4 => ?_)
  rotate_left 6
  subst hm4
  refine runs_seqs' (runs_mkZ (E := E) kk (70 + kk) _ (· = _) TB OUT ?_ ?_ (by omega) (by omega)
    rfl) (fun m5 hm5 => ?_)
  rotate_left 2
  subst hm5
  refine runs_seqs' (k2 := 0) ?_ (fun m6 hm6 => runs_seqs_nil hm6)
  refine runs_ops_cons' (E := E) (runs_monusw 4 4 4 OUT OUT 0 ?_ ?_ ?_ (by omega) ?_ ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_addw 4 4 0 0 Z Z ?_ ?_ ?_ (by omega) ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_const 3 2 ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_monusw 3 4 3 Z 2 (Z - 2) ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_load 0 3 (Z - 2) TB ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_const 3 kk ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_addw 0 0 3 TB kk (TB + kk) ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_const 3 70 ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_monusw 3 4 3 Z 70 (Z - 70) ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_)
  refine runs_ops_nil' ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  all_goals first
    | (intro c hc hc0 hc3 hc4; simp (disch := omega) only [Function.update_of_ne]; done)
    | (simp (disch := omega) only [Function.update_of_ne, Function.update_self, h0, h3, h4]; done)
    | (simp (disch := omega) only [Function.update_of_ne, Function.update_self, h0, h3, h4]; omega)
    | omega
theorem runs_body1 (kk : ℕ) (m : St) (Z a TB bitv : ℕ) (hZa : a + 70 < Z) (h0 : m.mem 0 = a)
    (h4 : m.mem 4 = Z) (hTB : m.mem (Z - 2) = TB) (hbit : (if a = 3 then TB else m.mem a) = bitv)
    (hbv : bitv ≤ 1) (hb : 2 * Z + 200 < 2 ^ E) (hkk : kk + 1 < Z) (hTBZ : TB < Z) :
    Runs τ J (body1 kk) m (fun t => t.mem 0 = a + (kk + 1) ∧ t.mem 3 = Z - 70 ∧
      t.mem (Z + a) = bitv ∧ t.cur = m.cur ∧
      ∀ c, c ≠ 0 → c ≠ 3 → c ≠ Z - 3 → c ≠ Z + a → t.mem c = m.mem c) (19 * bc E J) := by
  unfold body1
  refine runs_ops_cons' (E := E) (runs_const 3 3 ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_monusw 3 4 3 Z 3 (Z - 3) ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_store 3 0 (Z - 3) a ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_const 3 2 ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_monusw 3 4 3 Z 2 (Z - 2) ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_load 3 3 (Z - 2) TB ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_load 0 0 a bitv ?_ ?_ (by
    rw [← hbit]
    split_ifs with h
    · subst h; simp only [Function.update_self]
    · simp (disch := omega) only [Function.update_of_ne]) ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_const 3 3 ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_monusw 3 4 3 Z 3 (Z - 3) ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_load 3 3 (Z - 3) a ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_addw 3 4 3 Z a (Z + a) ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_store 3 0 (Z + a) bitv ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_const 0 3 ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_monusw 0 4 0 Z 3 (Z - 3) ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_load 0 0 (Z - 3) a ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_const 3 (kk + 1) ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_addw 0 0 3 a (kk + 1) (a + (kk + 1)) ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_const 3 70 ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_monusw 3 4 3 Z 70 (Z - 70) ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_)
  refine runs_ops_nil' ⟨?_, ?_, ?_, rfl, ?_⟩
  all_goals first
    | (intro c hc0 hc3 hcZ hcZa; simp (disch := omega) only [Function.update_of_ne]; done)
    | (simp (disch := omega) only [Function.update_of_ne, Function.update_self, h0, h4, hTB]; done)
    | (simp (disch := omega) only [Function.update_of_ne, Function.update_self, h0, h4, hTB]; omega)
    | omega
def RInv (kk TB OUT Z : ℕ) (o : List Bool) (s : St) (i : ℕ) (t : St) : Prop :=
  t.mem 0 = TB + kk + (kk + 1) * i ∧ t.mem 3 = Z - 70 ∧ t.mem 4 = Z ∧ t.mem (Z - 2) = TB ∧
    t.mem (Z - 4) = OUT ∧ t.cur = s.cur ∧
    (∀ i' < i, t.mem (Z + (TB + kk + (kk + 1) * i')) = (o[i']!).toNat) ∧
    (∀ c, c < Z - 4 → c ≠ 0 → c ≠ 3 → c ≠ 4 → t.mem c = s.mem c)
theorem runs_loop1 (kk : ℕ) (s : St) (o : List Bool) (TB OUT Z : ℕ)
    (hZ : Z = 70 + TB + kk + (kk + 1) * OUT) (h0 : s.mem 0 = 0) (h3 : s.mem 3 = TB)
    (hin : ∀ j < OUT, s.mem (TB + (kk + 1) * j + kk) = (o[j]!).toNat)
    (h4no : ∀ j < OUT, TB + kk + (kk + 1) * j ≠ 4) (hb : 2 * Z + 200 < 2 ^ E)
    (m : St) (hm : RInv kk TB OUT Z o s 0 m) :
    Runs τ J (loop1 kk) m (RInv kk TB OUT Z o s OUT)
      (OUT * (19 * bc E J + 2 * bc E J) + bc E J) := by
  have hle : ∀ i, i ≤ OUT → (kk + 1) * i ≤ (kk + 1) * OUT := fun i hi => Nat.mul_le_mul_left _ hi
  have hlt : ∀ i, i < OUT → (kk + 1) * i < (kk + 1) * OUT :=
    fun i hi => Nat.mul_lt_mul_of_pos_left hi (by omega)
  refine runs_loop (E := E) (RInv kk TB OUT Z o s) OUT (19 * bc E J) (by omega) (by omega)
    ?_ ?_ ?_ m hm
  · intro i t hi ht
    obtain ⟨h0', h3', -⟩ := ht
    have := hle i hi
    refine ⟨by omega, by omega, by omega⟩
  · intro i t hi ht
    obtain ⟨h0', h3', h4', hTB', hOUT', hcur', hbits', hrest'⟩ := ht
    have hi1 := hlt i hi
    refine ⟨by omega, ?_⟩
    have hs : s.mem (TB + kk + (kk + 1) * i) = (o[i]!).toNat := by
      rw [← hin i hi]; congr 1; ring
    have hbv : (o[i]!).toNat ≤ 1 := by cases o[i]! <;> simp
    refine (runs_body1 (E := E) kk t Z (TB + kk + (kk + 1) * i) TB (o[i]!).toNat (by omega) h0' h4'
      hTB' ?_ hbv hb (by omega) (by omega)).mono le_rfl ?_
    · split_ifs with h
      · rw [← hs, h, h3]
      · by_cases h0'' : TB + kk + (kk + 1) * i = 0
        · rw [← hs, h0'', h0]; rw [h0''] at h0'; exact h0'
        · rw [← hs]; exact hrest' _ (by omega) h0'' h (h4no i hi)
    · rintro t' ⟨g0, g3, gZa, gcur, grest⟩
      refine ⟨?_, g3, ?_, ?_, ?_, by rw [gcur, hcur'], ?_, ?_⟩
      · rw [g0]; ring
      · rw [grest 4 (by omega) (by omega) (by omega) (by omega)]; exact h4'
      · rw [grest _ (by omega) (by omega) (by omega) (by omega)]; exact hTB'
      · rw [grest _ (by omega) (by omega) (by omega) (by omega)]; exact hOUT'
      · intro i' hi'
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | h
        · have : (kk + 1) * i' < (kk + 1) * i := Nat.mul_lt_mul_of_pos_left h (by omega)
          rw [grest _ (by omega) (by omega) (by omega) (by omega)]; exact hbits' i' h
        · subst h; exact gZa
      · intro c hc hc0 hc3 hc4
        rw [grest c hc0 hc3 (by omega) (by omega)]; exact hrest' c hc hc0 hc3 hc4
  · intro t ht
    obtain ⟨h0', h3', -⟩ := ht
    omega
end HSK.RAM

end

section
namespace HSK.RAM
open TimeSpaceMA
def setupOps (kk : ℕ) : List Instr :=
  [.const 0 0, .const 5 1, .const 6 (kk + 1),
   .const 7 2, .monus 7 4 7, .load 7 7,
   .const 19 kk, .add 7 7 19, .add 7 7 4,
   .const 16 4, .monus 16 4 16, .load 16 16,
   .add 12 4 4,
   .const 8 0, .const 9 0, .const 10 1, .const 11 0, .const 15 0,
   .add 14 12 5]
def zblk : Cmd := ops [.store 14 0, .add 14 14 5]
def zinit : Cmd := Cmd.seqs (List.replicate 63 zblk)
def endNum : Cmd := ops [.add 11 11 5, .add 14 12 11, .store 14 9, .const 9 0, .const 10 1]
def dataBit : Cmd := Cmd.seqs [.ite 13 0 .skip (.op (.add 9 9 10)), ops [.add 10 10 10, .const 15 0]]
def body2 : Cmd :=
  Cmd.seqs [.op (.load 13 7), .ite 15 0 (.ite 13 0 endNum (.op (.const 15 1))) dataBit,
    ops [.add 7 7 6, .add 8 8 5]]
def loop2 : Cmd := .loop 16 8 body2
variable {τ : ℕ → Bool} {J E : ℕ}
theorem runs_setup (kk : ℕ) (m : St) (TB OUT Z : ℕ) (hZ : Z = 70 + TB + kk + (kk + 1) * OUT)
    (h4 : m.mem 4 = Z) (hTB : m.mem (Z - 2) = TB) (hOUT : m.mem (Z - 4) = OUT)
    (hb : 2 * Z + 200 < 2 ^ E) :
    Runs τ J (ops (setupOps kk)) m (fun t => t.mem 0 = 0 ∧ t.mem 4 = Z ∧ t.mem 5 = 1 ∧
      t.mem 6 = kk + 1 ∧ t.mem 7 = TB + kk + Z ∧ t.mem 8 = 0 ∧ t.mem 9 = 0 ∧ t.mem 10 = 1 ∧
      t.mem 11 = 0 ∧ t.mem 12 = Z + Z ∧ t.mem 14 = Z + Z + 1 ∧ t.mem 15 = 0 ∧ t.mem 16 = OUT ∧
      t.cur = m.cur ∧ ∀ c, 20 ≤ c → t.mem c = m.mem c) (19 * bc E J) := by
  have hO : OUT ≤ (kk + 1) * OUT := Nat.le_mul_of_pos_left _ (by omega)
  unfold setupOps
  refine runs_ops_cons' (E := E) (runs_const 0 0 ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_const 5 1 ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_const 6 (kk + 1) ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_const 7 2 ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_monusw 7 4 7 Z 2 (Z - 2) ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_load 7 7 (Z - 2) TB ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_const 19 kk ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_addw 7 7 19 TB kk (TB + kk) ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_addw 7 7 4 (TB + kk) Z (TB + kk + Z) ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_const 16 4 ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_monusw 16 4 16 Z 4 (Z - 4) ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_load 16 16 (Z - 4) OUT ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_addw 12 4 4 Z Z (Z + Z) ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_const 8 0 ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_const 9 0 ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_const 10 1 ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_const 11 0 ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_const 15 0 ?_ ?_ ?_)
  refine runs_ops_cons' (E := E) (runs_addw 14 12 5 (Z + Z) 1 (Z + Z + 1) ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_)
  refine runs_ops_nil' ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  all_goals first
    | (intro c hc; simp (disch := omega) only [Function.update_of_ne]; done)
    | (simp (disch := omega) only [Function.update_of_ne, Function.update_self, h4, hTB, hOUT]; done)
    | (simp (disch := omega) only [Function.update_of_ne, Function.update_self, h4, hTB, hOUT]; omega)
    | omega
theorem runs_zinit : ∀ (n : ℕ) (m : St) (q : ℕ), m.mem 14 = q → m.mem 0 = 0 → m.mem 5 = 1 →
    64 ≤ q → q + n < 2 ^ E →
    Runs τ J (Cmd.seqs (List.replicate n zblk)) m (fun t => t.mem 14 = q + n ∧ t.mem 0 = 0 ∧
      t.mem 5 = 1 ∧ t.cur = m.cur ∧ (∀ c, q ≤ c → c < q + n → t.mem c = 0) ∧
      (∀ c, c ≠ 14 → (c < q ∨ q + n ≤ c) → t.mem c = m.mem c)) (n * (2 * bc E J)) := by
  intro n
  induction n with
  | zero =>
    intro m q h14 h0 h5 hq hb
    refine (runs_seqs_nil ⟨by simpa using h14, h0, h5, rfl, fun c h1 h2 => by omega,
      fun c _ _ => rfl⟩).le (by simp)
  | succ n ih =>
    intro m q h14 h0 h5 hq hb
    refine (runs_seqs' (Q := fun t => t.mem = Function.update (Function.update m.mem q 0) 14 (q + 1)
        ∧ t.cur = m.cur) (k1 := ([Instr.store 14 0, .add 14 14 5]).length * bc E J)
      (k2 := n * (2 * bc E J)) ?_ ?_).le (le_of_eq (by simp; ring))
    · unfold zblk
      refine runs_ops_cons' (E := E) (runs_store 14 0 q 0 ?_ h14 h0 (by omega) (by omega)
        (by omega) (by omega))
      refine runs_ops_cons' (E := E) (runs_addw 14 14 5 q 1 (q + 1) ?_ ?_ ?_ rfl (by omega)
        (by omega) (by omega) (by omega))
      · exact runs_ops_nil' ⟨rfl, rfl⟩
      · simp (disch := omega) only [Function.update_of_ne, h14]
      · simp (disch := omega) only [Function.update_of_ne, h5]
    · intro m1 hm1
      refine (ih m1 (q + 1) ?_ ?_ ?_ (by omega) (by omega)).mono le_rfl ?_
      · rw [hm1.1]; simp (disch := omega) only [Function.update_self]
      · rw [hm1.1]; simp (disch := omega) only [Function.update_of_ne, h0]
      · rw [hm1.1]; simp (disch := omega) only [Function.update_of_ne, h5]
      · rintro t ⟨g14, g0, g5, gcur, gz, grest⟩
        refine ⟨by rw [g14]; omega, g0, g5, by rw [gcur, hm1.2], ?_, ?_⟩
        · intro c hc1 hc2
          rcases eq_or_ne c q with h | h
          · subst h; rw [grest c (by omega) (by omega), hm1.1]
            simp (disch := omega) only [Function.update_of_ne, Function.update_self]
          · exact gz c (by omega) (by omega)
        · intro c hc14 hc
          rw [grest c hc14 (by omega), hm1.1]
          simp (disch := omega) only [Function.update_of_ne]
end HSK.RAM

end

section
namespace HSK.RAM
open TimeSpaceMA
def Core (Z TB kk OUT : ℕ) (o : List Bool) (D : DS) (t : St) : Prop :=
  t.mem 0 = 0 ∧ t.mem 4 = Z ∧ t.mem 5 = 1 ∧ t.mem 6 = kk + 1 ∧ t.mem 12 = Z + Z ∧ t.mem 16 = OUT ∧
  t.mem 15 = D.st.toNat ∧ t.mem 9 = D.x ∧ t.mem 10 = D.pw ∧ t.mem 11 = D.acc.length ∧
  (∀ i < D.acc.length, t.mem (Z + Z + (i + 1)) = D.acc.getD i 0) ∧
  (∀ i, D.acc.length < i → i ≤ 63 → t.mem (Z + Z + i) = 0) ∧
  (∀ j' < OUT, t.mem (Z + (TB + kk + (kk + 1) * j')) = (o[j']!).toNat)
variable {τ : ℕ → Bool} {J E : ℕ}
theorem Core_upd {Z TB kk OUT : ℕ} {o : List Bool} {D : DS} {t : St} (d v c : ℕ) (hZ : 70 ≤ Z)
    (hd : d < 64) (h0 : d ≠ 0) (h4 : d ≠ 4) (h5 : d ≠ 5) (h6 : d ≠ 6) (h9 : d ≠ 9) (h10 : d ≠ 10)
    (h11 : d ≠ 11) (h12 : d ≠ 12) (h15 : d ≠ 15) (h16 : d ≠ 16) (hc : Core Z TB kk OUT o D t) :
    Core Z TB kk OUT o D ⟨Function.update t.mem d v, c⟩ := by
  obtain ⟨c0, c4, c5, c6, c12, c16, c15, c9, c10, c11, cS, cZ, cB⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro i hi; simp (disch := omega) only [Function.update_of_ne]; exact cS i hi)
    | (intro i hi hi'; simp (disch := omega) only [Function.update_of_ne]; exact cZ i hi hi')
    | (intro j hj; simp (disch := omega) only [Function.update_of_ne]; exact cB j hj)
    | (simp (disch := omega) only [Function.update_of_ne]; assumption)
theorem runs_endNum (t : St) (D : DS) (Z TB kk OUT : ℕ) (o : List Bool)
    (hZ : Z = 70 + TB + kk + (kk + 1) * OUT) (hc : Core Z TB kk OUT o D t) (hst : D.st = false)
    (hlen : D.acc.length < OUT) (hx : D.x < 2 ^ E) (hb : 3 * Z + 200 < 2 ^ E) :
    Runs τ J endNum t (fun t' => Core Z TB kk OUT o ⟨false, 0, 1, D.acc ++ [D.x]⟩ t' ∧
      t'.mem 7 = t.mem 7 ∧ t'.mem 8 = t.mem 8 ∧ t'.cur = t.cur) (5 * bc E J) := by
  have hO : OUT ≤ (kk + 1) * OUT := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨c0, c4, c5, c6, c12, c16, c15, c9, c10, c11, cS, cZ, cB⟩ := hc
  unfold endNum
  refine runs_ops_cons' (E := E) (runs_addw 11 11 5 D.acc.length 1 (D.acc.length + 1) ?_ c11 c5 rfl
    (by omega) (by omega) (by omega) (by omega))
  refine runs_ops_cons' (E := E) (runs_addw 14 12 11 (Z + Z) (D.acc.length + 1)
    (Z + Z + (D.acc.length + 1)) ?_ ?_ ?_ rfl (by omega) (by omega) (by omega) (by omega))
  rotate_left
  · simp (disch := omega) only [Function.update_of_ne, c12]
  · simp (disch := omega) only [Function.update_self]
  refine runs_ops_cons' (E := E) (runs_store 14 9 (Z + Z + (D.acc.length + 1)) D.x ?_ ?_ ?_
    (by omega) (by omega) (by omega) hx)
  rotate_left
  · simp (disch := omega) only [Function.update_self]
  · simp (disch := omega) only [Function.update_of_ne, c9]
  refine runs_ops_cons' (E := E) (runs_const 9 0 ?_ (by omega) (by omega))
  refine runs_ops_cons' (E := E) (runs_const 10 1 ?_ (by omega) (by omega))
  refine runs_ops_nil' ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, rfl⟩
  · simp (disch := omega) only [Function.update_of_ne, c0]
  · simp (disch := omega) only [Function.update_of_ne, c4]
  · simp (disch := omega) only [Function.update_of_ne, c5]
  · simp (disch := omega) only [Function.update_of_ne, c6]
  · simp (disch := omega) only [Function.update_of_ne, c12]
  · simp (disch := omega) only [Function.update_of_ne, c16]
  · simp (disch := omega) only [Function.update_of_ne, c15, hst]
  · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
  · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
  · simp (disch := omega) only [Function.update_of_ne, Function.update_self, List.length_append,
      List.length_singleton]
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · simp (disch := omega) only [Function.update_of_ne]
      rw [cS i h, List.getD_append _ _ _ _ h]
    · subst h
      simp (disch := omega) only [Function.update_of_ne, Function.update_self]
      rw [List.getD_append_right _ _ _ _ le_rfl]; simp
  · intro i hi hi'
    simp only [List.length_append, List.length_singleton] at hi
    simp (disch := omega) only [Function.update_of_ne]
    exact cZ i (by omega) hi'
  · intro j hj
    have : (kk + 1) * j < (kk + 1) * OUT := Nat.mul_lt_mul_of_pos_left hj (by omega)
    simp (disch := omega) only [Function.update_of_ne]
    exact cB j hj
  · simp (disch := omega) only [Function.update_of_ne]
  · simp (disch := omega) only [Function.update_of_ne]
theorem runs_marker (t : St) (D : DS) (Z TB kk OUT : ℕ) (o : List Bool) (hZ : 70 ≤ Z)
    (hc : Core Z TB kk OUT o D t) (h64 : 64 < 2 ^ E) :
    Runs τ J (.op (.const 15 1)) t (fun t' => (Core Z TB kk OUT o ⟨true, D.x, D.pw, D.acc⟩ t' ∧
      t'.mem 7 = t.mem 7 ∧ t'.mem 8 = t.mem 8 ∧ t'.cur = t.cur) ∧ t'.mem 0 < 2 ^ E) (bc E J) := by
  obtain ⟨c0, c4, c5, c6, c12, c16, c15, c9, c10, c11, cS, cZ, cB⟩ := hc
  refine runs_const 15 1 ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, rfl⟩, ?_⟩
    (by omega) (by omega)
  all_goals first
    | (intro i hi; simp (disch := omega) only [Function.update_of_ne]; exact cS i hi)
    | (intro i hi hi'; simp (disch := omega) only [Function.update_of_ne]; exact cZ i hi hi')
    | (intro j hj; simp (disch := omega) only [Function.update_of_ne]; exact cB j hj)
    | (simp (disch := omega) only [Function.update_of_ne, Function.update_self]; done)
    | (simp (disch := omega) only [Function.update_of_ne, Function.update_self]; assumption)
    | (simp (disch := omega) only [Function.update_of_ne, Function.update_self, c0,
        Bool.toNat_true]; done)
    | (simp (disch := omega) only [Function.update_of_ne, Function.update_self, c0,
        Bool.toNat_true]; omega)
theorem runs_dataBit (t : St) (D : DS) (b : Bool) (Z TB kk OUT : ℕ) (o : List Bool) (hZ : 70 ≤ Z)
    (hc : Core Z TB kk OUT o D t) (h13 : t.mem 13 = b.toNat) (hxp : D.x + D.pw < 2 ^ E)
    (hpp : D.pw + D.pw < 2 ^ E) (h64 : 64 < 2 ^ E) :
    Runs τ J dataBit t (fun t' =>
      Core Z TB kk OUT o ⟨false, D.x + (if b then D.pw else 0), D.pw + D.pw, D.acc⟩ t' ∧
      t'.mem 7 = t.mem 7 ∧ t'.mem 8 = t.mem 8 ∧ t'.cur = t.cur) (5 * bc E J) := by
  obtain ⟨c0, c4, c5, c6, c12, c16, c15, c9, c10, c11, cS, cZ, cB⟩ := hc
  unfold dataBit
  refine (runs_seqs' (Q := fun t1 => t1.mem = Function.update t.mem 9 (D.x + (if b then D.pw else 0))
      ∧ t1.cur = t.cur) (k1 := bc E J + 2 * bc E J)
    (k2 := ([Instr.add 10 10 10, .const 15 0]).length * bc E J + 0) ?_ ?_).le
    (by simp; omega)
  · refine runs_ite (E := E) ?_ ?_ (by omega) (by omega) (by rw [h13]; have := Bool.toNat_le b; omega)
      (by rw [c0]; omega)
    · intro hle
      have hb : b = false := by cases b <;> simp_all
      subst hb
      refine (runs_skip ⟨?_, rfl⟩).le (by omega)
      simp only [Bool.false_eq_true, if_false, Nat.add_zero]
      rw [← c9, Function.update_eq_self]
    · intro hle
      have hb : b = true := by cases b <;> simp_all
      subst hb
      refine runs_add 9 9 10 D.x D.pw ⟨⟨by simp, rfl⟩, ?_⟩ c9 c10 (by omega) (by omega) (by omega) hxp
      simp (disch := omega) only [Function.update_of_ne, c0]; omega
  · intro t1 ⟨ht1, hcur1⟩
    refine runs_seqs' (k2 := 0) ?_ (fun _ h => runs_seqs_nil h)
    refine runs_ops_cons' (E := E) (runs_addw 10 10 10 D.pw D.pw (D.pw + D.pw) ?_ ?_ ?_ rfl
      (by omega) (by omega) (by omega) hpp)
    rotate_left
    · rw [ht1]; simp (disch := omega) only [Function.update_of_ne, c10]
    · rw [ht1]; simp (disch := omega) only [Function.update_of_ne, c10]
    refine runs_ops_cons' (E := E) (runs_const 15 0 ?_ (by omega) (by omega))
    refine runs_ops_nil' ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals rw [ht1] <;> try rw [hcur1]
    all_goals first
      | (intro i hi; simp (disch := omega) only [Function.update_of_ne]; exact cS i hi)
      | (intro i hi hi'; simp (disch := omega) only [Function.update_of_ne]; exact cZ i hi hi')
      | (intro j hj; simp (disch := omega) only [Function.update_of_ne]; exact cB j hj)
      | (simp (disch := omega) only [Function.update_of_ne, Function.update_self]; done)
      | (simp (disch := omega) only [Function.update_of_ne, Function.update_self]; assumption)
      | (simp (disch := omega) only [Function.update_of_ne, Function.update_self, Bool.toNat_false])
def Inv2 (Z TB kk OUT : ℕ) (o : List Bool) (cr j : ℕ) (t : St) : Prop :=
  Core Z TB kk OUT o (drun (o.take j)) t ∧ t.mem 7 = Z + (TB + kk + (kk + 1) * j) ∧
    t.mem 8 = j ∧ t.cur = cr
theorem runs_body2 (Z TB kk OUT : ℕ) (o : List Bool) (cr j : ℕ) (t : St)
    (hZ : Z = 70 + TB + kk + (kk + 1) * OUT) (hlen : o.length = OUT) (hj : j < OUT)
    (hb : 3 * Z + 200 < 2 ^ E) (hE : 2 * 2 ^ OUT ≤ 2 ^ E) (hI : Inv2 Z TB kk OUT o cr j t) :
    Runs τ J body2 t (Inv2 Z TB kk OUT o cr (j + 1)) (12 * bc E J) := by
  have hO : OUT ≤ (kk + 1) * OUT := Nat.le_mul_of_pos_left _ (by omega)
  have hlt : (kk + 1) * j < (kk + 1) * OUT := Nat.mul_lt_mul_of_pos_left hj (by omega)
  have hle1 : (kk + 1) * (j + 1) ≤ (kk + 1) * OUT := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨hc, h7, h8, hcr⟩ := hI
  have hDB := DB_drun (o.take j)
  have htl : (o.take j).length = j := by simp [List.length_take]; omega
  rw [htl] at hDB
  obtain ⟨dx, dp1, dp2, dl⟩ := hDB
  have hpw : (drun (o.take j)).pw + (drun (o.take j)).pw ≤ 2 ^ OUT := by
    have : 2 ^ (j + 1) ≤ 2 ^ OUT := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this; omega
  have hbit := hc.2.2.2.2.2.2.2.2.2.2.2.2 j hj
  have hbv := Bool.toNat_le (o[j]!)
  unfold body2
  refine (runs_seqs' (Q := fun t1 => t1 = ⟨Function.update t.mem 13 (o[j]!).toNat, t.cur⟩)
    (k1 := bc E J) (k2 := (7 * bc E J + 2 * bc E J) +
      (([Instr.add 7 7 6, .add 8 8 5]).length * bc E J + 0))
    (runs_load 13 7 (Z + (TB + kk + (kk + 1) * j)) (o[j]!).toNat rfl h7 hbit (by omega) (by omega)
      (by omega) (by omega)) ?_).le (by simp; omega)
  intro t1 ht1
  subst ht1
  have hc1 := Core_upd (t := t) 13 (o[j]!).toNat t.cur (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hc
  refine runs_seqs' (Q := fun t2 => Core Z TB kk OUT o (dstep (drun (o.take j)) o[j]!) t2 ∧
      t2.mem 7 = t.mem 7 ∧ t2.mem 8 = t.mem 8 ∧ t2.cur = t.cur)
    (k1 := 7 * bc E J + 2 * bc E J) ?_ ?_
  · have c0 := hc1.1
    have c15 := hc1.2.2.2.2.2.2.1
    have c13 : (Function.update t.mem 13 (o[j]!).toNat) 13 = (o[j]!).toNat := by
      simp only [Function.update_self]
    have hst1 := Bool.toNat_le (drun (o.take j)).st
    refine runs_ite (E := E) ?_ ?_ (by omega) (by omega) (by simp only at c15 ⊢; omega)
      (by simp only at c0 ⊢; omega)
    · intro hle
      have hst : (drun (o.take j)).st = false := by
        simp only at hle c15 c0; rw [c15, c0] at hle
        cases h : (drun (o.take j)).st <;> simp_all
      refine (runs_ite (E := E) (k := 5 * bc E J) ?_ ?_ (by omega) (by omega)
        (by simp only [Function.update_self]; omega) (by simp only at c0 ⊢; omega)).le (by omega)
      · intro hle2
        have hbf : o[j]! = false := by
          simp only [Function.update_self] at hle2
          simp only at c0; rw [c0] at hle2
          cases h : o[j]! <;> simp_all
        refine (runs_endNum _ _ Z TB kk OUT o hZ hc1 hst (by omega) (by omega) hb).mono le_rfl ?_
        rintro t' ⟨g1, g7, g8, gcur⟩
        have e : dstep (drun (o.take j)) o[j]! =
            ⟨false, 0, 1, (drun (o.take j)).acc ++ [(drun (o.take j)).x]⟩ := by
          simp [dstep, hst, hbf]
        refine ⟨by rw [e]; exact g1, ?_, ?_, gcur⟩
        · rw [g7]; simp (disch := omega) only [Function.update_of_ne]
        · rw [g8]; simp (disch := omega) only [Function.update_of_ne]
      · intro hle2
        have hbt : o[j]! = true := by
          simp only [Function.update_self] at hle2
          simp only at c0; rw [c0] at hle2
          cases h : o[j]! <;> simp_all
        refine ((runs_marker (E := E) _ _ Z TB kk OUT o (by omega) hc1 (by omega)).le
          (by omega)).mono le_rfl ?_
        rintro t' ⟨⟨g1, g7, g8, gcur⟩, g0⟩
        have e : dstep (drun (o.take j)) o[j]! =
            ⟨true, (drun (o.take j)).x, (drun (o.take j)).pw, (drun (o.take j)).acc⟩ := by
          simp [dstep, hst, hbt]
        refine ⟨⟨by rw [e]; exact g1, ?_, ?_, gcur⟩, g0⟩
        · rw [g7]; simp (disch := omega) only [Function.update_of_ne]
        · rw [g8]; simp (disch := omega) only [Function.update_of_ne]
    · intro hle
      have hst : (drun (o.take j)).st = true := by
        simp only at hle c15 c0; rw [c15, c0] at hle
        cases h : (drun (o.take j)).st <;> simp_all
      refine ((runs_dataBit (E := E) _ _ (o[j]!) Z TB kk OUT o (by omega) hc1 c13 (by omega) (by omega)
        (by omega)).le (by omega)).mono le_rfl ?_
      rintro t' ⟨g1, g7, g8, gcur⟩
      have e : dstep (drun (o.take j)) o[j]! = ⟨false, (drun (o.take j)).x +
          (if o[j]! then (drun (o.take j)).pw else 0), (drun (o.take j)).pw + (drun (o.take j)).pw,
          (drun (o.take j)).acc⟩ := by
        simp [dstep, hst]
      refine ⟨⟨by rw [e]; exact g1, ?_, ?_, gcur⟩, by rw [g1.1]; omega⟩
      · rw [g7]; simp (disch := omega) only [Function.update_of_ne]
      · rw [g8]; simp (disch := omega) only [Function.update_of_ne]
  · rintro t2 ⟨hc2, h72, h82, hcur2⟩
    refine runs_seqs' (k2 := 0) ?_ (fun _ h => runs_seqs_nil h)
    refine runs_ops_cons' (E := E) (runs_addw 7 7 6 (Z + (TB + kk + (kk + 1) * j)) (kk + 1)
      (Z + (TB + kk + (kk + 1) * (j + 1))) ?_ (by rw [h72]; simp (disch := omega) only
        [Function.update_of_ne, h7]) hc2.2.2.2.1 (by ring) (by omega) (by omega) (by omega)
        (by omega))
    refine runs_ops_cons' (E := E) (runs_addw 8 8 5 j 1 (j + 1) ?_ ?_ ?_ rfl (by omega) (by omega)
      (by omega) (by omega))
    rotate_left
    · simp (disch := omega) only [Function.update_of_ne]; rw [h82]
      simp (disch := omega) only [Function.update_of_ne, h8]
    · simp (disch := omega) only [Function.update_of_ne]; exact hc2.2.2.1
    refine runs_ops_nil' ⟨?_, ?_, ?_, ?_⟩
    · rw [drun_take_succ o j (by omega)]
      exact Core_upd 8 (j + 1) _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Core_upd 7 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hc2)
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
    · show t2.cur = cr
      rw [hcur2]; exact hcr
theorem runs_loop2 (Z TB kk OUT : ℕ) (o : List Bool) (cr : ℕ) (t : St)
    (hZ : Z = 70 + TB + kk + (kk + 1) * OUT) (hlen : o.length = OUT)
    (hb : 3 * Z + 200 < 2 ^ E) (hE : 2 * 2 ^ OUT ≤ 2 ^ E) (hI : Inv2 Z TB kk OUT o cr 0 t) :
    Runs τ J loop2 t (Inv2 Z TB kk OUT o cr OUT) (OUT * (12 * bc E J + 2 * bc E J) + bc E J) := by
  have hO : OUT ≤ (kk + 1) * OUT := Nat.le_mul_of_pos_left _ (by omega)
  refine runs_loop (E := E) (Inv2 Z TB kk OUT o cr) OUT (12 * bc E J) (by omega) (by omega)
    ?_ ?_ ?_ t hI
  · intro i s hi hs
    refine ⟨?_, ?_, ?_⟩
    · rw [hs.1.2.2.2.2.2.1]; omega
    · rw [hs.2.2.1]; omega
    · rw [hs.1.1]; omega
  · intro i s hi hs
    refine ⟨?_, runs_body2 Z TB kk OUT o cr i s hZ hlen hi hb hE hs⟩
    rw [hs.1.2.2.2.2.2.1, hs.2.2.1]; omega
  · intro s hs
    rw [hs.1.2.2.2.2.2.1, hs.2.2.1]
end HSK.RAM

end

section
namespace HSK.RAM
open TimeSpaceMA
def body3 : Cmd := ops [.add 14 12 18, .load 19 14, .store 18 19, .add 18 18 5]
def loop3 : Cmd := .loop 17 18 body3
def tblk (j : ℕ) : Cmd := ops [.const 1 j, .add j 0 1, .load j j]
def tailJs : List ℕ := (List.range 62).map (fun i => 63 - i)
def tailCmd : Cmd :=
  Cmd.seqs [ops [.add 0 12 0], Cmd.seqs (tailJs.map tblk), tblk 1, .op (.load 0 0)]
def CInv (Z : ℕ) (l : List ℕ) (cr i : ℕ) (t : St) : Prop :=
  t.mem 0 = 0 ∧ t.mem 5 = 1 ∧ t.mem 12 = Z + Z ∧ t.mem 17 = l.length + 1 ∧ t.mem 18 = 64 + i ∧
    t.mem (Z + Z) = l.length ∧ (∀ i' < l.length, t.mem (Z + Z + (i' + 1)) = l.getD i' 0) ∧
    (∀ i', l.length < i' → i' ≤ 63 → t.mem (Z + Z + i') = 0) ∧
    (∀ c, 64 ≤ c → c < 64 + i → t.mem c = l.getD (c - 1) 0) ∧ t.cur = cr
variable {τ : ℕ → Bool} {J E : ℕ}
theorem runs_body3 (Z : ℕ) (l : List ℕ) (cr i : ℕ) (t : St) (hZ : 70 ≤ Z) (hlZ : l.length < Z)
    (hb : 3 * Z + 200 < 2 ^ E) (hl : ∀ i, l.getD i 0 < 2 ^ E) (hi : 64 + i ≤ l.length)
    (hI : CInv Z l cr i t) : Runs τ J body3 t (CInv Z l cr (i + 1)) (4 * bc E J) := by
  obtain ⟨c0, c5, c12, c17, c18, cW, cS, cZ, cC, ccr⟩ := hI
  have hv := cS (63 + i) (by omega)
  unfold body3
  refine runs_ops_cons' (E := E) (runs_addw 14 12 18 (Z + Z) (64 + i) (Z + Z + (63 + i + 1)) ?_ c12
    c18 (by omega) (by omega) (by omega) (by omega) (by omega))
  refine runs_ops_cons' (E := E) (runs_load 19 14 (Z + Z + (63 + i + 1)) (l.getD (63 + i) 0) ?_
    (by simp only [Function.update_self]) (by simp (disch := omega) only [Function.update_of_ne, hv])
    (by omega) (by omega) (by omega) (hl _))
  refine runs_ops_cons' (E := E) (runs_store 18 19 (64 + i) (l.getD (63 + i) 0) ?_
    (by simp (disch := omega) only [Function.update_of_ne, c18])
    (by simp (disch := omega) only [Function.update_self]) (by omega) (by omega) (by omega) (hl _))
  refine runs_ops_cons' (E := E) (runs_addw 18 18 5 (64 + i) 1 (64 + (i + 1)) ?_
    (by simp (disch := omega) only [Function.update_of_ne, c18])
    (by simp (disch := omega) only [Function.update_of_ne, c5]) (by omega) (by omega) (by omega)
    (by omega) (by omega))
  refine runs_ops_nil' ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ccr⟩
  · simp (disch := omega) only [Function.update_of_ne, c0]
  · simp (disch := omega) only [Function.update_of_ne, c5]
  · simp (disch := omega) only [Function.update_of_ne, c12]
  · simp (disch := omega) only [Function.update_of_ne, c17]
  · simp (disch := omega) only [Function.update_self]
  · simp (disch := omega) only [Function.update_of_ne, cW]
  · intro i' hi'
    simp (disch := omega) only [Function.update_of_ne]; exact cS i' hi'
  · intro i' hi' hi''
    simp (disch := omega) only [Function.update_of_ne]; exact cZ i' hi' hi''
  · intro c hc hc'
    rcases eq_or_ne c (64 + i) with h | h
    · subst h
      simp (disch := omega) only [Function.update_of_ne, Function.update_self]
      congr 1; omega
    · simp (disch := omega) only [Function.update_of_ne]; exact cC c hc (by omega)
theorem runs_loop3 (Z : ℕ) (l : List ℕ) (cr : ℕ) (t : St) (hZ : 70 ≤ Z) (hlZ : l.length < Z)
    (hb : 3 * Z + 200 < 2 ^ E) (hl : ∀ i, l.getD i 0 < 2 ^ E) (hI : CInv Z l cr 0 t) :
    Runs τ J loop3 t (CInv Z l cr (l.length + 1 - 64))
      ((l.length + 1 - 64) * (4 * bc E J + 2 * bc E J) + bc E J) := by
  refine runs_loop (E := E) (CInv Z l cr) (l.length + 1 - 64) (4 * bc E J) (by omega) (by omega)
    ?_ ?_ ?_ t hI
  · intro i s hi hs
    refine ⟨?_, ?_, ?_⟩
    · rw [hs.2.2.2.1]; omega
    · rw [hs.2.2.2.2.1]; omega
    · rw [hs.1]; omega
  · intro i s hi hs
    refine ⟨?_, runs_body3 Z l cr i s hZ hlZ hb hl (by omega) hs⟩
    rw [hs.2.2.2.1, hs.2.2.2.2.1]; omega
  · intro s hs
    rw [hs.2.2.2.1, hs.2.2.2.2.1]; omega
theorem runs_tblk (W j : ℕ) (t : St) (hj1 : 1 ≤ j) (hj : j ≤ 63) (h0 : t.mem 0 = W) (hW : 64 ≤ W)
    (hb : W + 64 < 2 ^ E) (hv : t.mem (W + j) < 2 ^ E) :
    Runs τ J (tblk j) t (fun t' => t'.mem = Function.update (Function.update
      (Function.update t.mem 1 j) j (W + j)) j (t.mem (W + j)) ∧ t'.cur = t.cur) (3 * bc E J) := by
  unfold tblk
  refine runs_ops_cons' (E := E) (runs_const 1 j ?_ (by omega) (by omega))
  refine runs_ops_cons' (E := E) (runs_addw j 0 1 W j (W + j) ?_
    (by simp (disch := omega) only [Function.update_of_ne, h0])
    (by simp (disch := omega) only [Function.update_self]) rfl (by omega) (by omega) (by omega)
    (by omega))
  refine runs_ops_cons' (E := E) (runs_load j j (W + j) (t.mem (W + j)) ?_
    (by simp (disch := omega) only [Function.update_self])
    (by simp (disch := omega) only [Function.update_of_ne]) (by omega) (by omega) (by omega) hv)
  exact runs_ops_nil' ⟨rfl, rfl⟩
theorem runs_tblks (W : ℕ) : ∀ (js : List ℕ) (t : St), js.Nodup → (∀ j ∈ js, 2 ≤ j ∧ j ≤ 63) →
    t.mem 0 = W → 64 ≤ W → W + 64 < 2 ^ E → (∀ j ∈ js, t.mem (W + j) < 2 ^ E) →
    Runs τ J (Cmd.seqs (js.map tblk)) t (fun t' => t'.mem 0 = W ∧
      (∀ j ∈ js, t'.mem j = t.mem (W + j)) ∧ (∀ c, c ∉ js → c ≠ 1 → t'.mem c = t.mem c) ∧
      t'.cur = t.cur) (js.length * (3 * bc E J)) := by
  intro js
  induction js with
  | nil =>
    intro t _ _ h0 _ _ _
    exact (runs_seqs_nil ⟨h0, by simp, fun c _ _ => rfl, rfl⟩).le (by simp)
  | cons j js ih =>
    intro t hnd hjs h0 hW hb hv
    have hj := hjs j (by simp)
    have hnd' := List.nodup_cons.1 hnd
    refine (runs_seqs' (k1 := 3 * bc E J) (k2 := js.length * (3 * bc E J))
      (runs_tblk W j t (by omega) hj.2 h0 hW hb (hv j (by simp))) ?_).le
      (le_of_eq (by simp [List.length_cons]; ring))
    rintro t1 ⟨ht1, hcur1⟩
    refine (ih t1 hnd'.2 (fun j' h => hjs j' (by simp [h])) ?_ hW hb ?_).mono le_rfl ?_
    · rw [ht1]; simp (disch := omega) only [Function.update_of_ne, h0]
    · intro j' hj'
      have := hjs j' (by simp [hj'])
      rw [ht1]; simp (disch := omega) only [Function.update_of_ne]; exact hv j' (by simp [hj'])
    · rintro t' ⟨g0, gjs, grest, gcur⟩
      refine ⟨g0, ?_, ?_, by rw [gcur, hcur1]⟩
      · intro j' hj'
        rcases List.mem_cons.1 hj' with h | h
        · subst h
          rw [grest j' hnd'.1 (by omega), ht1]
          simp only [Function.update_self]
        · have := hjs j' (by simp [h])
          rw [gjs j' h, ht1]; simp (disch := omega) only [Function.update_of_ne]
      · intro c hc hc1
        have hc' : c ≠ j := fun h => hc (by simp [h])
        rw [grest c (fun h => hc (by simp [h])) hc1, ht1]
        simp (disch := omega) only [Function.update_of_ne]
theorem tailJs_spec : tailJs.Nodup ∧ ∀ j, j ∈ tailJs ↔ 2 ≤ j ∧ j ≤ 63 := by
  refine ⟨?_, ?_⟩
  · unfold tailJs
    refine List.Nodup.map_on ?_ List.nodup_range
    intro a ha b hb h
    simp only [List.mem_range] at ha hb
    omega
  · intro j
    unfold tailJs
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · intro h; exact ⟨63 - j, by omega, by omega⟩
theorem runs_tail (W : ℕ) (t : St) (h0 : t.mem 0 = 0) (h12 : t.mem 12 = W) (hW : 64 ≤ W)
    (hb : W + 64 < 2 ^ E) (hv : ∀ j, j ≤ 63 → t.mem (W + j) < 2 ^ E) :
    Runs τ J tailCmd t (fun t' => t'.mem 0 = t.mem W ∧
      (∀ j, 1 ≤ j → j ≤ 63 → t'.mem j = t.mem (W + j)) ∧ ∀ c, 64 ≤ c → t'.mem c = t.mem c)
      (200 * bc E J) := by
  have hv0 := hv 0 (by omega)
  rw [Nat.add_zero] at hv0
  obtain ⟨hnd, hmem⟩ := tailJs_spec
  unfold tailCmd
  refine (runs_seqs' (Q := fun t1 => t1 = ⟨Function.update t.mem 0 W, t.cur⟩)
    (k1 := ([Instr.add 0 12 0]).length * bc E J)
    (k2 := tailJs.length * (3 * bc E J) + (3 * bc E J + (bc E J + 0))) ?_ ?_).le
    (by simp [tailJs]; omega)
  · refine runs_ops_cons' (E := E) (runs_addw 0 12 0 W 0 W ?_ h12 h0 (by omega) (by omega)
      (by omega) (by omega) (by omega))
    exact runs_ops_nil' rfl
  intro t1 ht1
  subst ht1
  refine runs_seqs' (runs_tblks W tailJs _ hnd (fun j h => (hmem j).1 h)
    (by simp only [Function.update_self]) hW hb ?_) ?_
  · intro j hj
    have := (hmem j).1 hj
    simp (disch := omega) only [Function.update_of_ne]; exact hv j (by omega)
  rintro t2 ⟨g0, gjs, grest, gcur⟩
  refine runs_seqs' (runs_tblk W 1 t2 le_rfl (by omega) g0 hW hb ?_) ?_
  · rw [grest _ (fun h => by have := (hmem _).1 h; omega) (by omega)]
    simp (disch := omega) only [Function.update_of_ne]; exact hv 1 (by omega)
  rintro t3 ⟨h3, hcur3⟩
  refine runs_seqs' (runs_load (E := E) (P := (· = _)) 0 0 W (t.mem W) rfl ?_ ?_ (by omega)
    (by omega) (by omega) hv0) (fun t4 h4 => runs_seqs_nil ?_)
  · rw [h3]; simp (disch := omega) only [Function.update_of_ne, g0]
  · rw [h3]; simp (disch := omega) only [Function.update_of_ne]
    rw [grest _ (fun h => by have := (hmem _).1 h; omega) (by omega)]
    simp (disch := omega) only [Function.update_of_ne]
  subst h4
  refine ⟨by simp only [Function.update_self], ?_, ?_⟩
  · intro j hj1 hj
    simp (disch := omega) only [Function.update_of_ne]
    rw [h3]
    rcases eq_or_ne j 1 with h | h
    · subst h; simp (disch := omega) only [Function.update_self, Function.update_of_ne]
      rw [grest _ (fun h => by have := (hmem _).1 h; omega) (by omega)]
      simp (disch := omega) only [Function.update_of_ne]
    · simp (disch := omega) only [Function.update_of_ne]
      rw [gjs j ((hmem j).2 ⟨by omega, hj⟩)]
      simp (disch := omega) only [Function.update_of_ne]
  · intro c hc
    simp (disch := omega) only [Function.update_of_ne]
    rw [h3]; simp (disch := omega) only [Function.update_of_ne]
    rw [grest _ (fun h => by have := (hmem _).1 h; omega) (by omega)]
    simp (disch := omega) only [Function.update_of_ne]
end HSK.RAM

end


