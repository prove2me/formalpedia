-- Prove2me | Definitions.hex_b4.hex_a3.Def_StationaryBipMatching_RAMU1
-- name    : StationaryBipMatching_RAMU1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T05:49:45.543843+00:00
-- url     : https://prove2.me/theorems/b4a38c3b-42b7-5af8-85ba-367d36dbe924
-- title:
--   Real-RAM library for Algorithm 3, part 1: program layer, proposal order, separation routine
-- statement:
--   Library, part 1 of 3, for the real-RAM implementation of Algorithm 3 (AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Appendix E.1, p. 43) in the real-RAM model of `Def_StationaryBipMatching_RealRAM`.
--
--   It provides:
--
--   1. a structured-program layer over the real-RAM: memories $(\mathrm{nat},\mathrm{real})$, commands (sequencing, register comparisons, counting loops), a big-step semantics with step bounds, and a compiler to machine code whose runs realise the semantics;
--   2. the proposal order of Algorithm 3 as a lexicographic key $(-r_{i,j},\ i,\ \text{identity})$, the sorted positions and their ranks, and invariants of pivotal sampling;
--   3. the separation routine for the (TLPoff)/(TLPon) feasible region: it checks the equalities $x_{i,a}+\sum_j x_{i,j}=\lambda_i$, nonnegativity, and the constraints $\sum_{i\in H}x_{i,j}\le\gamma_j\bigl(1-e^{-\sum_{i\in H}\lambda_i/\mu_i}\bigr)$ only for the threshold sets $H=\{i : \lambda_{i_0}/\mu_{i_0}\ \text{order}\}$, and outputs a separating hyperplane on rejection.
--
--   **Formalization Note** All declarations live in the namespace `SBMRam`; the file contains only definitions and their proved lemmas.
-- source:
--   AmaniHamedani-Aouad-Pollner-Saberi, arXiv:2411.08218v1, Appendix E.1 (Algorithm 3, p. 43), Claim 2.2 proof (Appendix C.2, p. 30)

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals
namespace SBMRam
open StationaryBipMatching
structure Mem where
  nat : ℕ → ℕ
  real : ℕ → ℝ
def Mem.at (s : Mem) (p : ℕ) : RAMState := ⟨p, s.nat, s.real⟩
def Mem.N (s : Mem) (i v : ℕ) : Mem := ⟨Function.update s.nat i v, s.real⟩
noncomputable def Mem.R (s : Mem) (i : ℕ) (v : ℝ) : Mem := ⟨s.nat, Function.update s.real i v⟩
@[simp] lemma Mem.N_nat (s : Mem) (i v : ℕ) : (s.N i v).nat = Function.update s.nat i v := rfl
@[simp] lemma Mem.N_real (s : Mem) (i v : ℕ) : (s.N i v).real = s.real := rfl
@[simp] lemma Mem.R_nat (s : Mem) (i : ℕ) (v : ℝ) : (s.R i v).nat = s.nat := rfl
@[simp] lemma Mem.R_real (s : Mem) (i : ℕ) (v : ℝ) : (s.R i v).real = Function.update s.real i v := rfl
@[simp] lemma Mem.at_pc (s : Mem) (p : ℕ) : (s.at p).pc = p := rfl
@[simp] lemma Mem.at_nat (s : Mem) (p : ℕ) : (s.at p).nat = s.nat := rfl
@[simp] lemma Mem.at_real (s : Mem) (p : ℕ) : (s.at p).real = s.real := rfl
noncomputable def exec : Instr → Mem → Mem
  | .natConst d v, s => s.N d v
  | .realConst d v, s => s.R d (v : ℝ)
  | .natCopy d a, s => s.N d (s.nat a)
  | .realCopy d a, s => s.R d (s.real a)
  | .natAdd d a b, s => s.N d (s.nat a + s.nat b)
  | .natSub d a b, s => s.N d (s.nat a - s.nat b)
  | .natMul d a b, s => s.N d (s.nat a * s.nat b)
  | .natLoad d a, s => s.N d (s.nat (s.nat a))
  | .natStore a r, s => s.N (s.nat a) (s.nat r)
  | .realAdd d a b, s => s.R d (s.real a + s.real b)
  | .realSub d a b, s => s.R d (s.real a - s.real b)
  | .realMul d a b, s => s.R d (s.real a * s.real b)
  | .realDiv d a b, s => s.R d (s.real a / s.real b)
  | .realExp d a, s => s.R d (Real.exp (s.real a))
  | .realLoad d a, s => s.R d (s.real (s.nat a))
  | .realStore a r, s => s.R (s.nat a) (s.real r)
  | .natToReal d a, s => s.R d (s.nat a : ℝ)
  | _, s => s
def Plain : Instr → Prop
  | .branchNatLE .. => False
  | .branchRealLE .. => False
  | .jump _ => False
  | .halt => False
  | .convexOpt .. => False
  | _ => True
lemma plain_step {ins : Instr} (h : Plain ins) (s : Mem) (p : ℕ) :
    basicStep ins (s.at p) = (exec ins s).at (p+1) := by
  cases ins <;> simp_all [Plain, basicStep, exec, Mem.at, Mem.N, Mem.R]
inductive Cmd where
  | atom (ins : Instr)
  | skip
  | seq (a b : Cmd)
  | condR (i j : ℕ) (a b : Cmd)
  | condN (i j : ℕ) (a b : Cmd)
  | loop (i j : ℕ) (body : Cmd)
def Cmd.len : Cmd → ℕ
  | .atom _ => 1
  | .skip => 0
  | .seq a b => a.len + b.len
  | .condR _ _ a b => 1 + a.len + 1 + b.len
  | .condN _ _ a b => 1 + a.len + 1 + b.len
  | .loop _ _ a => 1 + a.len + 1
def Cmd.code : Cmd → ℕ → List Instr
  | .atom ins, _ => [ins]
  | .skip, _ => []
  | .seq a b, p => a.code p ++ b.code (p + a.len)
  | .condR i j a b, p => [.branchRealLE i j (p+1) (p+1+a.len+1)] ++ a.code (p+1) ++
      [.jump (p+1+a.len+1+b.len)] ++ b.code (p+1+a.len+1)
  | .condN i j a b, p => [.branchNatLE i j (p+1) (p+1+a.len+1)] ++ a.code (p+1) ++
      [.jump (p+1+a.len+1+b.len)] ++ b.code (p+1+a.len+1)
  | .loop i j a, p => [.branchNatLE j i (p+1+a.len+1) (p+1)] ++ a.code (p+1) ++ [.jump p]
@[simp] theorem Cmd.length_code (a : Cmd) (p : ℕ) : (a.code p).length = a.len := by
  induction a generalizing p <;> simp_all [code, len] <;> omega
inductive Ev : Cmd → Mem → Mem → ℕ → Prop where
  | atom {ins s} : Plain ins → Ev (.atom ins) s (exec ins s) 1
  | skip {s} : Ev .skip s s 0
  | seq {a b s t u k l} : Ev a s t k → Ev b t u l → Ev (.seq a b) s u (k+l)
  | yesR {i j a b s t k} : s.real i ≤ s.real j → Ev a s t k → Ev (.condR i j a b) s t (k+2)
  | noR {i j a b s t k} : ¬ s.real i ≤ s.real j → Ev b s t k → Ev (.condR i j a b) s t (k+1)
  | yesN {i j a b s t k} : s.nat i ≤ s.nat j → Ev a s t k → Ev (.condN i j a b) s t (k+2)
  | noN {i j a b s t k} : ¬ s.nat i ≤ s.nat j → Ev b s t k → Ev (.condN i j a b) s t (k+1)
  | stop {i j a s} : s.nat j ≤ s.nat i → Ev (.loop i j a) s s 1
  | step {i j a s t u k l} : s.nat i < s.nat j → Ev a s t k → Ev (.loop i j a) t u l →
      Ev (.loop i j a) s u (k+l+2)
  | mono {a s t k l} : Ev a s t k → k ≤ l → Ev a s t l
def Stepper (code : List Instr) (R : ℕ → RAMState → Option (RAMState × ℕ)) : Prop :=
  ∀ f (s : RAMState) ins, code[s.pc]? = some ins → ins ≠ .halt →
    (∀ a b c d e g, ins ≠ .convexOpt a b c d e g) →
    R (f+1) s = (R f (basicStep ins s)).map (fun p => (p.1, p.2+1))
def Trace (R : ℕ → RAMState → Option (RAMState × ℕ)) (i j : ℕ) (s t : Mem) (k : ℕ) : Prop :=
  ∃ l ≤ k, ∀ f, R (l+f) (s.at i) = (R f (t.at j)).map (fun p => (p.1, p.2+l))
def Has (code : List Instr) (i : ℕ) (a : List Instr) : Prop :=
  ∃ l r, code = l ++ a ++ r ∧ l.length = i
variable {code a b : List Instr} {R : ℕ → RAMState → Option (RAMState × ℕ)}
  {i j m : ℕ} {s t u : Mem} {k l : ℕ}
lemma Has.left (h : Has code i (a++b)) : Has code i a := by
  obtain ⟨l,r,h,hi⟩ := h
  exact ⟨l,b++r,by rw [h];simp,hi⟩
lemma Has.right (h : Has code i (a++b)) : Has code (i+a.length) b := by
  obtain ⟨l,r,h,hi⟩ := h
  exact ⟨l++a,r,by rw [h];simp,by simp [hi]⟩
lemma Has.get {x : Instr} (h : Has code i [x]) : code[i]? = some x := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  simp
lemma Trace.trans (h : Trace R i j s t k) (g : Trace R j m t u l) : Trace R i m s u (k+l) := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := g
  refine ⟨a+b,by omega,fun f => ?_⟩
  rw [Nat.add_assoc,ea,eb,Option.map_map]
  congr 1; funext p; simp [Function.comp, Nat.add_assoc, Nat.add_comm b a]
lemma Trace.mono (h : Trace R i j s t k) (hle : k ≤ l) : Trace R i j s t l := by
  obtain ⟨a,ha,ea⟩ := h
  exact ⟨a,by omega,ea⟩
lemma Trace.refl : Trace R i i s s 0 := ⟨0,le_rfl,fun f => by simp⟩
lemma Trace.one (hR : Stepper code R) {ins : Instr} (h : code[i]? = some ins) (hh : ins ≠ .halt)
    (hc : ∀ a b c d e g, ins ≠ .convexOpt a b c d e g) {s' : RAMState}
    (e : basicStep ins (s.at i) = s') (ht : s' = t.at j) : Trace R i j s t 1 := by
  refine ⟨1,le_rfl,fun f => ?_⟩
  rw [Nat.add_comm, hR f (s.at i) ins (by simpa using h) hh hc, e, ht]
theorem realize (hR : Stepper code R) {c : Cmd} (e : Ev c s t k) (h : Has code i (c.code i)) :
    Trace R i (i+c.len) s t k := by
  induction e generalizing i with
  | @atom ins v hp =>
    simp only [Cmd.code, Cmd.len] at h ⊢
    have hh : ins ≠ .halt := by rintro rfl; exact hp
    have hc : ∀ a b c d e g, ins ≠ .convexOpt a b c d e g := by rintro _ _ _ _ _ _ rfl; exact hp
    exact Trace.one hR h.get hh hc (plain_step hp v i) rfl
  | skip => simpa [Cmd.len] using Trace.refl
  | seq e f ih jh =>
    rw [Cmd.code] at h
    rw [Cmd.len,← Nat.add_assoc]
    exact (ih h.left).trans (jh (by simpa only [Cmd.length_code] using h.right))
  | @yesR ii jj aa bb v tt kk hl e ih =>
    rw [Cmd.code] at h
    have y : Trace R i (i+1) v v 1 :=
      Trace.one hR h.left.left.left.get (by simp) (by simp) rfl (by simp [basicStep, hl, Mem.at])
    have z := y.trans (ih h.left.left.right)
    have j := h.left.right
    simp only [List.length_append,List.length_singleton,Cmd.length_code,← Nat.add_assoc] at j
    have w : Trace R (i+1+aa.len) (i + (1 + aa.len + 1 + bb.len)) tt tt 1 :=
      Trace.one hR j.get (by simp) (by simp) rfl (by simp [basicStep, Mem.at]; omega)
    rw [Cmd.len]
    exact (z.trans w).mono (by omega)
  | @noR ii jj aa bb v _ _ hl e ih =>
    rw [Cmd.code] at h
    have y : Trace R i (i+1+aa.len+1) v v 1 :=
      Trace.one hR h.left.left.left.get (by simp) (by simp) rfl (by simp [basicStep, hl, Mem.at])
    have j := h.right
    simp only [List.length_append,List.length_singleton,Cmd.length_code,← Nat.add_assoc] at j
    rw [Cmd.len]
    have := y.trans (ih j)
    rw [show i + 1 + aa.len + 1 + bb.len = i + (1 + aa.len + 1 + bb.len) by omega] at this
    exact this.mono (by omega)
  | @yesN ii jj aa bb v tt kk hl e ih =>
    rw [Cmd.code] at h
    have y : Trace R i (i+1) v v 1 :=
      Trace.one hR h.left.left.left.get (by simp) (by simp) rfl (by simp [basicStep, hl, Mem.at])
    have z := y.trans (ih h.left.left.right)
    have j := h.left.right
    simp only [List.length_append,List.length_singleton,Cmd.length_code,← Nat.add_assoc] at j
    have w : Trace R (i+1+aa.len) (i + (1 + aa.len + 1 + bb.len)) tt tt 1 :=
      Trace.one hR j.get (by simp) (by simp) rfl (by simp [basicStep, Mem.at]; omega)
    rw [Cmd.len]
    exact (z.trans w).mono (by omega)
  | @noN ii jj aa bb v _ _ hl e ih =>
    rw [Cmd.code] at h
    have y : Trace R i (i+1+aa.len+1) v v 1 :=
      Trace.one hR h.left.left.left.get (by simp) (by simp) rfl (by simp [basicStep, hl, Mem.at])
    have j := h.right
    simp only [List.length_append,List.length_singleton,Cmd.length_code,← Nat.add_assoc] at j
    rw [Cmd.len]
    have := y.trans (ih j)
    rw [show i + 1 + aa.len + 1 + bb.len = i + (1 + aa.len + 1 + bb.len) by omega] at this
    exact this.mono (by omega)
  | @stop ii jj aa v hl =>
    rw [Cmd.code] at h
    rw [Cmd.len]
    exact Trace.one hR h.left.left.get (by simp) (by simp) rfl
      (by simp [basicStep, hl, Mem.at]; omega)
  | @step ii jj aa v tt uu _ _ hl e f ih jh =>
    have g := h
    rw [Cmd.code] at g
    have y : Trace R i (i+1) v v 1 :=
      Trace.one hR g.left.left.get (by simp) (by simp) rfl
        (by simp [basicStep, Mem.at, not_le.mpr hl])
    have j := g.right
    simp only [List.length_append,List.length_singleton,Cmd.length_code,← Nat.add_assoc] at j
    have w : Trace R (i+1+aa.len) i tt tt 1 :=
      Trace.one hR j.get (by simp) (by simp) rfl (by simp [basicStep, Mem.at])
    exact (((y.trans (ih g.left.right)).trans w).trans (jh h)).mono (by omega)
  | mono e hle ih => exact (ih h).mono hle
theorem stepper_run (O : ConvexOracle) (P : Program) (b : ℕ) : Stepper P.main (run O P b) := by
  intro f s ins h hh hc
  rw [run, h]
  cases ins <;> first | rfl | (exact absurd rfl hh) | (exact absurd rfl (hc _ _ _ _ _ _))
theorem stepper_plain (code : List Instr) : Stepper code (runPlain code) := by
  intro f s ins h hh hc
  rw [runPlain, h]
  cases ins <;> first | rfl | (exact absurd rfl hh) | (exact absurd rfl (hc _ _ _ _ _ _))
theorem run_halt (O : ConvexOracle) (P : Program) (b f : ℕ) (s : Mem) (i : ℕ)
    (h : P.main[i]? = some .halt) : run O P b (f+1) (s.at i) = some (s.at i, 0) := by
  rw [run]; simp [h]
theorem runPlain_halt (code : List Instr) (f : ℕ) (s : Mem) (i : ℕ)
    (h : code[i]? = some .halt) : runPlain code (f+1) (s.at i) = some (s.at i, 0) := by
  rw [runPlain]; simp [h]
theorem runPlain_mono (code : List Instr) :
    ∀ f (s : RAMState) p, runPlain code f s = some p → runPlain code (f+1) s = some p
  | 0, s, p, h => by simp [runPlain] at h
  | f+1, s, p, h => by
    rw [runPlain] at h ⊢
    rcases hc : code[s.pc]? with _ | ins
    · simp [hc] at h
    · simp only [hc] at h ⊢
      cases ins <;> simp only at h ⊢ <;> first
        | exact h
        | (obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
           exact Option.map_eq_some_iff.mpr ⟨q, runPlain_mono code f _ q hq, rfl⟩)
theorem runPlain_mono' (code : List Instr) {f g : ℕ} (hfg : f ≤ g) {s : RAMState} {p}
    (h : runPlain code f s = some p) : runPlain code g s = some p := by
  induction hfg with
  | refl => exact h
  | step _ ih => exact runPlain_mono code _ _ _ ih
theorem run_mono (O : ConvexOracle) (P : Program) (b : ℕ) :
    ∀ f (s : RAMState) p, run O P b f s = some p → run O P b (f+1) s = some p
  | 0, s, p, h => by simp [run] at h
  | f+1, s, p, h => by
    rw [run] at h ⊢
    rcases hc : P.main[s.pc]? with _ | ins
    · simp [hc] at h
    · simp only [hc] at h ⊢
      cases ins <;> simp only at h ⊢
      all_goals first
        | exact h
        | (obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
           exact Option.map_eq_some_iff.mpr ⟨q, run_mono O P b f _ q hq, rfl⟩)
        | (split_ifs at h ⊢ with hv
           · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
             exact Option.map_eq_some_iff.mpr ⟨q, run_mono O P b f _ q hq, rfl⟩)
theorem run_mono' (O : ConvexOracle) (P : Program) (b : ℕ) {f g : ℕ} (hfg : f ≤ g)
    {s : RAMState} {p} (h : run O P b f s = some p) : run O P b g s = some p := by
  induction hfg with
  | refl => exact h
  | step _ ih => exact run_mono O P b _ _ _ ih
theorem Ev.forLoop {c j : ℕ} {body : Cmd} {N K : ℕ} (P : ℕ → Mem → Prop)
    (hb : ∀ n < N, ∀ s, P n s → s.nat c = n → s.nat j = N →
      ∃ t, Ev body s t K ∧ P (n+1) t ∧ t.nat c = n+1 ∧ t.nat j = N) :
    ∀ n ≤ N, ∀ s, P n s → s.nat c = n → s.nat j = N →
      ∃ t, Ev (.loop c j body) s t ((N-n)*(K+2)+1) ∧ P N t := by
  intro n hn
  induction h : N - n generalizing n with
  | zero =>
    intro s hP hc hj
    have : n = N := by omega
    subst this
    exact ⟨s, Ev.mono (Ev.stop (by omega)) (by simp), hP⟩
  | succ d ih =>
    intro s hP hc hj
    obtain ⟨t, et, ht, htc, htj⟩ := hb n (by omega) s hP hc hj
    obtain ⟨u, eu, hu⟩ := ih (n+1) (by omega) (by omega) t ht htc htj
    refine ⟨u, Ev.mono (Ev.step (by omega) et eu) ?_, hu⟩
    nlinarith
def block : List Instr → Cmd
  | [] => .skip
  | ins :: rest => .seq (.atom ins) (block rest)
noncomputable def execList : List Instr → Mem → Mem
  | [], s => s
  | ins :: rest, s => execList rest (exec ins s)
theorem Ev.block {l : List Instr} (h : ∀ ins ∈ l, Plain ins) (s : Mem) :
    Ev (block l) s (execList l s) l.length := by
  induction l generalizing s with
  | nil => exact Ev.skip
  | cons ins rest ih =>
    have := Ev.seq (Ev.atom (s := s) (h ins (by simp))) (ih (fun x hx => h x (by simp [hx])) (exec ins s))
    simpa [SBMRam.block, execList, Nat.add_comm] using this
end SBMRam
namespace SBMRam
open StationaryBipMatching
open scoped Classical
variable {m k : ℕ}
noncomputable def cmp (M : Market m k) (j : Fin k) (a b : ℕ × Fin m) : Bool :=
  if M.reward a.2 j = M.reward b.2 j then
    (if a.2 = b.2 then decide (a.1 ≤ b.1) else decide (a.2.val < b.2.val))
  else decide (M.reward a.2 j > M.reward b.2 j)
noncomputable def key (M : Market m k) (j : Fin k) (a : ℕ × Fin m) : Lex (ℝ × Lex (ℕ × ℕ)) :=
  toLex (-M.reward a.2 j, toLex (a.2.val, a.1))
lemma cmp_iff (M : Market m k) (j : Fin k) (a b : ℕ × Fin m) :
    cmp M j a b = true ↔ key M j a ≤ key M j b := by
  unfold cmp key
  simp only [Prod.Lex.toLex_le_toLex, neg_lt_neg_iff, neg_inj]
  by_cases hr : M.reward a.2 j = M.reward b.2 j
  · simp only [hr, if_true, lt_irrefl, false_or, true_and]
    by_cases ht : a.2 = b.2
    · simp [ht]
    · have : a.2.val ≠ b.2.val := fun h => ht (Fin.ext h)
      simp only [ht, if_false, decide_eq_true_eq, this, false_and, or_false]
  · simp only [hr, if_false, gt_iff_lt, decide_eq_true_eq]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | h)
      · exact h
      · exact h.1.elim
lemma cmp_trans (M : Market m k) (j : Fin k) (a b c : ℕ × Fin m) :
    cmp M j a b = true → cmp M j b c = true → cmp M j a c = true := by
  simp only [cmp_iff]; exact le_trans
lemma cmp_total (M : Market m k) (j : Fin k) (a b : ℕ × Fin m) :
    (cmp M j a b || cmp M j b a) = true := by
  simp only [Bool.or_eq_true, cmp_iff]; exact le_total _ _
lemma proposalOrder_eq (M : Market m k) (j : Fin k) (L : List (ℕ × Fin m)) :
    M.proposalOrder j L = L.mergeSort (cmp M j) := rfl
noncomputable def sortedPos (M : Market m k) (j : Fin k) (L : List (ℕ × Fin m)) : List (Fin L.length) :=
  (List.finRange L.length).mergeSort (fun a b => cmp M j (L.get a) (L.get b))
lemma order_eq_map (M : Market m k) (j : Fin k) (L : List (ℕ × Fin m)) :
    M.proposalOrder j L = (sortedPos M j L).map L.get := by
  rw [sortedPos, List.map_mergeSort (s := cmp M j) (fun a _ b _ => rfl), List.map_get_finRange]
  rfl
noncomputable def before (M : Market m k) (j : Fin k) (L : List (ℕ × Fin m)) (b a : Fin L.length) : Prop :=
  cmp M j (L.get b) (L.get a) = true ∧ b ≠ a
noncomputable def rank (M : Market m k) (j : Fin k) (L : List (ℕ × Fin m)) (a : Fin L.length) : ℕ :=
  ((List.finRange L.length).filter (fun b => decide (before M j L b a))).length
lemma split_count {α : Type} (l1 l2 : List α) (a : α) (r : α → α → Prop)
    (h1 : ∀ x ∈ l1, r x a ∧ x ≠ a) (h2 : ∀ y ∈ l2, ¬ (r y a ∧ y ≠ a)) (_ha : ¬ (r a a ∧ a ≠ a)) :
    ((l1 ++ a :: l2).filter (fun b => decide (r b a ∧ b ≠ a))).length = l1.length := by
  rw [List.filter_append, List.length_append, List.filter_cons]
  rw [List.filter_eq_self.mpr (fun x hx => by simpa using h1 x hx)]
  rw [List.filter_eq_nil_iff.mpr (fun y hy => by simpa using h2 y hy)]
  simp
theorem sortedPos_rank (M : Market m k) (j : Fin k) (L : List (ℕ × Fin m))
    (hL : L.Pairwise (fun a b => a.1 < b.1)) (a : Fin L.length) :
    ∃ h : rank M j L a < (sortedPos M j L).length, (sortedPos M j L)[rank M j L a] = a := by
  set S := sortedPos M j L with hS
  have hperm : List.Perm S (List.finRange L.length) := List.mergeSort_perm _ _
  have hpw : S.Pairwise (fun x y => cmp M j (L.get x) (L.get y) = true) :=
    List.pairwise_mergeSort (le := fun x y => cmp M j (L.get x) (L.get y))
      (fun x y z => cmp_trans M j _ _ _) (fun x y => cmp_total M j _ _) _
  have hnd : S.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange _)
  have hid : ∀ x y : Fin L.length, x ≠ y → (L.get x).1 ≠ (L.get y).1 := by
    intro x y hxy
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h | h
    · exact (List.pairwise_iff_get.mp hL x y h).ne
    · exact (List.pairwise_iff_get.mp hL y x h).ne'
  have antisym : ∀ x y : Fin L.length, cmp M j (L.get x) (L.get y) = true →
      cmp M j (L.get y) (L.get x) = true → x = y := by
    intro x y h1 h2
    by_contra hxy
    rw [cmp_iff] at h1 h2
    have := le_antisymm h1 h2
    simp only [key, toLex_inj, Prod.mk.injEq] at this
    exact hid x y hxy this.2.2
  have ha : a ∈ S := hperm.mem_iff.mpr (List.mem_finRange a)
  obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem ha
  have hpw' := hsplit ▸ hpw
  have hnd' := hsplit ▸ hnd
  rw [List.pairwise_append] at hpw'
  rw [List.nodup_append] at hnd'
  have h1 : ∀ x ∈ l1, cmp M j (L.get x) (L.get a) = true ∧ x ≠ a := by
    intro x hx
    refine ⟨hpw'.2.2 x hx a (by simp), ?_⟩
    rintro rfl
    exact (hnd'.2.2 x hx x (by simp)) rfl
  have h2 : ∀ y ∈ l2, ¬ (cmp M j (L.get y) (L.get a) = true ∧ y ≠ a) := by
    intro y hy ⟨hc, hne⟩
    have hc' : cmp M j (L.get a) (L.get y) = true := (List.pairwise_cons.mp hpw'.2.1).1 y hy
    exact hne (antisym y a hc hc')
  have hrank : rank M j L a = l1.length := by
    unfold rank before
    rw [← (hperm.filter _).length_eq, hsplit]
    convert split_count l1 l2 a (fun b a => cmp M j (L.get b) (L.get a) = true) h1 h2 (by simp) using 3
    funext b; congr 1
  refine ⟨by rw [hrank, hsplit]; simp, ?_⟩
  simp only [hrank, hsplit, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
def PSValid (n : ℕ) (s : PSState) : Prop :=
  (∀ c ∈ s.chosen, c < n) ∧ (∀ i a, s.pivot = some (i, a) → i < n)
lemma PSValid.mono {n n' : ℕ} {s : PSState} (h : PSValid n s) (hn : n ≤ n') : PSValid n' s :=
  ⟨fun c hc => lt_of_lt_of_le (h.1 c hc) hn, fun i a hp => lt_of_lt_of_le (h.2 i a hp) hn⟩
lemma psSettle_PSValid {n : ℕ} {C : Finset ℕ} {i : ℕ} {a : ℝ} (hi : i < n) (hC : ∀ c ∈ C, c < n) :
    PSValid n (psSettle C i a) := by
  unfold psSettle PSValid
  split_ifs
  · refine ⟨?_, by simp⟩
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact hi
    · exact hC c hc
  · exact ⟨hC, by simp⟩
  · refine ⟨hC, ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq]
    rintro _ _ ⟨rfl, rfl⟩; exact hi
lemma psStep_PSValid {n : ℕ} {s : PSState} (hs : PSValid n s) (v u : ℝ) :
    PSValid (n+1) (psStep s n v u) := by
  have hs' := hs.mono (Nat.le_succ n)
  unfold psStep
  rcases hp : s.pivot with _ | ⟨i, a⟩
  · simp only
    exact psSettle_PSValid (by omega) hs'.1
  · simp only
    have hi : i < n + 1 := hs'.2 i a hp
    have hins : ∀ x, x < n + 1 → ∀ c ∈ insert x s.chosen, c < n + 1 := by
      intro x hx c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact hx
      · exact hs'.1 c hc
    split_ifs
    · exact psSettle_PSValid hi hs'.1
    · exact psSettle_PSValid (by omega) hs'.1
    · exact psSettle_PSValid (by omega) (hins i hi)
    · exact psSettle_PSValid hi (hins n (by omega))
theorem pivotalSample_lt (p : List ℝ) (u : ℕ → ℝ) : ∀ c ∈ pivotalSample p u, c < p.length := by
  have key : ∀ n ≤ p.length, PSValid n ((p.zipIdx.take n).foldl
      (fun s vi => psStep s vi.2 vi.1 (u vi.2)) (⟨none, ∅⟩ : PSState)) := by
    intro n
    induction n with
    | zero => intro _; simp [PSValid]
    | succ n ih =>
      intro hn
      have hlt : n < p.zipIdx.length := by simp; omega
      rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hlt]
      simp only [Option.toList_some, List.foldl_cons, List.foldl_nil]
      have hsnd : (p.zipIdx[n]'hlt).2 = n := by simp [List.getElem_zipIdx]
      rw [hsnd]
      exact psStep_PSValid (ih (by omega)) _ _
  have hfull := key p.length le_rfl
  rw [List.take_of_length_le (by simp)] at hfull
  intro c hc
  unfold pivotalSample at hc
  simp only at hc
  split at hc
  · exact hfull.1 c hc
  · rename_i i a hp
    split_ifs at hc
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · exact hfull.2 c a hp
      · exact hfull.1 c hc
    · exact hfull.1 c hc
end SBMRam
namespace SBMRam
open StationaryBipMatching
lemma flatMap_getElem? {α β : Type} (k : ℕ) (f : α → List β) (hf : ∀ a, (f a).length = k) :
    ∀ (L : List α) (i j : ℕ), j < k → (L.flatMap f)[i*k+j]? = (L[i]?).bind (fun a => (f a)[j]?)
  | [], i, j, _ => by simp
  | a :: L, 0, j, hj => by
    simp [List.flatMap_cons, List.getElem?_append_left (show j < (f a).length by rw [hf]; exact hj)]
  | a :: L, i+1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith), hf]
    have : (i+1)*k + j - k = i*k+j := by rw [Nat.add_mul]; omega
    rw [this, flatMap_getElem? k f hf L i j hj]; simp
variable {m k : ℕ}
lemma marketReals_length (M : Market m k) : (marketReals M).length = 2*m + k + m*k := by
  simp [marketReals, List.length_flatMap]; ring
lemma mr_off (M : Market m k) (i : Fin m) : (marketReals M)[i.val]? = some (M.offRate i) := by
  unfold marketReals
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by simp)]; simp
lemma mr_pat (M : Market m k) (i : Fin m) : (marketReals M)[m + i.val]? = some (M.patience i) := by
  unfold marketReals
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp)]
  simp only [List.length_map, List.length_finRange, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simp)]; simp
lemma mr_on (M : Market m k) (j : Fin k) : (marketReals M)[2*m + j.val]? = some (M.onRate j) := by
  unfold marketReals
  rw [List.append_assoc, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_append, List.length_map, List.length_finRange]
  rw [show 2*m + j.val - (m+m) = j.val by omega, List.getElem?_append_left (by simp)]; simp
lemma mr_rew (M : Market m k) (i : Fin m) (j : Fin k) :
    (marketReals M)[2*m + k + (i.val*k + j.val)]? = some (M.reward i j) := by
  unfold marketReals
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_append, List.length_map, List.length_finRange]
  rw [show 2*m + k + (i.val*k + j.val) - (m+m+k) = i.val*k+j.val by omega]
  rw [flatMap_getElem? k _ (fun a => by simp) _ _ _ j.isLt]
  simp
def forC (c b : ℕ) (body : Cmd) : Cmd :=
  .seq (.atom (.natConst c 0)) (.loop c b (.seq body (.atom (.natAdd c c 1))))
lemma Ev.forC {c b : ℕ} {body : Cmd} {N K : ℕ} (P : ℕ → Mem → Prop) (s : Mem)
    (hcb : c ≠ b) (hc1 : c ≠ 1) (hN : s.nat b = N) (h1 : s.nat 1 = 1) (h0 : P 0 (s.N c 0))
    (hb : ∀ n < N, ∀ s, P n s → s.nat c = n → s.nat b = N → s.nat 1 = 1 →
      ∃ t, Ev body s t K ∧ t.nat c = n ∧ t.nat b = N ∧ t.nat 1 = 1 ∧ P (n+1) (t.N c (n+1))) :
    ∃ t, Ev (forC c b body) s t (N*(K+3)+2) ∧ P N t ∧ t.nat c = N ∧ t.nat b = N ∧ t.nat 1 = 1 := by
  have key := Ev.forLoop (c := c) (j := b) (body := .seq body (.atom (.natAdd c c 1))) (N := N)
    (K := K+1) (fun n s => P n s ∧ s.nat 1 = 1 ∧ s.nat c = n ∧ s.nat b = N) (by
      intro n hn s ⟨hP, h1, _, _⟩ hc hbN
      obtain ⟨t, et, htc, htb, ht1, hP'⟩ := hb n hn s hP hc hbN h1
      have e2 := Ev.seq et (Ev.atom (ins := .natAdd c c 1) (s := t) trivial)
      have hx : exec (.natAdd c c 1) t = t.N c (n+1) := by simp [exec, htc, ht1]
      rw [hx] at e2
      refine ⟨t.N c (n+1), e2, ⟨hP', ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
        simp [Function.update_apply, hc1.symm, hcb.symm, htb, ht1, hcb])
    0 (Nat.zero_le _) (s.N c 0)
    ⟨h0, by simp [Function.update_apply, hc1.symm, h1], by simp, by simp [Function.update_apply, hcb.symm, hN]⟩
    (by simp) (by simp [Function.update_apply, hcb.symm, hN])
  obtain ⟨t, et, hP, h1', hc', hb'⟩ := key
  refine ⟨t, ?_, hP, hc', hb', h1'⟩
  have := Ev.seq (Ev.atom (ins := .natConst c 0) (s := s) trivial) et
  exact Ev.mono this (by simp; ring_nf; omega)
def zeroN : Cmd := forC 47 7 (block [.natConst 45 64, .natAdd 48 45 47, .realStore 48 30])
def rej1 : Cmd := .seq (.atom (.natConst 40 1)) (.seq zeroN (block [.realStore 44 43, .realCopy 63 30]))
def check1 : Cmd := forC 43 7 (.condN 40 2
  (.seq (block [.natConst 45 64, .natAdd 44 45 43, .realLoad 32 44]) (.condR 30 32 .skip rej1)) .skip)
def setEq (c : ℕ) : Cmd := .seq (block [.natConst 45 64, .natAdd 44 45 8, .natAdd 44 44 41, .realStore 44 c])
  (forC 42 4 (block [.natMul 44 41 4, .natAdd 44 44 42, .natAdd 44 44 45, .realStore 44 c]))
def rejHi : Cmd := .seq (.atom (.natConst 40 1)) (.seq zeroN (.seq (setEq 31) (.atom (.realCopy 63 34))))
def rejLo : Cmd := .seq (.atom (.natConst 40 1)) (.seq zeroN (.seq (setEq 43) (.atom (.realSub 63 30 34))))
def body2 : Cmd := .seq (block [.natConst 45 64, .natAdd 44 45 8, .natAdd 44 44 41, .realLoad 33 44])
  (.seq (forC 42 4 (block [.natMul 44 41 4, .natAdd 44 44 42, .natAdd 44 44 45, .realLoad 32 44,
      .realAdd 33 33 32]))
  (.seq (block [.natAdd 44 9 41, .realLoad 34 44]) (.condR 33 34 (.condR 34 33 .skip rejLo) rejHi)))
def check2 : Cmd := forC 41 3 (.condN 40 2 body2 .skip)
def ratioL (ir dst : ℕ) : List Instr := [.natMul 44 ir 4, .natAdd 44 44 42, .natConst 45 64, .natAdd 44 44 45,
  .realLoad 32 44, .realDiv 41 32 36, .natAdd 44 9 ir, .realLoad 34 44, .natAdd 44 44 3, .realLoad 35 44,
  .realDiv 42 34 35, .realDiv dst 41 42]
def ratio (ir dst : ℕ) : Cmd := block (ratioL ir dst)
def rej3 : Cmd := .seq (.atom (.natConst 40 1)) (.seq zeroN (.seq
  (forC 41 3 (.seq (block [.natAdd 48 10 41, .natLoad 45 48]) (.condN 1 45
    (block [.natMul 44 41 4, .natAdd 44 44 42, .natConst 45 64, .natAdd 44 44 45, .realStore 44 31]) .skip)))
  (.atom (.realCopy 63 41))))
def body3 : Cmd := .seq (ratio 46 37) (.seq (block [.realCopy 39 30, .realCopy 40 30])
  (.seq (forC 41 3 (.seq (ratio 41 38) (.seq (.atom (.natAdd 48 10 41))
      (.condR 37 38 (block [.natStore 48 1, .realAdd 39 39 32, .realAdd 40 40 42]) (.atom (.natStore 48 2))))))
  (.seq (block [.realSub 41 30 40, .realExp 41 41, .realSub 41 31 41, .realMul 41 36 41])
    (.condR 39 41 .skip rej3))))
def check3 : Cmd := forC 42 4 (.seq (block [.natAdd 44 9 3, .natAdd 44 44 3, .natAdd 44 44 42, .realLoad 36 44])
  (forC 46 3 (.condN 40 2 body3 .skip)))
def rej4L : List Instr := [.natConst 45 64, .realDiv 41 31 36, .natMul 44 41 4,
  .natAdd 44 44 42, .natAdd 44 44 45, .realStore 44 41, .realDiv 42 43 35, .natAdd 44 45 8, .natAdd 44 44 41,
  .realStore 44 42, .realCopy 63 30]
def rej4 : Cmd := .seq (.atom (.natConst 40 1)) (.seq zeroN (block rej4L))
def body4L : List Instr := [.natMul 44 41 4, .natAdd 44 44 42, .natConst 45 64, .natAdd 44 44 45,
  .realLoad 32 44, .natAdd 44 9 3, .natAdd 44 44 3, .natAdd 44 44 42, .realLoad 36 44, .realDiv 41 32 36,
  .natAdd 44 45 8, .natAdd 44 44 41, .realLoad 33 44, .natAdd 44 9 3, .natAdd 44 44 41, .realLoad 35 44,
  .realDiv 42 33 35]
def body4 : Cmd := .seq (block body4L) (.condR 41 42 .skip rej4)
def check4 : Cmd := forC 41 3 (forC 42 4 (.condN 40 2 body4 .skip))
def sepInit : Cmd := block [.natConst 1 1, .natConst 2 0, .natConst 40 0, .realConst 30 0, .realConst 31 1,
  .realConst 43 (-1)]
def sepCmd (on : Bool) : Cmd := .seq sepInit (.seq check1 (.seq check2 (.seq check3
  (.seq (if on then check4 else .skip) (.atom (.natSub 0 1 40))))))
lemma plain_block_of (l : List Instr) (h : l.all (fun i => match i with
    | .branchNatLE .. | .branchRealLE .. | .jump _ | .halt | .convexOpt .. => false | _ => true) = true) :
    ∀ ins ∈ l, Plain ins := by
  intro ins hi
  have := List.all_eq_true.mp h ins hi
  cases ins <;> simp_all [Plain]
lemma Ev.blk {l : List Instr} (h : l.all (fun i => match i with
    | .branchNatLE .. | .branchRealLE .. | .jump _ | .halt | .convexOpt .. => false | _ => true) = true)
    (s : Mem) : Ev (SBMRam.block l) s (execList l s) l.length := SBMRam.Ev.block (plain_block_of l h) s
lemma zeroN_spec (s : Mem) (D : ℕ) (h1 : s.nat 1 = 1) (h7 : s.nat 7 = D) (h30 : s.real 30 = 0) :
    ∃ t, Ev zeroN s t (D*6+2) ∧ (∀ r, r ≠ 45 → r ≠ 47 → r ≠ 48 → t.nat r = s.nat r) ∧
      t.real = fun r => if 64 ≤ r ∧ r < 64 + D then 0 else s.real r := by
  obtain ⟨t, et, ⟨hn, hr⟩, -, -, -⟩ := Ev.forC (c := 47) (b := 7) (N := D) (K := 3)
    (body := block [.natConst 45 64, .natAdd 48 45 47, .realStore 48 30])
    (fun n s' => (∀ r, r ≠ 45 → r ≠ 47 → r ≠ 48 → s'.nat r = s.nat r) ∧
      s'.real = fun r => if 64 ≤ r ∧ r < 64 + n then 0 else s.real r) s (by decide) (by decide) h7 h1
    ⟨fun r h1 h2 h3 => by simp [Function.update_apply, h2], by funext r; simp⟩
    (by
      intro n hn s' ⟨hf, hr⟩ hc hb h1'
      refine ⟨_, Ev.blk (by decide) s', ?_, ?_, ?_, ?_, ?_⟩
      · simp [execList, exec, hc]
      · simp [execList, exec, hb]
      · simp [execList, exec, h1']
      · intro r ha hb' hc'
        simp [execList, exec, Function.update_apply, ha, hb', hc', hf r ha hb' hc']
      · funext r
        simp only [execList, exec, Mem.N_nat, Mem.N_real, Mem.R_real, Function.update_apply, hr]
        simp only [if_true, show (48:ℕ) ≠ 45 by decide, if_false, show (47:ℕ) ≠ 45 by decide,
          hc, show (30:ℕ) < 64 by decide]
        have h30' : (if 64 ≤ 30 ∧ 30 < 64 + n then (0:ℝ) else s.real 30) = 0 := by simp [h30]
        split_ifs <;> first | rfl | (exfalso; omega) | simp_all)
  exact ⟨t, Ev.mono et (by ring_nf; omega), hn, hr⟩
variable {m k : ℕ}
lemma ik_lt (i : Fin m) (j : Fin k) : i.val * k + j.val < m * k := by
  have hi := i.isLt; have hj := j.isLt
  calc i.val * k + j.val < i.val * k + k := by omega
    _ = (i.val + 1) * k := by ring
    _ ≤ m * k := Nat.mul_le_mul_right _ hi
def decV (m k : ℕ) {D : ℕ} (y : Fin D → ℝ) : LPSol m k where
  edge i j := if h : i.val * k + j.val < D then y ⟨_, h⟩ else 0
  abandon i := if h : m * k + i.val < D then y ⟨_, h⟩ else 0
lemma decV_edge (y : Fin (m*k+m) → ℝ) (i : Fin m) (j : Fin k) :
    (decV m k y).edge i j = y ⟨i.val*k+j.val, by have := ik_lt i j; omega⟩ := by
  simp [decV, show i.val*k+j.val < m*k+m by have := ik_lt i j; omega]
lemma decV_ab (y : Fin (m*k+m) → ℝ) (i : Fin m) :
    (decV m k y).abandon i = y ⟨m*k+i.val, by omega⟩ := by
  simp [decV]
lemma sum_split (f : ℕ → ℝ) (y : Fin (m*k+m) → ℝ) :
    ∑ l : Fin (m*k+m), f l * y l =
      ∑ i : Fin m, ∑ j : Fin k, f (i.val*k+j.val) * (decV m k y).edge i j +
      ∑ i : Fin m, f (m*k+i.val) * (decV m k y).abandon i := by
  set g : ℕ → ℝ := fun l => f l * (if h : l < m*k+m then y ⟨l, h⟩ else 0) with hg
  have h0 : ∑ l : Fin (m*k+m), f l * y l = ∑ l ∈ Finset.range (m*k+m), g l := by
    rw [Finset.sum_range (fun l => g l)]; simp [hg]
  have h1 : ∀ i : Fin m, ∑ j : Fin k, f (i.val*k+j.val) * (decV m k y).edge i j =
      ∑ j ∈ Finset.range k, g (i.val*k+j) := by
    intro i
    rw [Finset.sum_range (fun j => g (i.val*k+j))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [hg, decV, show i.val*k+j.val < m*k+m by have := ik_lt i j; omega]
  have h2 : ∀ i : Fin m, f (m*k+i.val) * (decV m k y).abandon i = g (m*k+i.val) := by
    intro i; simp [hg, decV]
  have hrow : ∀ n ≤ m, ∑ l ∈ Finset.range (n*k), g l =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range k, g (i*k+j) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih (by omega), show (n+1)*k = n*k + k by ring, Finset.sum_range_add]
  rw [h0, Finset.sum_range_add, hrow m le_rfl]
  congr 1
  · rw [Finset.sum_range (fun i => ∑ j ∈ Finset.range k, g (i*k+j))]
    exact Finset.sum_congr rfl (fun i _ => (h1 i).symm)
  · rw [Finset.sum_range (fun i => g (m*k+i))]
    exact Finset.sum_congr rfl (fun i _ => (h2 i).symm)
def Feas (on : Bool) (M : Market m k) (x : LPSol m k) : Prop :=
  if on then M.onFeasible x else M.offFeasible x
lemma Feas.off {on : Bool} {M : Market m k} {x : LPSol m k} (h : Feas on M x) : M.offFeasible x := by
  cases on
  · exact h
  · exact h.1
lemma feas_nonneg {on : Bool} {M : Market m k} {y : Fin (m*k+m) → ℝ} (h : Feas on M (decV m k y))
    (l : Fin (m*k+m)) : 0 ≤ y l := by
  have hf := h.off
  by_cases hl : l.val < m*k
  · have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at hl
      · exact h0
    have hi : l.val / k < m := by rw [Nat.div_lt_iff_lt_mul hk]; exact hl
    have := hf.2.2.1 ⟨l.val / k, hi⟩ ⟨l.val % k, Nat.mod_lt _ hk⟩
    rw [decV_edge] at this
    convert this using 2
    ext; simp [Nat.div_add_mod']
  · have := hf.2.2.2 ⟨l.val - m*k, by omega⟩
    rw [decV_ab] at this
    convert this using 2
    ext; simp; omega
structure Base (M : Market m k) (HR FB : ℕ) (s : Mem) : Prop where
  n1 : s.nat 1 = 1
  n2 : s.nat 2 = 0
  n3 : s.nat 3 = m
  n4 : s.nat 4 = k
  n7 : s.nat 7 = m*k+m
  n8 : s.nat 8 = m*k
  n9 : s.nat 9 = HR
  n10 : s.nat 10 = FB
  r30 : s.real 30 = 0
  r31 : s.real 31 = 1
  r43 : s.real 43 = -1
  mkt : ∀ r, r < 2*m+k+m*k → s.real (HR + r) = (marketReals M)[r]?.getD 0
def Prot (D : ℕ) (s t : Mem) : Prop :=
  (∀ r, r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 → t.nat r = s.nat r) ∧
  (∀ r, r = 30 ∨ r = 31 ∨ r = 43 ∨ 64 + D ≤ r → t.real r = s.real r)
lemma Prot.refl (D : ℕ) (s : Mem) : Prot D s s := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
lemma Prot.trans {D : ℕ} {s t u : Mem} (h : Prot D s t) (g : Prot D t u) : Prot D s u :=
  ⟨fun r hr => (g.1 r hr).trans (h.1 r hr), fun r hr => (g.2 r hr).trans (h.2 r hr)⟩
lemma Base.prot {M : Market m k} {HR FB : ℕ} {s t : Mem} (hb : Base M HR FB s) (hHR : 64 + (m*k+m) ≤ HR)
    (h : Prot (m*k+m) s t) : Base M HR FB t where
  n1 := by rw [h.1 1 (by simp)]; exact hb.n1
  n2 := by rw [h.1 2 (by simp)]; exact hb.n2
  n3 := by rw [h.1 3 (by simp)]; exact hb.n3
  n4 := by rw [h.1 4 (by simp)]; exact hb.n4
  n7 := by rw [h.1 7 (by simp)]; exact hb.n7
  n8 := by rw [h.1 8 (by simp)]; exact hb.n8
  n9 := by rw [h.1 9 (by simp)]; exact hb.n9
  n10 := by rw [h.1 10 (by simp)]; exact hb.n10
  r30 := by rw [h.2 30 (by simp)]; exact hb.r30
  r31 := by rw [h.2 31 (by simp)]; exact hb.r31
  r43 := by rw [h.2 43 (by simp)]; exact hb.r43
  mkt r hr := by rw [h.2 (HR + r) (by omega)]; exact hb.mkt r hr
lemma Base.lam {M : Market m k} {HR FB : ℕ} {s : Mem} (hb : Base M HR FB s) (i : Fin m) :
    s.real (HR + i.val) = M.offRate i := by
  rw [hb.mkt _ (by omega), mr_off]; rfl
lemma Base.mu {M : Market m k} {HR FB : ℕ} {s : Mem} (hb : Base M HR FB s) (i : Fin m) :
    s.real (HR + (m + i.val)) = M.patience i := by
  rw [hb.mkt _ (by omega), mr_pat]; rfl
lemma Base.gam {M : Market m k} {HR FB : ℕ} {s : Mem} (hb : Base M HR FB s) (j : Fin k) :
    s.real (HR + (2*m + j.val)) = M.onRate j := by
  rw [hb.mkt _ (by omega), mr_on]; rfl
def Pt (s : Mem) (y : Fin (m*k+m) → ℝ) : Prop := ∀ l (h : l < m*k+m), s.real (64 + l) = y ⟨l, h⟩
def ValidOut (on : Bool) (M : Market m k) (s : Mem) (y : Fin (m*k+m) → ℝ) : Prop :=
  s.real 63 < ∑ l : Fin (m*k+m), s.real (64 + l) * y l ∧
  ∀ z : Fin (m*k+m) → ℝ, Feas on M (decV m k z) → ∑ l : Fin (m*k+m), s.real (64 + l) * z l ≤ s.real 63
def St (on : Bool) (M : Market m k) (y : Fin (m*k+m) → ℝ) (P : Prop) (s : Mem) : Prop :=
  (s.nat 40 = 0 ∧ Pt s y ∧ P) ∨ (s.nat 40 = 1 ∧ ValidOut on M s y)
lemma Prot.N {D : ℕ} {s : Mem} (i v : ℕ) (hi : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10) :
    Prot D s (s.N i v) := by
  refine ⟨fun r hr => ?_, fun r _ => rfl⟩
  have : r ≠ i := by rintro rfl; omega
  simp [Function.update_apply, this]
lemma Prot.R {D : ℕ} {s : Mem} (i : ℕ) (v : ℝ) (hi : i ≠ 30 ∧ i ≠ 31 ∧ i ≠ 43 ∧ i < 64 + D) :
    Prot D s (s.R i v) := by
  refine ⟨fun r _ => rfl, fun r hr => ?_⟩
  have : r ≠ i := by rintro rfl; omega
  simp [Function.update_apply, this]
lemma Prot.exec {D : ℕ} {s : Mem} (ins : Instr) (h : Prot D s (exec ins s)) : Prot D s (exec ins s) := h
lemma zeroN_prot {D : ℕ} {s t : Mem} (hn : ∀ r, r ≠ 45 → r ≠ 47 → r ≠ 48 → t.nat r = s.nat r)
    (hr : t.real = fun r => if 64 ≤ r ∧ r < 64 + D then 0 else s.real r) : Prot D s t := by
  refine ⟨fun r h => hn r (by omega) (by omega) (by omega), fun r h => ?_⟩
  rw [hr]; simp only; rw [if_neg (by omega)]
lemma sum_single_neg (y : Fin (m*k+m) → ℝ) (n : ℕ) (hn : n < m*k+m) (f : ℕ → ℝ)
    (hf : ∀ l, l < m*k+m → f (64 + l) = if l = n then -1 else 0) :
    ∑ l : Fin (m*k+m), f (64 + l) * y l = - y ⟨n, hn⟩ := by
  rw [Finset.sum_eq_single ⟨n, hn⟩]
  · rw [hf n hn]; simp
  · intro b _ hb
    rw [hf b b.isLt, if_neg (fun h => hb (Fin.ext h))]; simp
  · simp
lemma check1_spec (on : Bool) (M : Market m k) (HR FB : ℕ) (y : Fin (m*k+m) → ℝ) (P : Prop) (s : Mem)
    (hb : Base M HR FB s) (hHR : 64 + (m*k+m) ≤ HR) (hs : St on M y P s) :
    ∃ t, Ev check1 s t ((m*k+m)*(6*(m*k+m)+14)+2) ∧ Prot (m*k+m) s t ∧
      St on M y (P ∧ ∀ l : Fin (m*k+m), 0 ≤ y l) t := by
  obtain ⟨t, et, ⟨hp, hst⟩, -⟩ := Ev.forC (c := 43) (b := 7) (N := (m*k+m)) (K := 6*(m*k+m)+11)
    (body := .condN 40 2 (.seq (block [.natConst 45 64, .natAdd 44 45 43, .realLoad 32 44])
      (.condR 30 32 .skip rej1)) .skip)
    (fun n s' => Prot (m*k+m) s s' ∧ St on M y (P ∧ ∀ l : Fin (m*k+m), l.val < n → 0 ≤ y l) s') s
    (by decide) (by decide) hb.n7 hb.n1
    ⟨Prot.N 43 0 (by decide), by
      rcases hs with ⟨h40, hpt, hP⟩ | ⟨h40, hv⟩
      · exact Or.inl ⟨by simpa using h40, hpt, hP, fun l hl => absurd hl (Nat.not_lt_zero _)⟩
      · exact Or.inr ⟨by simpa using h40, hv⟩⟩
    (by
      intro n hn s' ⟨hp', hst'⟩ hc h7 h1
      have hb' := hb.prot hHR hp'
      rcases hst' with ⟨h40, hpt, hP, hneg⟩ | ⟨h40, hv⟩
      · 
        set s1 := execList [.natConst 45 64, .natAdd 44 45 43, .realLoad 32 44] s' with hs1
        have e1 := Ev.blk (l := [.natConst 45 64, .natAdd 44 45 43, .realLoad 32 44]) (by decide) s'
        have h44 : s1.nat 44 = 64 + n := by simp [hs1, execList, exec, hc]
        have h32 : s1.real 32 = y ⟨n, hn⟩ := by
          simp [hs1, execList, exec, hc]; exact hpt n hn
        have hp1 : Prot (m*k+m) s' s1 := by
          refine ⟨fun r hr => ?_, fun r hr => ?_⟩
          · rcases hr with h | h | h | h | h | h | h | h <;> subst h <;>
              simp [hs1, execList, exec, Function.update_apply]
          · simp [hs1, execList, exec, Function.update_apply]
            intro h; omega
        have h30 : s1.real 30 = 0 := by rw [hp1.2 30 (by simp)]; exact hb'.r30
        by_cases hy : 0 ≤ y ⟨n, hn⟩
        · refine ⟨s1, Ev.mono (Ev.yesN (by rw [h40, hb'.n2]) (Ev.seq e1
            (Ev.yesR (by rw [h30, h32]; exact hy) Ev.skip))) (by simp), ?_, ?_, ?_, ?_⟩
          · simp [hs1, execList, exec, hc]
          · simp [hs1, execList, exec, h7]
          · simp [hs1, execList, exec, h1]
          · refine ⟨(hp'.trans hp1).trans (Prot.N 43 _ (by decide)), Or.inl ⟨?_, ?_, hP, ?_⟩⟩
            · simp [hs1, execList, exec, h40]
            · intro l hl; simp [hs1, execList, exec, Function.update_apply, show 64 + l ≠ 32 by omega]; exact hpt l hl
            · intro l hl
              rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h | h
              · exact hneg l h
              · have : l = ⟨n, hn⟩ := Fin.ext h
                rw [this]; exact hy
        · 
          set s2 := s1.N 40 1 with hs2
          obtain ⟨s3, e3, hn3, hr3⟩ := zeroN_spec s2 (m*k+m) (by simp [hs2, hs1, execList, exec, h1])
            (by simp [hs2, hs1, execList, exec, h7]) (by simp [hs2, h30])
          set t := execList [.realStore 44 43, .realCopy 63 30] s3 with ht
          have e4 := Ev.blk (l := [.realStore 44 43, .realCopy 63 30]) (by decide) s3
          have h44' : s3.nat 44 = 64 + n := by rw [hn3 44 (by decide) (by decide) (by decide)]; simpa [hs2] using h44
          have h43 : s3.real 43 = -1 := by
            rw [hr3]; simp only [show ¬ (64 ≤ 43 ∧ 43 < 64 + (m*k+m)) by omega, if_false, hs2, Mem.N_real]
            rw [hp1.2 43 (by simp)]; exact hb'.r43
          have h30' : s3.real 30 = 0 := by
            rw [hr3]; simp only [show ¬ (64 ≤ 30 ∧ 30 < 64 + (m*k+m)) by omega, if_false, hs2, Mem.N_real, h30]
          have htr : t.real = Function.update (Function.update s3.real (64 + n) (-1)) 63 0 := by
            simp [ht, execList, exec, h44', h43, h30', Function.update_apply, show (30:ℕ) ≠ 64 + n by omega]
          refine ⟨t, Ev.mono (Ev.yesN (by rw [h40, hb'.n2]) (Ev.seq e1 (Ev.noR (by rw [h30, h32]; exact hy)
            (Ev.seq (Ev.atom (ins := .natConst 40 1) trivial) (Ev.seq e3 e4))))) (by simp; omega),
            ?_, ?_, ?_, ?_⟩
          · simp [ht, execList, exec, hn3 43 (by decide) (by decide) (by decide), hs2, hs1, hc]
          · simp [ht, execList, exec, hn3 7 (by decide) (by decide) (by decide), hs2, hs1, h7]
          · simp [ht, execList, exec, hn3 1 (by decide) (by decide) (by decide), hs2, hs1, h1]
          · have hpt3 : Prot (m*k+m) s1 t := by
              refine ⟨fun r hr => ?_, fun r hr => ?_⟩
              · simp only [ht, execList, exec, Mem.R_nat]
                rw [hn3 r (by omega) (by omega) (by omega)]
                simp only [hs2, Mem.N_nat, Function.update_apply]
                rw [if_neg (by omega)]
              · rw [htr, Function.update_apply, if_neg (by omega), Function.update_apply, if_neg (by omega),
                  hr3]
                simp only [hs2, Mem.N_real]; rw [if_neg (by omega)]
            refine ⟨((hp'.trans hp1).trans hpt3).trans (Prot.N 43 _ (by decide)), Or.inr ⟨?_, ?_⟩⟩
            · simp [ht, execList, exec, hn3 40 (by decide) (by decide) (by decide), hs2]
            · have hnorm : ∀ l, l < (m*k+m) → (t.N 43 (n+1)).real (64 + l) = if l = n then -1 else 0 := by
                intro l hl
                simp only [Mem.N_real, htr, Function.update_apply]
                rw [if_neg (by omega)]
                by_cases hln : l = n
                · simp [hln]
                · rw [if_neg (by omega), if_neg hln, hr3]; simp only; rw [if_pos (by omega)]
              have h63 : (t.N 43 (n+1)).real 63 = 0 := by simp [htr]
              refine ⟨?_, fun z hz => ?_⟩
              · rw [sum_single_neg y n hn _ hnorm, h63]; linarith
              · rw [sum_single_neg z n hn _ hnorm, h63]
                have := feas_nonneg hz ⟨n, hn⟩; linarith
      · 
        refine ⟨s', Ev.mono (Ev.noN (by rw [h40, hb'.n2]; omega) Ev.skip) (by omega), hc, h7, h1, ?_⟩
        refine ⟨hp'.trans (Prot.N 43 _ (by decide)), Or.inr ⟨by simp [h40], ?_⟩⟩
        exact hv)
  refine ⟨t, Ev.mono et (by ring_nf; omega), hp, ?_⟩
  rcases hst with ⟨h40, hpt, hP, hneg⟩ | h
  · exact Or.inl ⟨h40, hpt, hP, fun l => hneg l l.isLt⟩
  · exact Or.inr h
lemma row_iff (i i' j' : ℕ) (hj : j' < k) : (i*k ≤ i'*k+j' ∧ i'*k+j' < i*k+k) ↔ i' = i := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy i' i with h | h | h
    · have : (i'+1)*k ≤ i*k := Nat.mul_le_mul_right _ h
      nlinarith
    · exact h
    · have : (i+1)*k ≤ i'*k := Nat.mul_le_mul_right _ h
      nlinarith
  · rintro rfl; omega
lemma sum2_spec (y : Fin (m*k+m) → ℝ) (s : Mem) (i : Fin m) (h41 : s.nat 41 = i.val) (h45 : s.nat 45 = 64)
    (h4 : s.nat 4 = k) (h1 : s.nat 1 = 1) (hpt : Pt s y) :
    ∃ t, Ev (forC 42 4 (block [.natMul 44 41 4, .natAdd 44 44 42, .natAdd 44 44 45, .realLoad 32 44,
      .realAdd 33 33 32])) s t (k*8+2) ∧
      t.real 33 = s.real 33 + ∑ j : Fin k, (decV m k y).edge i j ∧
      (∀ r, r ≠ 42 → r ≠ 44 → t.nat r = s.nat r) ∧ (∀ r, r ≠ 32 → r ≠ 33 → t.real r = s.real r) := by
  obtain ⟨t, et, ⟨hn, hr, h33⟩, -, -, -⟩ := Ev.forC (c := 42) (b := 4) (N := k) (K := 5)
    (body := block [.natMul 44 41 4, .natAdd 44 44 42, .natAdd 44 44 45, .realLoad 32 44, .realAdd 33 33 32])
    (fun n s' => (∀ r, r ≠ 42 → r ≠ 44 → s'.nat r = s.nat r) ∧ (∀ r, r ≠ 32 → r ≠ 33 → s'.real r = s.real r) ∧
      s'.real 33 = s.real 33 + ∑ j ∈ Finset.range n, s.real (64 + (i.val*k+j))) s
    (by decide) (by decide) h4 h1
    ⟨fun r h h' => by simp [Function.update_apply, h], fun r _ _ => rfl, by simp⟩
    (by
      intro n hn s' ⟨hfn, hfr, h33⟩ hc hb h1'
      refine ⟨_, Ev.blk (by decide) s', ?_, ?_, ?_, ?_⟩
      · simp [execList, exec, hc]
      · simp [execList, exec, hb]
      · simp [execList, exec, h1']
      · have h41' : s'.nat 41 = i.val := by rw [hfn 41 (by decide) (by decide)]; exact h41
        have h45' : s'.nat 45 = 64 := by rw [hfn 45 (by decide) (by decide)]; exact h45
        have hrd : s'.real (64 + (i.val*k+n)) = s.real (64 + (i.val*k+n)) := hfr _ (by omega) (by omega)
        refine ⟨fun r h h' => ?_, fun r h h' => ?_, ?_⟩
        · simp [execList, exec, Function.update_apply, h, h']; exact hfn r h h'
        · simp [execList, exec, Function.update_apply, h, h']; exact hfr r h h'
        · simp [execList, exec, Function.update_apply, hc, h41', h45', hb, h33, Finset.sum_range_succ]
          rw [show i.val * k + n + 64 = 64 + (i.val*k+n) by ring, hrd]; ring)
  refine ⟨t, Ev.mono et (by ring_nf; omega), ?_, hn, hr⟩
  rw [h33, Finset.sum_range (fun j => s.real (64 + (i.val*k+j)))]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [decV_edge]; exact hpt _ _
lemma setEq_spec (s : Mem) (c : ℕ) (hc : c < 64) (i : Fin m) (h41 : s.nat 41 = i.val)
    (h4 : s.nat 4 = k) (h8 : s.nat 8 = m*k) (h1 : s.nat 1 = 1) :
    ∃ t, Ev (setEq c) s t (k*7+6) ∧
      t.real = (fun r => if r = 64 + (m*k+i.val) ∨ (64 + i.val*k ≤ r ∧ r < 64 + i.val*k + k) then s.real c
        else s.real r) ∧
      (∀ r, r ≠ 42 → r ≠ 44 → r ≠ 45 → t.nat r = s.nat r) := by
  set s1 := execList [.natConst 45 64, .natAdd 44 45 8, .natAdd 44 44 41, .realStore 44 c] s with hs1
  have e1 := Ev.blk (l := [.natConst 45 64, .natAdd 44 45 8, .natAdd 44 44 41, .realStore 44 c]) (by rfl) s
  have hk : m*k + i.val < m*k+m := by omega
  obtain ⟨t, et, ⟨hn, hr⟩, -, -, -⟩ := Ev.forC (c := 42) (b := 4) (N := k) (K := 4)
    (body := block [.natMul 44 41 4, .natAdd 44 44 42, .natAdd 44 44 45, .realStore 44 c])
    (fun n s' => (∀ r, r ≠ 42 → r ≠ 44 → r ≠ 45 → s'.nat r = s.nat r) ∧ s'.nat 45 = 64 ∧
      s'.real = (fun r => if r = 64 + (m*k+i.val) ∨ (64 + i.val*k ≤ r ∧ r < 64 + i.val*k + n) then s.real c
        else s.real r)) s1
    (by decide) (by decide) (by simp [hs1, execList, exec, h4]) (by simp [hs1, execList, exec, h1])
    ⟨fun r a b d => by simp [hs1, execList, exec, Function.update_apply, a, b, d],
     by simp [hs1, execList, exec, Function.update_apply], by
      funext r
      simp only [hs1, execList, exec, Mem.N_real, Mem.R_real, Mem.N_nat, Function.update_apply, Nat.reduceEqDiff, ite_true, ite_false, h8, h41]
      by_cases hr : r = 64 + (m*k+i.val)
      · simp [hr, show 64 + m*k + i.val = 64 + (m*k+i.val) by ring, show c ≠ 64 + (m*k+i.val) by omega]
      · rw [if_neg (by omega), if_neg (by omega)]⟩
    (by
      intro n hn s' ⟨hfn, h45, hfr⟩ hcn hb h1'
      refine ⟨_, Ev.blk (by rfl) s', ?_, ?_, ?_, ?_⟩
      · simp [execList, exec, hcn]
      · simp [execList, exec, hb]
      · simp [execList, exec, h1']
      · have h41' : s'.nat 41 = i.val := by rw [hfn 41 (by decide) (by decide) (by decide)]; exact h41
        refine ⟨fun r a b d => ?_, by simp [execList, exec, h45], ?_⟩
        · simp [execList, exec, Function.update_apply, a, b, d]; exact hfn r a b d
        · funext r
          have hcv : s'.real c = s.real c := by rw [hfr]; simp only; rw [if_neg (by omega)]
          simp only [execList, exec, Mem.N_real, Mem.R_real, Mem.N_nat, Function.update_apply, Nat.reduceEqDiff, ite_true, ite_false, hcn, h41', hb, h45, hcv]
          by_cases hr : r = i.val * k + n + 64
          · rw [if_pos hr, if_pos (Or.inr (by omega))]
          · rw [if_neg hr, hfr]
            simp only
            have hiff : (r = 64 + (m*k+i.val) ∨ (64 + i.val*k ≤ r ∧ r < 64 + i.val*k + n)) ↔
                (r = 64 + (m*k+i.val) ∨ (64 + i.val*k ≤ r ∧ r < 64 + i.val*k + (n+1))) := by omega
            simp only [hiff])
  obtain ⟨-, hr⟩ := hr
  refine ⟨t, Ev.mono (Ev.seq e1 et) (by simp; ring_nf; omega), hr, fun r a b d => ?_⟩
  rw [hn r a b d]
lemma sum_row (f : ℕ → ℝ) (z : Fin (m*k+m) → ℝ) (i : Fin m) (v : ℝ)
    (he : ∀ (i' : Fin m) (j : Fin k), f (i'.val*k+j.val) = if i' = i then v else 0)
    (ha : ∀ i' : Fin m, f (m*k+i'.val) = if i' = i then v else 0) :
    ∑ l : Fin (m*k+m), f l * z l = v * ((decV m k z).abandon i + ∑ j : Fin k, (decV m k z).edge i j) := by
  rw [sum_split]
  simp only [he, ha, ite_mul, zero_mul]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
  simp [Finset.sum_ite_eq']
  rw [← Finset.mul_sum]; ring
lemma rejEq_spec (s : Mem) (c : ℕ) (hc : c = 31 ∨ c = 43) (fin : Instr) (hfp : Plain fin) (off : ℝ)
    (hfin : ∀ u : Mem, u.real 34 = s.real 34 → u.real 30 = 0 → exec fin u = u.R 63 off)
    (i : Fin m) (h41 : s.nat 41 = i.val) (h4 : s.nat 4 = k) (h7 : s.nat 7 = m*k+m) (h8 : s.nat 8 = m*k)
    (h1 : s.nat 1 = 1) (h30 : s.real 30 = 0) :
    ∃ t, Ev (.seq (.atom (.natConst 40 1)) (.seq zeroN (.seq (setEq c) (.atom fin)))) s t
      (6*(m*k+m) + 7*k + 10) ∧
      t.nat 40 = 1 ∧ (∀ r, r ≠ 40 → r ≠ 42 → r ≠ 44 → r ≠ 45 → r ≠ 47 → r ≠ 48 → t.nat r = s.nat r) ∧
      t.real 63 = off ∧
      (∀ (i' : Fin m) (j : Fin k), t.real (64 + (i'.val*k+j.val)) = if i' = i then s.real c else 0) ∧
      (∀ i' : Fin m, t.real (64 + (m*k+i'.val)) = if i' = i then s.real c else 0) ∧
      Prot (m*k+m) s t := by
  set s4 := s.N 40 1 with hs4
  obtain ⟨s5, e5, hn5, hr5⟩ := zeroN_spec s4 (m*k+m) (by simp [hs4, h1]) (by simp [hs4, h7])
    (by simp [hs4, h30])
  have hc64 : c < 64 := by omega
  have hs4N : ∀ r, r ≠ 40 → s4.nat r = s.nat r := fun r hr => by simp [hs4, Function.update_apply, hr]
  obtain ⟨s6, e6, hr6, hn6⟩ := setEq_spec (m := m) (k := k) s5 c hc64 i
    (by rw [hn5 41 (by decide) (by decide) (by decide), hs4N 41 (by decide), h41])
    (by rw [hn5 4 (by decide) (by decide) (by decide), hs4N 4 (by decide), h4])
    (by rw [hn5 8 (by decide) (by decide) (by decide), hs4N 8 (by decide), h8])
    (by rw [hn5 1 (by decide) (by decide) (by decide), hs4N 1 (by decide), h1])
  have hr5c : s5.real c = s.real c := by rw [hr5]; simp only; rw [if_neg (by omega)]; rfl
  have h34 : s6.real 34 = s.real 34 := by
    rw [hr6]; simp only; rw [if_neg (by omega), hr5]; simp only; rw [if_neg (by omega)]; rfl
  have h30' : s6.real 30 = 0 := by
    rw [hr6]; simp only; rw [if_neg (by omega), hr5]; simp only; rw [if_neg (by omega)]; exact h30
  have ht := hfin s6 h34 h30'
  refine ⟨exec fin s6, Ev.mono (Ev.seq (Ev.atom (ins := .natConst 40 1) trivial) (Ev.seq e5 (Ev.seq e6
    (Ev.atom hfp)))) (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht]; simp only [Mem.R_nat]; rw [hn6 40 (by decide) (by decide) (by decide),
      hn5 40 (by decide) (by decide) (by decide)]; simp [hs4]
  · intro r a b d e f g
    rw [ht]; simp only [Mem.R_nat]; rw [hn6 r b d e, hn5 r e f g]; simp [hs4, a]
  · rw [ht]; simp
  · intro i' j
    have hl := ik_lt i' j
    rw [ht]; simp only [Mem.R_real]; rw [Function.update_apply, if_neg (by omega), hr6]
    simp only
    by_cases hii : i' = i
    · rw [if_pos (Or.inr (by subst hii; omega)), if_pos hii, hr5c]
    · rw [if_neg, if_neg hii, hr5]
      · simp only; rw [if_pos (by omega)]
      · rintro (h | h)
        · omega
        · exact hii (Fin.ext ((row_iff i.val i'.val j.val j.isLt).mp (by omega)))
  · intro i'
    rw [ht]; simp only [Mem.R_real]; rw [Function.update_apply, if_neg (by omega), hr6]
    simp only
    by_cases hii : i' = i
    · rw [if_pos (Or.inl (by rw [hii])), if_pos hii, hr5c]
    · rw [if_neg, if_neg hii, hr5]
      · simp only; rw [if_pos (by omega)]
      · rintro (h | h)
        · exact hii (Fin.ext (by omega))
        · have := ik_lt i (⟨0, by
            rcases Nat.eq_zero_or_pos k with hk | hk
            · subst hk; omega
            · exact hk⟩ : Fin k)
          have h2 : (i.val + 1) * k ≤ m * k := Nat.mul_le_mul_right _ i.isLt
          nlinarith
  · refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · rw [ht]; simp only [Mem.R_nat]; rw [hn6 r (by omega) (by omega) (by omega),
        hn5 r (by omega) (by omega) (by omega)]; exact hs4N r (by omega)
    · rw [ht]; simp only [Mem.R_real]; rw [Function.update_apply, if_neg (by omega), hr6]
      simp only
      have hl : i.val * k + k ≤ m*k := by
        have h2 : (i.val + 1) * k ≤ m * k := Nat.mul_le_mul_right _ i.isLt
        nlinarith
      rw [if_neg (by omega), hr5]; simp only; rw [if_neg (by omega)]; rfl
lemma Ev.seq3 {a b c d : Cmd} {s t u v w : Mem} {k l p q : ℕ} (e1 : Ev a s t k) (e2 : Ev b t u l)
    (e3 : Ev c u v p) (e4 : Ev d v w q) : Ev (.seq a (.seq b (.seq c d))) s w (k+(l+(p+q))) :=
  Ev.seq e1 (Ev.seq e2 (Ev.seq e3 e4))
lemma check2_spec (on : Bool) (M : Market m k) (HR FB : ℕ) (y : Fin (m*k+m) → ℝ) (P : Prop) (s : Mem)
    (hb : Base M HR FB s) (hHR : 64 + (m*k+m) ≤ HR) (hs : St on M y P s) :
    ∃ t, Ev check2 s t (m*(6*(m*k+m)+15*k+27)+2) ∧ Prot (m*k+m) s t ∧
      St on M y (P ∧ ∀ i : Fin m, (decV m k y).abandon i + ∑ j, (decV m k y).edge i j = M.offRate i) t := by
  obtain ⟨t, et, ⟨hp, hst⟩, -⟩ := Ev.forC (c := 41) (b := 3) (N := m) (K := 6*(m*k+m)+15*k+24)
    (body := .condN 40 2 body2 .skip)
    (fun n s' => Prot (m*k+m) s s' ∧ St on M y (P ∧ ∀ i : Fin m, i.val < n →
      (decV m k y).abandon i + ∑ j, (decV m k y).edge i j = M.offRate i) s') s
    (by decide) (by decide) hb.n3 hb.n1
    ⟨Prot.N 41 0 (by decide), by
      rcases hs with ⟨h40, hpt, hP⟩ | ⟨h40, hv⟩
      · exact Or.inl ⟨by simpa using h40, hpt, hP, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      · exact Or.inr ⟨by simpa using h40, hv⟩⟩
    (by
      intro n hn s' ⟨hp', hst'⟩ hc h3 h1
      have hb' := hb.prot hHR hp'
      rcases hst' with ⟨h40, hpt, hP, heq⟩ | ⟨h40, hv⟩
      · set i : Fin m := ⟨n, hn⟩ with hi
        set s1 := execList [.natConst 45 64, .natAdd 44 45 8, .natAdd 44 44 41, .realLoad 33 44] s' with hs1
        have e1 := Ev.blk (l := [.natConst 45 64, .natAdd 44 45 8, .natAdd 44 44 41, .realLoad 33 44])
          (by decide) s'
        have hab : s1.real 33 = (decV m k y).abandon i := by
          rw [decV_ab]; simp [hs1, execList, exec, hc, hb'.n8]
          rw [show 64 + m*k + n = 64 + (m*k+n) by ring]; exact hpt _ _
        have hn1 : ∀ r, r ≠ 44 → r ≠ 45 → s1.nat r = s'.nat r := fun r a b => by
          simp [hs1, execList, exec, Function.update_apply, a, b]
        have hr1 : ∀ r, r ≠ 33 → s1.real r = s'.real r := fun r a => by
          simp [hs1, execList, exec, Function.update_apply, a]
        obtain ⟨s2, e2, h33, hn2, hr2⟩ := sum2_spec (m := m) (k := k) y s1 i
          (by rw [hn1 41 (by decide) (by decide)]; exact hc) (by simp [hs1, execList, exec])
          (by rw [hn1 4 (by decide) (by decide)]; exact hb'.n4)
          (by rw [hn1 1 (by decide) (by decide)]; exact h1)
          (fun l hl => by rw [hr1 _ (by omega)]; exact hpt l hl)
        set s3 := execList [.natAdd 44 9 41, .realLoad 34 44] s2 with hs3
        have e3 := Ev.blk (l := [.natAdd 44 9 41, .realLoad 34 44]) (by decide) s2
        have hn3 : ∀ r, r ≠ 42 → r ≠ 44 → r ≠ 45 → s3.nat r = s'.nat r := fun r a b d => by
          simp only [hs3, execList, exec, Mem.N_nat, Mem.R_nat, Function.update_apply, if_neg b]
          rw [hn2 r a b, hn1 r b d]
        have hr3 : ∀ r, r ≠ 32 → r ≠ 33 → r ≠ 34 → s3.real r = s'.real r := fun r a b d => by
          simp only [hs3, execList, exec, Mem.N_real, Mem.R_real, Function.update_apply, if_neg d]
          rw [hr2 r a b, hr1 r b]
        have h33' : s3.real 33 = (decV m k y).abandon i + ∑ j, (decV m k y).edge i j := by
          simp only [hs3, execList, exec, Mem.N_real, Mem.R_real, Function.update_apply, Nat.reduceEqDiff,
            ite_false]
          rw [h33, hab]
        have h34 : s3.real 34 = M.offRate i := by
          simp only [hs3, execList, exec, Mem.N_real, Mem.R_real, Mem.N_nat, Function.update_apply,
            Nat.reduceEqDiff, ite_true]
          rw [hn2 9 (by decide) (by decide), hn1 9 (by decide) (by decide), hn2 41 (by decide) (by decide),
            hn1 41 (by decide) (by decide), hc, hb'.n9, hr2 _ (by omega) (by omega), hr1 _ (by omega)]
          exact hb'.lam i
        have hp3 : Prot (m*k+m) s' s3 := ⟨fun r hr => hn3 r (by omega) (by omega) (by omega),
          fun r hr => hr3 r (by omega) (by omega) (by omega)⟩
        have hpt3 : Pt s3 y := fun l hl => by rw [hr3 _ (by omega) (by omega) (by omega)]; exact hpt l hl
        have hb3 := hb'.prot hHR hp3
        have hcnt : ∀ u : Mem, (∀ r, r ≠ 40 → r ≠ 42 → r ≠ 44 → r ≠ 45 → r ≠ 47 → r ≠ 48 →
            u.nat r = s3.nat r) → u.nat 41 = n ∧ u.nat 3 = m ∧ u.nat 1 = 1 := fun u hu => by
          refine ⟨?_, ?_, ?_⟩
          · rw [hu 41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hn3 41 (by decide) (by decide) (by decide)]; exact hc
          · rw [hu 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hn3 3 (by decide) (by decide) (by decide)]; exact h3
          · rw [hu 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hn3 1 (by decide) (by decide) (by decide)]; exact h1
        by_cases hle : s3.real 33 ≤ s3.real 34
        · by_cases hge : s3.real 34 ≤ s3.real 33
          · 
            refine ⟨s3, Ev.mono (Ev.yesN (by rw [h40, hb'.n2]) (Ev.seq3 e1 e2 e3 (Ev.yesR hle (Ev.yesR hge Ev.skip))))
              (by simp; omega), (hcnt s3 (fun _ _ _ _ _ _ _ => rfl)).1, (hcnt s3 (fun _ _ _ _ _ _ _ => rfl)).2.1,
              (hcnt s3 (fun _ _ _ _ _ _ _ => rfl)).2.2, ?_⟩
            refine ⟨(hp'.trans hp3).trans (Prot.N 41 _ (by decide)), Or.inl ⟨?_, ?_, hP, ?_⟩⟩
            · simp [Function.update_apply]; rw [hn3 40 (by decide) (by decide) (by decide)]; exact h40
            · intro l hl; simp only [Mem.N_real]; exact hpt3 l hl
            · intro i' hi'
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
              · exact heq i' h
              · have : i' = i := Fin.ext h
                rw [this, ← h33', ← h34]; exact le_antisymm hle hge
          · 
            obtain ⟨t, et, ht40, htn, ht63, hte, hta, htp⟩ := rejEq_spec (m := m) (k := k) s3 43 (by simp)
              (.realSub 63 30 34) trivial (0 - M.offRate i)
              (fun u a b => by simp [exec, a, b, h34]) i (by rw [hn3 41 (by decide) (by decide) (by decide)]; exact hc)
              hb3.n4 hb3.n7 hb3.n8 hb3.n1 hb3.r30
            refine ⟨t, Ev.mono (Ev.yesN (by rw [h40, hb'.n2]) (Ev.seq3 e1 e2 e3 (Ev.yesR hle (Ev.noR hge et))))
              (by simp; omega), (hcnt t htn).1, (hcnt t htn).2.1, (hcnt t htn).2.2, ?_⟩
            refine ⟨((hp'.trans hp3).trans htp).trans (Prot.N 41 _ (by decide)), Or.inr ⟨?_, ?_, ?_⟩⟩
            · simp [Function.update_apply, ht40]
            · simp only [Mem.N_real]
              rw [sum_row (fun l => t.real (64 + l)) y i _ hte hta, ht63, hb3.r43]
              linarith
            · intro z hz
              simp only [Mem.N_real]
              rw [sum_row (fun l => t.real (64 + l)) z i _ hte hta, ht63, hb3.r43, hz.off.1 i]
              linarith
        · 
          obtain ⟨t, et, ht40, htn, ht63, hte, hta, htp⟩ := rejEq_spec (m := m) (k := k) s3 31 (by simp)
            (.realCopy 63 34) trivial (M.offRate i)
            (fun u a b => by simp [exec, a, h34]) i (by rw [hn3 41 (by decide) (by decide) (by decide)]; exact hc)
            hb3.n4 hb3.n7 hb3.n8 hb3.n1 hb3.r30
          refine ⟨t, Ev.mono (Ev.yesN (by rw [h40, hb'.n2]) (Ev.seq3 e1 e2 e3 (Ev.noR hle et)))
            (by simp; omega), (hcnt t htn).1, (hcnt t htn).2.1, (hcnt t htn).2.2, ?_⟩
          refine ⟨((hp'.trans hp3).trans htp).trans (Prot.N 41 _ (by decide)), Or.inr ⟨?_, ?_, ?_⟩⟩
          · simp [Function.update_apply, ht40]
          · simp only [Mem.N_real]
            rw [sum_row (fun l => t.real (64 + l)) y i _ hte hta, ht63, hb3.r31, ← h33', ← h34]
            linarith
          · intro z hz
            simp only [Mem.N_real]
            rw [sum_row (fun l => t.real (64 + l)) z i _ hte hta, ht63, hb3.r31, hz.off.1 i]
            linarith
      · refine ⟨s', Ev.mono (Ev.noN (by rw [h40, hb'.n2]; omega) Ev.skip) (by omega), hc, h3, h1, ?_⟩
        exact ⟨hp'.trans (Prot.N 41 _ (by decide)), Or.inr ⟨by simp [h40], hv⟩⟩)
  refine ⟨t, Ev.mono et (by ring_nf; omega), hp, ?_⟩
  rcases hst with ⟨h40, hpt, hP, heq⟩ | h
  · exact Or.inl ⟨h40, hpt, hP, fun i => heq i i.isLt⟩
  · exact Or.inr h
noncomputable def vv (M : Market m k) (x : LPSol m k) (j : Fin k) (i : Fin m) : ℝ := x.edge i j / M.onRate j
noncomputable def ww (M : Market m k) (i : Fin m) : ℝ := M.offRate i / M.patience i
noncomputable def Bset (M : Market m k) (x : LPSol m k) (j : Fin k) (i0 : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun i => vv M x j i0 / ww M i0 ≤ vv M x j i / ww M i)
def ThrOK (M : Market m k) (x : LPSol m k) (j : Fin k) (i0 : Fin m) : Prop :=
  ∑ i ∈ Bset M x j i0, x.edge i j ≤ M.onRate j * (1 - Real.exp (-(∑ i ∈ Bset M x j i0, ww M i)))
lemma ratio_spec (s : Mem) (ir dst : ℕ) (hir : ir ≠ 44 ∧ ir ≠ 45) (hdst : dst = 37 ∨ dst = 38)
    (h9 : 64 ≤ s.nat 9) :
    let t := execList (ratioL ir dst) s
    t.real dst = (s.real (64 + (s.nat ir * s.nat 4 + s.nat 42)) / s.real 36) /
        (s.real (s.nat 9 + s.nat ir) / s.real (s.nat 9 + (s.nat 3 + s.nat ir))) ∧
      t.real 32 = s.real (64 + (s.nat ir * s.nat 4 + s.nat 42)) ∧
      t.real 42 = s.real (s.nat 9 + s.nat ir) / s.real (s.nat 9 + (s.nat 3 + s.nat ir)) ∧
      (∀ r, r ≠ 44 → r ≠ 45 → t.nat r = s.nat r) ∧
      (∀ r, r ≠ 32 → r ≠ 34 → r ≠ 35 → r ≠ 41 → r ≠ 42 → r ≠ dst → t.real r = s.real r) := by
  intro t
  obtain ⟨h1, h2⟩ := hir
  have hd1 : dst ≠ 32 ∧ dst ≠ 34 ∧ dst ≠ 35 ∧ dst ≠ 41 ∧ dst ≠ 42 := by omega
  have hd2 : (32:ℕ) ≠ dst ∧ (34:ℕ) ≠ dst ∧ (35:ℕ) ≠ dst ∧ (41:ℕ) ≠ dst ∧ (42:ℕ) ≠ dst := by omega
  have ha : s.nat 9 + s.nat ir ≠ 41 ∧ s.nat 9 + s.nat ir ≠ 32 ∧ s.nat 9 + s.nat ir + s.nat 3 ≠ 34 ∧
    s.nat 9 + s.nat ir + s.nat 3 ≠ 41 ∧ s.nat 9 + s.nat ir + s.nat 3 ≠ 32 ∧
    s.nat 9 + (s.nat 3 + s.nat ir) ≠ 34 ∧ s.nat 9 + (s.nat 3 + s.nat ir) ≠ 41 ∧
    s.nat 9 + (s.nat 3 + s.nat ir) ≠ 32 := by omega
  have e1 : s.nat ir * s.nat 4 + s.nat 42 + 64 = 64 + (s.nat ir * s.nat 4 + s.nat 42) := by ring
  have e2 : s.nat 9 + s.nat ir + s.nat 3 = s.nat 9 + (s.nat 3 + s.nat ir) := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [t, ratioL, execList, exec, Function.update_apply, h1, h2, hd1, hd2, ha, e1, e2]
  · simp [t, ratioL, execList, exec, Function.update_apply, h1, h2, hd1, hd2, ha, e1, e2]
  · simp [t, ratioL, execList, exec, Function.update_apply, h1, h2, hd1, hd2, ha, e1, e2]
  · intro r a b; simp [t, ratioL, execList, exec, Function.update_apply, a, b]
  · intro r a b c d e f; simp [t, ratioL, execList, exec, Function.update_apply, a, b, c, d, e, f]
def accBody : Cmd := .seq (ratio 41 38) (.seq (.atom (.natAdd 48 10 41))
  (.condR 37 38 (block [.natStore 48 1, .realAdd 39 39 32, .realAdd 40 40 42]) (.atom (.natStore 48 2))))
lemma acc_spec (s : Mem) (HR FB j : ℕ) (h1 : s.nat 1 = 1) (h2 : s.nat 2 = 0) (h3 : s.nat 3 = m)
    (h4 : s.nat 4 = k) (h9 : s.nat 9 = HR) (h10 : s.nat 10 = FB) (h42 : s.nat 42 = j) (hHR : 64 ≤ HR)
    (hFB : 64 ≤ FB) (h39 : s.real 39 = 0) (h40 : s.real 40 = 0) :
    let E := fun i : ℕ => s.real (64 + (i * k + j))
    let W := fun i : ℕ => s.real (HR + i) / s.real (HR + (m + i))
    let Q := fun i : ℕ => (E i / s.real 36) / W i
    ∃ t, Ev (forC 41 3 accBody) s t (m*21+2) ∧
      (∀ r, r ≠ 41 → r ≠ 44 → r ≠ 45 → r ≠ 48 → r < FB → t.nat r = s.nat r) ∧
      (∀ i, i < m → t.nat (FB + i) = if s.real 37 ≤ Q i then 1 else 0) ∧
      (∀ r, r ≠ 32 → r ≠ 34 → r ≠ 35 → r ≠ 38 → r ≠ 39 → r ≠ 40 → r ≠ 41 → r ≠ 42 → t.real r = s.real r) ∧
      t.real 39 = ∑ i ∈ Finset.range m, (if s.real 37 ≤ Q i then E i else 0) ∧
      t.real 40 = ∑ i ∈ Finset.range m, (if s.real 37 ≤ Q i then W i else 0) := by
  intro E W Q
  obtain ⟨t, et, ⟨hA, hB, hC, hD, hE⟩, -, -, -⟩ := Ev.forC (c := 41) (b := 3) (N := m) (K := 18)
    (body := accBody)
    (fun n s' => (∀ r, r ≠ 41 → r ≠ 44 → r ≠ 45 → r ≠ 48 → r < FB → s'.nat r = s.nat r) ∧
      (∀ i, i < m → s'.nat (FB + i) = if i < n then (if s.real 37 ≤ Q i then 1 else 0) else s.nat (FB + i)) ∧
      (∀ r, r ≠ 32 → r ≠ 34 → r ≠ 35 → r ≠ 38 → r ≠ 39 → r ≠ 40 → r ≠ 41 → r ≠ 42 → s'.real r = s.real r) ∧
      s'.real 39 = ∑ i ∈ Finset.range n, (if s.real 37 ≤ Q i then E i else 0) ∧
      s'.real 40 = ∑ i ∈ Finset.range n, (if s.real 37 ≤ Q i then W i else 0)) s
    (by decide) (by decide) h3 h1
    ⟨fun r a _ _ _ _ => by simp [Function.update_apply, a],
     fun i hi => by simp [Function.update_apply]; omega,
     fun r _ _ _ _ _ _ _ _ => rfl, by simp [h39], by simp [h40]⟩
    (by
      intro n hn s' ⟨hA, hB, hC, hD, hE⟩ hc h3' h1'
      have n9 : s'.nat 9 = HR := by rw [hA 9 (by decide) (by decide) (by decide) (by decide) (by omega), h9]
      have hr := ratio_spec s' 41 38 (by decide) (by simp) (by rw [n9]; exact hHR)
      set s1 := execList (ratioL 41 38) s' with hs1
      obtain ⟨hq, hx, hw, hn1, hr1⟩ := hr
      have e1 : Ev (ratio 41 38) s' s1 12 := Ev.blk (l := ratioL 41 38) (by rfl) s'
      have hn' : ∀ r, r ≠ 41 → r ≠ 44 → r ≠ 45 → r ≠ 48 → r < FB → s'.nat r = s.nat r := hA
      have n4 : s'.nat 4 = k := by rw [hn' 4 (by decide) (by decide) (by decide) (by decide) (by omega), h4]
      have n3 : s'.nat 3 = m := h3'
      have n42 : s'.nat 42 = j := by
        rw [hn' 42 (by decide) (by decide) (by decide) (by decide) (by omega), h42]
      have n10 : s'.nat 10 = FB := by
        rw [hn' 10 (by decide) (by decide) (by decide) (by decide) (by omega), h10]
      have hE' : s'.real (64 + (n * k + j)) = E n := hC _ (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have hL : s'.real (HR + n) = s.real (HR + n) := hC _ (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have hM : s'.real (HR + (m + n)) = s.real (HR + (m + n)) := hC _ (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have h36 : s'.real 36 = s.real 36 := hC _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
      have h37 : s1.real 37 = s.real 37 := by
        rw [hr1 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hC _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [hc, n4, n42, n9, n3, hE', hL, hM, h36] at hq hx hw
      have hq' : s1.real 38 = Q n := hq
      set s2 := s1.N 48 (FB + n) with hs2
      have e2 : Ev (.atom (.natAdd 48 10 41)) s1 s2 1 := by
        have := Ev.atom (ins := .natAdd 48 10 41) (s := s1) trivial
        convert this using 2
        simp [hs2, exec, hn1 10 (by decide) (by decide), hn1 41 (by decide) (by decide), n10, hc]
      have hs2n : ∀ r, r ≠ 44 → r ≠ 45 → r ≠ 48 → s2.nat r = s'.nat r := fun r a b d => by
        simp [hs2, Function.update_apply, d]; exact hn1 r a b
      have h1s : s2.nat 1 = 1 := by rw [hs2n 1 (by decide) (by decide) (by decide)]; exact h1'
      have h2s : s2.nat 2 = 0 := by
        rw [hs2n 2 (by decide) (by decide) (by decide), hn' 2 (by decide) (by decide) (by decide)
          (by decide) (by omega)]; exact h2
      by_cases hle : s.real 37 ≤ Q n
      · set t := execList [.natStore 48 1, .realAdd 39 39 32, .realAdd 40 40 42] s2 with ht
        have e3 := Ev.blk (l := [.natStore 48 1, .realAdd 39 39 32, .realAdd 40 40 42]) (by decide) s2
        have htn : ∀ r, t.nat r = if r = FB + n then 1 else s2.nat r := fun r => by
          simp [ht, execList, exec, hs2, Function.update_apply]
          rw [hn1 1 (by decide) (by decide), h1']
        refine ⟨t, Ev.mono (Ev.seq e1 (Ev.seq e2 (Ev.yesR (by simp only [hs2, Mem.N_real]; rw [h37, hq']; exact hle) e3))) (by simp),
          ?_, ?_, ?_, ?_⟩
        · rw [htn, if_neg (by omega), hs2n 41 (by decide) (by decide) (by decide)]; exact hc
        · rw [htn, if_neg (by omega), hs2n 3 (by decide) (by decide) (by decide)]; exact h3'
        · rw [htn, if_neg (by omega)]; exact h1s
        · refine ⟨fun r a b d e f => ?_, fun i hi => ?_, fun r a b d e f g h l => ?_, ?_, ?_⟩
          · simp only [Mem.N_nat, Function.update_apply, if_neg a]
            rw [htn, if_neg (by omega), hs2n r b d e]; exact hA r a b d e f
          · simp only [Mem.N_nat, Function.update_apply, if_neg (show FB + i ≠ 41 by omega)]
            rw [htn]
            by_cases hin : i = n
            · subst hin; simp [hle]
            · rw [if_neg (by omega), hs2n _ (by omega) (by omega) (by omega), hB i hi]
              by_cases hi2 : i < n
              · simp [hi2, show i < n + 1 by omega]
              · simp [hi2, show ¬ i < n + 1 by omega]
          · simp [ht, execList, exec, Function.update_apply, f, g, hs2]
            rw [hr1 r a b d h l e]; exact hC r a b d e f g h l
          · simp [ht, execList, exec, Function.update_apply, hs2, Finset.sum_range_succ, hle]
            rw [hr1 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hD, hx]
          · simp [ht, execList, exec, Function.update_apply, hs2, Finset.sum_range_succ, hle]
            rw [hr1 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hE, hw]
      · set t := exec (.natStore 48 2) s2 with ht
        have htn : ∀ r, t.nat r = if r = FB + n then 0 else s2.nat r := fun r => by
          simp [ht, exec, hs2, Function.update_apply]
          rw [hs2n 2 (by decide) (by decide) (by decide), ← hn1 2 (by decide) (by decide)] at h2s
          rw [h2s]
        refine ⟨t, Ev.mono (Ev.seq e1 (Ev.seq e2 (Ev.noR (by simp only [hs2, Mem.N_real]; rw [h37, hq']; exact hle)
          (Ev.atom (ins := .natStore 48 2) trivial)))) (by simp), ?_, ?_, ?_, ?_⟩
        · rw [htn, if_neg (by omega), hs2n 41 (by decide) (by decide) (by decide)]; exact hc
        · rw [htn, if_neg (by omega), hs2n 3 (by decide) (by decide) (by decide)]; exact h3'
        · rw [htn, if_neg (by omega)]; exact h1s
        · refine ⟨fun r a b d e f => ?_, fun i hi => ?_, fun r a b d e f g h l => ?_, ?_, ?_⟩
          · simp only [Mem.N_nat, Function.update_apply, if_neg a]
            rw [htn, if_neg (by omega), hs2n r b d e]; exact hA r a b d e f
          · simp only [Mem.N_nat, Function.update_apply, if_neg (show FB + i ≠ 41 by omega)]
            rw [htn]
            by_cases hin : i = n
            · subst hin; simp [hle]
            · rw [if_neg (by omega), hs2n _ (by omega) (by omega) (by omega), hB i hi]
              by_cases hi2 : i < n
              · simp [hi2, show i < n + 1 by omega]
              · simp [hi2, show ¬ i < n + 1 by omega]
          · simp [ht, exec, hs2]
            rw [hr1 r a b d h l e]; exact hC r a b d e f g h l
          · simp [ht, exec, hs2, Finset.sum_range_succ, hle]
            rw [hr1 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hD]
          · simp [ht, exec, hs2, Finset.sum_range_succ, hle]
            rw [hr1 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hE])
  refine ⟨t, Ev.mono et (by ring_nf; omega), hA, fun i hi => by rw [hB i hi, if_pos hi], hC, hD, hE⟩
lemma ik_inj {i i' j j' : ℕ} (hj : j < k) (hj' : j' < k) (h : i*k+j = i'*k+j') : i = i' ∧ j = j' := by
  have hk : 0 < k := by omega
  have h1 : (i*k+j)/k = i := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hj]; simp
  have h2 : (i'*k+j')/k = i' := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hj']; simp
  have hi : i = i' := by rw [← h1, ← h2, h]
  subst hi; exact ⟨rfl, by omega⟩
def rej3Body : Cmd := .seq (block [.natAdd 48 10 41, .natLoad 45 48]) (.condN 1 45
    (block [.natMul 44 41 4, .natAdd 44 44 42, .natConst 45 64, .natAdd 44 44 45, .realStore 44 31]) .skip)
lemma rej3_spec (s : Mem) (FB : ℕ) (j : Fin k) (h1 : s.nat 1 = 1) (h3 : s.nat 3 = m) (h4 : s.nat 4 = k)
    (h7 : s.nat 7 = m*k+m) (h10 : s.nat 10 = FB) (hFB : 64 ≤ FB) (h42 : s.nat 42 = j.val)
    (h30 : s.real 30 = 0) (h31 : s.real 31 = 1) :
    ∃ t, Ev rej3 s t (6*(m*k+m) + m*12 + 7) ∧ t.nat 40 = 1 ∧
      (∀ r, r ≠ 40 → r ≠ 41 → r ≠ 44 → r ≠ 45 → r ≠ 47 → r ≠ 48 → t.nat r = s.nat r) ∧
      t.real 63 = s.real 41 ∧
      (∀ (i : Fin m) (j' : Fin k), t.real (64 + (i.val*k+j'.val)) =
        if j' = j ∧ 1 ≤ s.nat (FB + i.val) then 1 else 0) ∧
      (∀ i : Fin m, t.real (64 + (m*k+i.val)) = 0) ∧
      (∀ r, (r < 64 ∨ 64 + (m*k+m) ≤ r) → r ≠ 63 → t.real r = s.real r) := by
  set s4 := s.N 40 1 with hs4
  have hs4N : ∀ r, r ≠ 40 → s4.nat r = s.nat r := fun r hr => by simp [hs4, Function.update_apply, hr]
  obtain ⟨s5, e5, hn5, hr5⟩ := zeroN_spec s4 (m*k+m) (by rw [hs4N 1 (by decide)]; exact h1)
    (by rw [hs4N 7 (by decide)]; exact h7) (by simp [hs4, h30])
  have hn5' : ∀ r, r ≠ 40 → r ≠ 45 → r ≠ 47 → r ≠ 48 → s5.nat r = s.nat r := fun r a b c d => by
    rw [hn5 r b c d, hs4N r a]
  set fl : ℕ → ℕ := fun i => s.nat (FB + i) with hfl
  set S : ℕ → Finset ℕ := fun n => ((Finset.range n).filter (fun i => 1 ≤ fl i)).image (fun i => 64 + (i*k + j.val))
    with hS
  obtain ⟨s6, e6, ⟨hn6, hr6⟩, -, -, -⟩ := Ev.forC (c := 41) (b := 3) (N := m) (K := 9) (body := rej3Body)
    (fun n s' => (∀ r, r ≠ 41 → r ≠ 44 → r ≠ 45 → r ≠ 48 → s'.nat r = s5.nat r) ∧
      s'.real = fun r => if r ∈ S n then 1 else s5.real r) s5
    (by decide) (by decide) (by rw [hn5' 3 (by decide) (by decide) (by decide) (by decide)]; exact h3)
    (by rw [hn5' 1 (by decide) (by decide) (by decide) (by decide)]; exact h1)
    ⟨fun r a _ _ _ => by simp [Function.update_apply, a], by funext r; simp [hS]⟩
    (by
      intro n hn s' ⟨hA, hB⟩ hc h3' h1'
      have n10 : s'.nat 10 = FB := by
        rw [hA 10 (by decide) (by decide) (by decide) (by decide),
          hn5' 10 (by decide) (by decide) (by decide) (by decide)]; exact h10
      have n42 : s'.nat 42 = j.val := by
        rw [hA 42 (by decide) (by decide) (by decide) (by decide),
          hn5' 42 (by decide) (by decide) (by decide) (by decide)]; exact h42
      have n4 : s'.nat 4 = k := by
        rw [hA 4 (by decide) (by decide) (by decide) (by decide),
          hn5' 4 (by decide) (by decide) (by decide) (by decide)]; exact h4
      have nfl : s'.nat (FB + n) = fl n := by
        rw [hA _ (by omega) (by omega) (by omega) (by omega), hn5' _ (by omega) (by omega) (by omega) (by omega)]
      set s1 := execList [.natAdd 48 10 41, .natLoad 45 48] s' with hs1
      have e1 := Ev.blk (l := [.natAdd 48 10 41, .natLoad 45 48]) (by decide) s'
      have h45 : s1.nat 45 = fl n := by
        simp [hs1, execList, exec, Function.update_apply, n10, hc]
        rw [if_neg (by omega)]; exact nfl
      have hn1 : ∀ r, r ≠ 45 → r ≠ 48 → s1.nat r = s'.nat r := fun r a b => by
        simp [hs1, execList, exec, Function.update_apply, a, b]
      have hr1 : s1.real = s'.real := by simp [hs1, execList, exec]
      have hSn : S (n+1) = if 1 ≤ fl n then insert (64 + (n*k + j.val)) (S n) else S n := by
        simp only [hS, Finset.range_add_one, Finset.filter_insert]
        split_ifs <;> simp [Finset.image_insert]
      by_cases hf : 1 ≤ fl n
      · set t := execList [.natMul 44 41 4, .natAdd 44 44 42, .natConst 45 64, .natAdd 44 44 45,
          .realStore 44 31] s1 with ht
        have e2 := Ev.blk (l := [.natMul 44 41 4, .natAdd 44 44 42, .natConst 45 64, .natAdd 44 44 45,
          .realStore 44 31]) (by decide) s1
        have htn : ∀ r, r ≠ 44 → r ≠ 45 → t.nat r = s1.nat r := fun r a b => by
          simp [ht, execList, exec, Function.update_apply, a, b]
        have h31' : s1.real 31 = 1 := by
          rw [hr1, hB]; simp only
          rw [if_neg]
          · rw [hr5]; simp only; rw [if_neg (by omega)]; simp [hs4, h31]
          · simp only [hS, Finset.mem_image]; rintro ⟨i, _, hi⟩; omega
        have htr : t.real = Function.update s1.real (64 + (n*k + j.val)) 1 := by
          simp only [ht, execList, exec, Mem.N_real, Mem.R_real, Mem.N_nat, Function.update_apply,
            Nat.reduceEqDiff, ite_true, ite_false, hn1 41 (by decide) (by decide), hc,
            hn1 4 (by decide) (by decide), n4, hn1 42 (by decide) (by decide), n42, h31']
          rw [show n * k + j.val + 64 = 64 + (n*k + j.val) by ring]
        refine ⟨t, Ev.mono (Ev.seq e1 (Ev.yesN (by rw [hn1 1 (by decide) (by decide), h1', h45]; exact hf) e2))
          (by simp), ?_, ?_, ?_, ?_, ?_⟩
        · rw [htn 41 (by decide) (by decide), hn1 41 (by decide) (by decide)]; exact hc
        · rw [htn 3 (by decide) (by decide), hn1 3 (by decide) (by decide)]; exact h3'
        · rw [htn 1 (by decide) (by decide), hn1 1 (by decide) (by decide)]; exact h1'
        · intro r a b d e
          simp only [Mem.N_nat, Function.update_apply, if_neg a]
          rw [htn r b d, hn1 r d e]; exact hA r a b d e
        · funext r
          simp only [Mem.N_real, htr, hr1, hB, hSn, if_pos hf, Function.update_apply]
          by_cases hr : r = 64 + (n*k + j.val)
          · simp [hr]
          · rw [if_neg hr]; simp [Finset.mem_insert, hr]
      · refine ⟨s1, Ev.mono (Ev.seq e1 (Ev.noN (by rw [hn1 1 (by decide) (by decide), h1', h45]; exact hf)
          Ev.skip)) (by simp), ?_, ?_, ?_, ?_, ?_⟩
        · rw [hn1 41 (by decide) (by decide)]; exact hc
        · rw [hn1 3 (by decide) (by decide)]; exact h3'
        · rw [hn1 1 (by decide) (by decide)]; exact h1'
        · intro r a b d e
          simp only [Mem.N_nat, Function.update_apply, if_neg a]
          rw [hn1 r d e]; exact hA r a b d e
        · funext r
          simp only [Mem.N_real, hr1, hB, hSn, if_neg hf])
  set t := exec (.realCopy 63 41) s6 with ht
  have hmem : ∀ r, r ∈ S m ↔ ∃ i, i < m ∧ 1 ≤ fl i ∧ r = 64 + (i*k + j.val) := by
    intro r; simp only [hS, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨i, ⟨hi, hf⟩, rfl⟩; exact ⟨i, hi, hf, rfl⟩
    · rintro ⟨i, hi, hf, rfl⟩; exact ⟨i, ⟨hi, hf⟩, rfl⟩
  have hlt : ∀ i, i < m → i * k + j.val < m * k := fun i hi => ik_lt ⟨i, hi⟩ j
  refine ⟨t, Ev.mono (Ev.seq (Ev.atom (ins := .natConst 40 1) trivial) (Ev.seq e5 (Ev.seq e6
    (Ev.atom (ins := .realCopy 63 41) trivial)))) (by ring_nf; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ht, exec, Mem.R_nat]
    rw [hn6 40 (by decide) (by decide) (by decide) (by decide), hn5 40 (by decide) (by decide) (by decide)]
    simp [hs4]
  · intro r a b d e f g
    simp only [ht, exec, Mem.R_nat]
    rw [hn6 r b d e g, hn5' r a e f g]
  · simp only [ht, exec, Mem.R_real, Function.update_apply, if_true]
    rw [hr6]; simp only
    rw [if_neg (by rw [hmem]; rintro ⟨i, _, _, h⟩; omega), hr5]; simp only; rw [if_neg (by omega)]; rfl
  · intro i j'
    have hl := ik_lt i j'
    simp only [ht, exec, Mem.R_real, Function.update_apply]
    rw [if_neg (by omega), hr6]; simp only
    by_cases hc : j' = j ∧ 1 ≤ s.nat (FB + i.val)
    · rw [if_pos ((hmem _).mpr ⟨i.val, i.isLt, hc.2, by rw [hc.1]⟩), if_pos hc]
    · rw [if_neg, if_neg hc, hr5]
      · simp only; rw [if_pos (by omega)]
      · rw [hmem]; rintro ⟨i', hi', hf, h⟩
        obtain ⟨h1, h2⟩ := ik_inj (k := k) j.isLt j'.isLt (by omega : i' * k + j.val = i.val * k + j'.val)
        exact hc ⟨Fin.ext h2.symm, by rw [← h1]; exact hf⟩
  · intro i
    simp only [ht, exec, Mem.R_real, Function.update_apply]
    rw [if_neg (by omega), hr6]; simp only
    rw [if_neg (by rw [hmem]; rintro ⟨i', hi', _, h⟩; have := hlt i' hi'; omega), hr5]
    simp only; rw [if_pos (by omega)]
  · intro r hr h63
    simp only [ht, exec, Mem.R_real, Function.update_apply, if_neg h63]
    rw [hr6]; simp only
    rw [if_neg (by rw [hmem]; rintro ⟨i', hi', _, h⟩; have := hlt i' hi'; omega), hr5]
    simp only; rw [if_neg (by omega)]; rfl
lemma sum_range_filter (c : ℕ → Prop) [DecidablePred c] (g : ℕ → ℝ) (f : Fin m → ℝ) (cf : Fin m → Prop)
    [DecidablePred cf] (hc : ∀ i : Fin m, c i.val ↔ cf i) (hg : ∀ i : Fin m, g i.val = f i) :
    ∑ i ∈ Finset.range m, (if c i then g i else 0) = ∑ i ∈ Finset.univ.filter cf, f i := by
  rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range (fun i => if c i then g i else 0)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : cf i
  · rw [if_pos ((hc i).mpr h), if_pos h, hg]
  · rw [if_neg (fun h' => h ((hc i).mp h')), if_neg h]
lemma sum_col (f : ℕ → ℝ) (z : Fin (m*k+m) → ℝ) (j : Fin k) (B : Finset (Fin m))
    (he : ∀ (i : Fin m) (j' : Fin k), f (i.val*k+j'.val) = if j' = j ∧ i ∈ B then 1 else 0)
    (ha : ∀ i : Fin m, f (m*k+i.val) = 0) :
    ∑ l : Fin (m*k+m), f l * z l = ∑ i ∈ B, (decV m k z).edge i j := by
  rw [sum_split]
  simp only [he, ha, zero_mul, Finset.sum_const_zero, add_zero, ite_mul, one_mul, zero_mul]
  trans ∑ i, (if i ∈ B then (decV m k z).edge i j else 0)
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ B
    · simp [hi, Finset.sum_ite_eq']
    · simp [hi]
  · rw [Finset.sum_ite_mem, Finset.univ_inter]
lemma body3_spec (on : Bool) (M : Market m k) (HR FB : ℕ) (y : Fin (m*k+m) → ℝ) (s : Mem) (j : Fin k)
    (i0 : Fin m) (hb : Base M HR FB s) (hHR : 64 + (m*k+m) ≤ HR) (hFB : 64 ≤ FB) (hpt : Pt s y)
    (h40 : s.nat 40 = 0) (h42 : s.nat 42 = j.val) (h46 : s.nat 46 = i0.val) (h36 : s.real 36 = M.onRate j) :
    ∃ t, Ev body3 s t (6*(m*k+m) + 33*m + 30) ∧ Prot (m*k+m) s t ∧ t.nat 42 = j.val ∧ t.nat 46 = i0.val ∧
      t.real 36 = M.onRate j ∧
      ((t.nat 40 = 0 ∧ Pt t y ∧ ThrOK M (decV m k y) j i0) ∨ (t.nat 40 = 1 ∧ ValidOut on M t y)) := by
  obtain ⟨hq0, -, -, hn1, hr1⟩ := ratio_spec s 46 37 (by decide) (by simp) (by rw [hb.n9]; omega)
  set s1 := execList (ratioL 46 37) s with hs1
  have e1 : Ev (ratio 46 37) s s1 12 := Ev.blk (l := ratioL 46 37) (by rfl) s
  set s2 := execList [.realCopy 39 30, .realCopy 40 30] s1 with hs2
  have e2 := Ev.blk (l := [.realCopy 39 30, .realCopy 40 30]) (by decide) s1
  have hn2 : ∀ r, s2.nat r = s1.nat r := fun r => by simp [hs2, execList, exec]
  have hr2 : ∀ r, r ≠ 39 → r ≠ 40 → s2.real r = s1.real r := fun r a b => by
    simp [hs2, execList, exec, Function.update_apply, a, b]
  have hr21 : ∀ r, r ≠ 32 → r ≠ 34 → r ≠ 35 → r ≠ 37 → r ≠ 39 → r ≠ 40 → r ≠ 41 → r ≠ 42 →
      s2.real r = s.real r := fun r a b c d e f g h => by rw [hr2 r e f, hr1 r a b c g h d]
  have hn21 : ∀ r, r ≠ 44 → r ≠ 45 → s2.nat r = s.nat r := fun r a b => by rw [hn2, hn1 r a b]
  have n1 := hn21 1 (by decide) (by decide); have n2 := hn21 2 (by decide) (by decide)
  have n3 := hn21 3 (by decide) (by decide); have n4 := hn21 4 (by decide) (by decide)
  have n9 := hn21 9 (by decide) (by decide); have n10 := hn21 10 (by decide) (by decide)
  have n42 := hn21 42 (by decide) (by decide)
  have r30 : s1.real 30 = 0 := by
    rw [hr1 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hb.r30
  obtain ⟨s3, e3, hA, hB, hC, hD, hE⟩ := acc_spec (m := m) (k := k) s2 HR FB j.val
    (by rw [n1]; exact hb.n1) (by rw [n2]; exact hb.n2) (by rw [n3]; exact hb.n3) (by rw [n4]; exact hb.n4)
    (by rw [n9]; exact hb.n9) (by rw [n10]; exact hb.n10) (by rw [n42]; exact h42) (by omega) hFB
    (by simp [hs2, execList, exec, Function.update_apply, r30])
    (by simp [hs2, execList, exec, Function.update_apply, r30])
  have hE_val : ∀ i : Fin m, s2.real (64 + (i.val * k + j.val)) = (decV m k y).edge i j := by
    intro i; have := ik_lt i j
    rw [hr21 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      decV_edge]; exact hpt _ _
  have hL_val : ∀ i : Fin m, s2.real (HR + i.val) = M.offRate i := by
    intro i
    rw [hr21 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hb.lam i
  have hM_val : ∀ i : Fin m, s2.real (HR + (m + i.val)) = M.patience i := by
    intro i
    rw [hr21 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hb.mu i
  have h36' : s2.real 36 = M.onRate j := by
    rw [hr21 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h36
  have hQ0 : s2.real 37 = vv M (decV m k y) j i0 / ww M i0 := by
    rw [hr2 37 (by decide) (by decide), hq0, h46, hb.n4, h42, hb.n9, hb.n3]
    have := ik_lt i0 j
    rw [hpt _ (by omega), hb.lam i0, hb.mu i0, h36]; simp only [vv, ww, decV_edge]
  have hQ : ∀ i : Fin m, (s2.real (64 + (i.val * k + j.val)) / s2.real 36) /
      (s2.real (HR + i.val) / s2.real (HR + (m + i.val))) = vv M (decV m k y) j i / ww M i := by
    intro i; rw [hE_val, hL_val, hM_val, h36']; rfl
  have hSV : s3.real 39 = ∑ i ∈ Bset M (decV m k y) j i0, (decV m k y).edge i j := by
    rw [hD]; exact sum_range_filter _ _ _ _ (fun i => by beta_reduce; rw [hQ0, hQ i]) (fun i => hE_val i)
  have hSW : s3.real 40 = ∑ i ∈ Bset M (decV m k y) j i0, ww M i := by
    rw [hE]; exact sum_range_filter _ _ _ _ (fun i => by beta_reduce; rw [hQ0, hQ i])
      (fun i => by rw [hL_val, hM_val]; rfl)
  have hflag : ∀ i : Fin m, 1 ≤ s3.nat (FB + i.val) ↔ i ∈ Bset M (decV m k y) j i0 := by
    intro i
    rw [hB i.val i.isLt]; beta_reduce; rw [hQ0, hQ i]
    simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h <;> simp [h]
  set s4 := execList [.realSub 41 30 40, .realExp 41 41, .realSub 41 31 41, .realMul 41 36 41] s3 with hs4
  have e4 := Ev.blk (l := [.realSub 41 30 40, .realExp 41 41, .realSub 41 31 41, .realMul 41 36 41])
    (by decide) s3
  have hC' : ∀ r, r ≠ 32 → r ≠ 34 → r ≠ 35 → r ≠ 37 → r ≠ 38 → r ≠ 39 → r ≠ 40 → r ≠ 41 → r ≠ 42 →
      s3.real r = s.real r := fun r a b c d e f g h l => by rw [hC r a b c e f g h l, hr21 r a b c d f g h l]
  have r30' : s3.real 30 = 0 := by
    rw [hC' 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact hb.r30
  have r31' : s3.real 31 = 1 := by
    rw [hC' 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact hb.r31
  have r36' : s3.real 36 = M.onRate j := by
    rw [hC' 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h36
  have hRHS : s4.real 41 = M.onRate j * (1 - Real.exp (-(∑ i ∈ Bset M (decV m k y) j i0, ww M i))) := by
    simp [hs4, execList, exec, Function.update_apply, r30', r31', r36', hSW]
  have hn4 : ∀ r, s4.nat r = s3.nat r := fun r => by simp [hs4, execList, exec]
  have hr4 : ∀ r, r ≠ 41 → s4.real r = s3.real r := fun r a => by
    simp [hs4, execList, exec, Function.update_apply, a]
  have hA' : ∀ r, r ≠ 41 → r ≠ 44 → r ≠ 45 → r ≠ 48 → r < FB → s4.nat r = s.nat r := fun r a b c d e => by
    rw [hn4, hA r a b c d e, hn21 r b c]
  have hpt4 : Pt s4 y := by
    intro l hl
    rw [hr4 _ (by omega), hC' _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hpt l hl
  have hp4 : Prot (m*k+m) s s4 := by
    refine ⟨fun r hr => hA' r (by omega) (by omega) (by omega) (by omega) (by omega), fun r hr => ?_⟩
    rw [hr4 r (by omega)]
    exact hC' r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hb4 := hb.prot hHR hp4
  have r36'' : s4.real 36 = M.onRate j := by rw [hr4 36 (by decide)]; exact r36'
  have n42' : s4.nat 42 = j.val := by
    rw [hA' 42 (by decide) (by decide) (by decide) (by decide) (by omega)]; exact h42
  have n46' : s4.nat 46 = i0.val := by
    rw [hA' 46 (by decide) (by decide) (by decide) (by decide) (by omega)]; exact h46
  have n40' : s4.nat 40 = 0 := by
    rw [hA' 40 (by decide) (by decide) (by decide) (by decide) (by omega)]; exact h40
  have hSV4 : s4.real 39 = ∑ i ∈ Bset M (decV m k y) j i0, (decV m k y).edge i j := by
    rw [hr4 39 (by decide)]; exact hSV
  by_cases hok : s4.real 39 ≤ s4.real 41
  · refine ⟨s4, Ev.mono (Ev.seq e1 (Ev.seq e2 (Ev.seq e3 (Ev.seq e4 (Ev.yesR hok Ev.skip))))) (by simp; omega),
      hp4, n42', n46', r36'', Or.inl ⟨n40', hpt4, ?_⟩⟩
    unfold ThrOK; rw [← hSV4, ← hRHS]; exact hok
  · obtain ⟨t, et, ht40, htn, ht63, hte, hta, htr⟩ := rej3_spec (m := m) (k := k) s4 FB j hb4.n1 hb4.n3 hb4.n4
      hb4.n7 hb4.n10 hFB n42' hb4.r30 hb4.r31
    have hfl4 : ∀ i : Fin m, s4.nat (FB + i.val) = s3.nat (FB + i.val) := fun i => hn4 _
    refine ⟨t, Ev.mono (Ev.seq e1 (Ev.seq e2 (Ev.seq e3 (Ev.seq e4 (Ev.noR hok et))))) (by simp; omega),
      ?_, ?_, ?_, ?_, Or.inr ⟨ht40, ?_, ?_⟩⟩
    · exact hp4.trans ⟨fun r hr => htn r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        fun r hr => htr r (by omega) (by omega)⟩
    · rw [htn 42 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact n42'
    · rw [htn 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact n46'
    · rw [htr 36 (by omega) (by decide)]; exact r36''
    · have hte' : ∀ (i : Fin m) (j' : Fin k), t.real (64 + (i.val*k+j'.val)) =
          if j' = j ∧ i ∈ Bset M (decV m k y) j i0 then 1 else 0 := by
        intro i j'; rw [hte, hfl4]; simp only [hflag]
      rw [sum_col (fun l => t.real (64 + l)) y j _ hte' hta, ht63, ← hSV4]
      exact lt_of_not_ge hok
    · intro z hz
      have hte' : ∀ (i : Fin m) (j' : Fin k), t.real (64 + (i.val*k+j'.val)) =
          if j' = j ∧ i ∈ Bset M (decV m k y) j i0 then 1 else 0 := by
        intro i j'; rw [hte, hfl4]; simp only [hflag]
      rw [sum_col (fun l => t.real (64 + l)) z j _ hte' hta, ht63, hRHS]
      exact hz.off.2.1 j _
lemma St.mono {on : Bool} {M : Market m k} {y : Fin (m*k+m) → ℝ} {P Q : Prop} {s : Mem} (h : St on M y P s)
    (hPQ : P → Q) : St on M y Q s := by
  rcases h with ⟨a, b, c⟩ | h
  · exact Or.inl ⟨a, b, hPQ c⟩
  · exact Or.inr h
lemma inner3_spec (on : Bool) (M : Market m k) (HR FB : ℕ) (y : Fin (m*k+m) → ℝ) (P : Prop) (s : Mem)
    (j : Fin k) (hb : Base M HR FB s) (hHR : 64 + (m*k+m) ≤ HR) (hFB : 64 ≤ FB) (h42 : s.nat 42 = j.val)
    (h36 : s.real 36 = M.onRate j) (hs : St on M y P s) :
    ∃ t, Ev (forC 46 3 (.condN 40 2 body3 .skip)) s t (m*(6*(m*k+m)+33*m+35)+2) ∧ Prot (m*k+m) s t ∧
      t.nat 42 = j.val ∧ St on M y (P ∧ ∀ i0 : Fin m, ThrOK M (decV m k y) j i0) t := by
  obtain ⟨t, et, ⟨hp, h42t, -, hst⟩, -⟩ := Ev.forC (c := 46) (b := 3) (N := m) (K := 6*(m*k+m)+33*m+32)
    (body := .condN 40 2 body3 .skip)
    (fun n s' => Prot (m*k+m) s s' ∧ s'.nat 42 = j.val ∧ s'.real 36 = M.onRate j ∧
      St on M y (P ∧ ∀ i0 : Fin m, i0.val < n → ThrOK M (decV m k y) j i0) s') s
    (by decide) (by decide) hb.n3 hb.n1
    ⟨Prot.N 46 0 (by decide), by simp [Function.update_apply, h42], h36, by
      rcases hs with ⟨h40, hpt, hP⟩ | ⟨h40, hv⟩
      · exact Or.inl ⟨by simpa using h40, hpt, hP, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      · exact Or.inr ⟨by simpa using h40, hv⟩⟩
    (by
      intro n hn s' ⟨hp', h42', h36', hst'⟩ hc h3 h1
      have hb' := hb.prot hHR hp'
      rcases hst' with ⟨h40, hpt, hP, hthr⟩ | ⟨h40, hv⟩
      · obtain ⟨t, et, hpt', ht42, ht46, ht36, hres⟩ := body3_spec on M HR FB y s' j ⟨n, hn⟩ hb' hHR hFB hpt
          h40 h42' hc h36'
        refine ⟨t, Ev.mono (Ev.yesN (by rw [h40, hb'.n2]) et) (by omega), ht46, ?_, ?_, ?_⟩
        · rw [hpt'.1 3 (by simp)]; exact h3
        · rw [hpt'.1 1 (by simp)]; exact h1
        · refine ⟨(hp'.trans hpt').trans (Prot.N 46 _ (by decide)), by simp [Function.update_apply, ht42],
            by simp [ht36], ?_⟩
          rcases hres with ⟨a, b, c⟩ | ⟨a, b⟩
          · refine Or.inl ⟨by simp [Function.update_apply, a], b, hP, fun i hi => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
            · exact hthr i h
            · have : i = ⟨n, hn⟩ := Fin.ext h
              rw [this]; exact c
          · exact Or.inr ⟨by simp [Function.update_apply, a], b⟩
      · refine ⟨s', Ev.mono (Ev.noN (by rw [h40, hb'.n2]; omega) Ev.skip) (by omega), hc, h3, h1, ?_⟩
        exact ⟨hp'.trans (Prot.N 46 _ (by decide)), by simp [Function.update_apply, h42'], by simp [h36'],
          Or.inr ⟨by simp [Function.update_apply, h40], hv⟩⟩)
  refine ⟨t, Ev.mono et (by ring_nf; omega), hp, h42t, ?_⟩
  exact hst.mono (fun ⟨a, b⟩ => ⟨a, fun i => b i i.isLt⟩)
lemma check3_spec (on : Bool) (M : Market m k) (HR FB : ℕ) (y : Fin (m*k+m) → ℝ) (P : Prop) (s : Mem)
    (hb : Base M HR FB s) (hHR : 64 + (m*k+m) ≤ HR) (hFB : 64 ≤ FB) (hs : St on M y P s) :
    ∃ t, Ev check3 s t (k*(m*(6*(m*k+m)+33*m+35)+9)+2) ∧ Prot (m*k+m) s t ∧
      St on M y (P ∧ ∀ (j : Fin k) (i0 : Fin m), ThrOK M (decV m k y) j i0) t := by
  obtain ⟨t, et, ⟨hp, hst⟩, -⟩ := Ev.forC (c := 42) (b := 4) (N := k) (K := m*(6*(m*k+m)+33*m+35)+6)
    (body := .seq (block [.natAdd 44 9 3, .natAdd 44 44 3, .natAdd 44 44 42, .realLoad 36 44])
      (forC 46 3 (.condN 40 2 body3 .skip)))
    (fun n s' => Prot (m*k+m) s s' ∧
      St on M y (P ∧ ∀ j : Fin k, j.val < n → ∀ i0 : Fin m, ThrOK M (decV m k y) j i0) s') s
    (by decide) (by decide) hb.n4 hb.n1
    ⟨Prot.N 42 0 (by decide), by
      rcases hs with ⟨h40, hpt, hP⟩ | ⟨h40, hv⟩
      · exact Or.inl ⟨by simpa using h40, hpt, hP, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      · exact Or.inr ⟨by simpa using h40, hv⟩⟩
    (by
      intro n hn s' ⟨hp', hst'⟩ hc h4 h1
      have hb' := hb.prot hHR hp'
      set s1 := execList [.natAdd 44 9 3, .natAdd 44 44 3, .natAdd 44 44 42, .realLoad 36 44] s' with hs1
      have e1 := Ev.blk (l := [.natAdd 44 9 3, .natAdd 44 44 3, .natAdd 44 44 42, .realLoad 36 44]) (by decide) s'
      have hp1 : Prot (m*k+m) s' s1 := by
        refine ⟨fun r hr => ?_, fun r hr => ?_⟩
        · rcases hr with h | h | h | h | h | h | h | h <;> subst h <;>
            simp [hs1, execList, exec, Function.update_apply]
        · simp [hs1, execList, exec, Function.update_apply]; intro h; omega
      have h36 : s1.real 36 = M.onRate ⟨n, hn⟩ := by
        simp [hs1, execList, exec, hb'.n9, hb'.n3, hc]
        rw [show HR + m + m + n = HR + (2*m + (⟨n, hn⟩ : Fin k).val) by simp; ring]; exact hb'.gam _
      have h42 : s1.nat 42 = n := by simp [hs1, execList, exec, hc]
      have hst1 : St on M y (P ∧ ∀ j : Fin k, j.val < n → ∀ i0 : Fin m, ThrOK M (decV m k y) j i0) s1 := by
        rcases hst' with ⟨h40, hpt, hP⟩ | ⟨h40, hv⟩
        · refine Or.inl ⟨by simp [hs1, execList, exec, h40], fun l hl => ?_, hP⟩
          simp [hs1, execList, exec, Function.update_apply, show 64 + l ≠ 36 by omega]; exact hpt l hl
        · refine Or.inr ⟨by simp [hs1, execList, exec, h40], ?_⟩
          have hr : ∀ r, r ≠ 36 → s1.real r = s'.real r := fun r hr => by
            simp [hs1, execList, exec, Function.update_apply, hr]
          unfold ValidOut at hv ⊢
          simp only [hr 63 (by decide), fun l : Fin (m*k+m) => hr (64 + l.val) (by omega)]
          exact hv
      obtain ⟨t, et, hpt, ht42, hst2⟩ := inner3_spec on M HR FB y _ s1 ⟨n, hn⟩ (hb'.prot hHR hp1) hHR hFB h42
        h36 hst1
      refine ⟨t, Ev.mono (Ev.seq e1 et) (by simp; omega), ht42, ?_, ?_, ?_⟩
      · rw [hpt.1 4 (by simp), hp1.1 4 (by simp)]; exact h4
      · rw [hpt.1 1 (by simp), hp1.1 1 (by simp)]; exact h1
      · refine ⟨((hp'.trans hp1).trans hpt).trans (Prot.N 42 _ (by decide)), ?_⟩
        have hst3 := hst2.mono (Q := P ∧ ∀ j : Fin k, j.val < n + 1 → ∀ i0 : Fin m, ThrOK M (decV m k y) j i0)
          (fun ⟨⟨a, b⟩, c⟩ => ⟨a, fun j hj i0 => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
            · exact b j h i0
            · have : j = ⟨n, hn⟩ := Fin.ext h
              rw [this]; exact c i0⟩)
        rcases hst3 with ⟨a, b, c⟩ | ⟨a, b⟩
        · exact Or.inl ⟨by simp [Function.update_apply, a], b, c⟩
        · exact Or.inr ⟨by simp [Function.update_apply, a], b⟩)
  refine ⟨t, Ev.mono et (by ring_nf; omega), hp, ?_⟩
  exact hst.mono (fun ⟨a, b⟩ => ⟨a, fun j => b j j.isLt⟩)
def C4 (M : Market m k) (x : LPSol m k) (i : Fin m) (j : Fin k) : Prop :=
  x.edge i j / M.onRate j ≤ x.abandon i / M.patience i
lemma sum_two (f : ℕ → ℝ) (z : Fin (m*k+m) → ℝ) (i : Fin m) (j : Fin k) (a b : ℝ)
    (he : ∀ (i' : Fin m) (j' : Fin k), f (i'.val*k+j'.val) = if i' = i ∧ j' = j then a else 0)
    (ha : ∀ i' : Fin m, f (m*k+i'.val) = if i' = i then b else 0) :
    ∑ l : Fin (m*k+m), f l * z l = a * (decV m k z).edge i j + b * (decV m k z).abandon i := by
  rw [sum_split]
  simp only [he, ha, ite_mul, zero_mul]
  congr 1
  · rw [Finset.sum_eq_single i (fun i' _ h => by simp [h]) (by simp)]
    rw [Finset.sum_eq_single j (fun j' _ h => by simp [h]) (by simp)]
    simp
  · simp [Finset.sum_ite_eq']
lemma body4_spec (M : Market m k) (HR FB : ℕ) (y : Fin (m*k+m) → ℝ) (s : Mem) (i : Fin m) (j : Fin k)
    (hb : Base M HR FB s) (hHR : 64 + (m*k+m) ≤ HR) (hpt : Pt s y) (h41 : s.nat 41 = i.val)
    (h42 : s.nat 42 = j.val) (h40 : s.nat 40 = 0) :
    ∃ t, Ev body4 s t (6*(m*k+m) + 32) ∧ Prot (m*k+m) s t ∧ t.nat 41 = i.val ∧ t.nat 42 = j.val ∧
      ((t.nat 40 = 0 ∧ Pt t y ∧ C4 M (decV m k y) i j) ∨ (t.nat 40 = 1 ∧ ValidOut true M t y)) := by
  set s1 := execList body4L s with hs1
  have e1 : Ev (block body4L) s s1 17 := Ev.blk (l := body4L) (by decide) s
  have hil := ik_lt i j
  have hn1 : ∀ r, r ≠ 44 → r ≠ 45 → s1.nat r = s.nat r := fun r a b => by
    simp [hs1, body4L, execList, exec, Function.update_apply, a, b]
  have hr1 : ∀ r, r ≠ 32 → r ≠ 33 → r ≠ 35 → r ≠ 36 → r ≠ 41 → r ≠ 42 → s1.real r = s.real r :=
    fun r a b c d e f => by simp [hs1, body4L, execList, exec, Function.update_apply, a, b, c, d, e, f]
  have hx : s.real (64 + (i.val*k + j.val)) = (decV m k y).edge i j := by rw [decV_edge]; exact hpt _ _
  have ha : s.real (64 + (m*k + i.val)) = (decV m k y).abandon i := by rw [decV_ab]; exact hpt _ _
  have hg : s.real (HR + (2*m + j.val)) = M.onRate j := hb.gam j
  have hmu : s.real (HR + (m + i.val)) = M.patience i := hb.mu i
  have e9 : HR + m + m + j.val = HR + (2*m + j.val) := by ring
  have e10 : HR + m + i.val = HR + (m + i.val) := by ring
  have e11 : i.val * k + j.val + 64 = 64 + (i.val*k + j.val) := by ring
  have e12 : 64 + m*k + i.val = 64 + (m*k + i.val) := by ring
  have r41 : s1.real 41 = (decV m k y).edge i j / M.onRate j := by
    simp [hs1, body4L, execList, exec, Function.update_apply, h41, h42, hb.n4, hb.n9, hb.n3, hb.n8, e9, e10,
      e11, e12, show HR + (2*m + j.val) ≠ 32 by omega]
    rw [hx, hg]
  have r42 : s1.real 42 = (decV m k y).abandon i / M.patience i := by
    simp [hs1, body4L, execList, exec, Function.update_apply, h41, h42, hb.n4, hb.n9, hb.n3, hb.n8, e9, e10,
      e11, e12, show HR + (2*m + j.val) ≠ 32 by omega, show HR + (m + i.val) ≠ 33 by omega,
      show HR + (m + i.val) ≠ 36 by omega, show HR + (m + i.val) ≠ 41 by omega,
      show HR + (m + i.val) ≠ 32 by omega, show 64 + (m*k + i.val) ≠ 32 by omega,
      show 64 + (m*k + i.val) ≠ 36 by omega, show 64 + (m*k + i.val) ≠ 41 by omega]
    rw [ha, hmu]
  have r36 : s1.real 36 = M.onRate j := by
    rw [← hg]; simp [hs1, body4L, execList, exec, Function.update_apply, h41, h42, hb.n4, hb.n9, hb.n3, e9,
      show HR + (2*m + j.val) ≠ 32 by omega]
  have r35 : s1.real 35 = M.patience i := by
    rw [← hmu]; simp [hs1, body4L, execList, exec, Function.update_apply, h41, h42, hb.n4, hb.n9, hb.n3, e9,
      e10, show HR + (2*m + j.val) ≠ 32 by omega, show HR + (m + i.val) ≠ 33 by omega,
      show HR + (m + i.val) ≠ 36 by omega, show HR + (m + i.val) ≠ 41 by omega,
      show HR + (m + i.val) ≠ 32 by omega]
  have n45 : s1.nat 45 = 64 := by simp [hs1, body4L, execList, exec]
  have hp1 : Prot (m*k+m) s s1 := ⟨fun r hr => hn1 r (by omega) (by omega),
    fun r hr => hr1 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  have hpt1 : Pt s1 y := by
    intro l hl; rw [hr1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hpt l hl
  have hb1 := hb.prot hHR hp1
  by_cases hok : s1.real 41 ≤ s1.real 42
  · refine ⟨s1, Ev.mono (Ev.seq e1 (Ev.yesR hok Ev.skip)) (by simp [body4L]), hp1, ?_, ?_, Or.inl ⟨?_, hpt1, ?_⟩⟩
    · rw [hn1 41 (by decide) (by decide)]; exact h41
    · rw [hn1 42 (by decide) (by decide)]; exact h42
    · rw [hn1 40 (by decide) (by decide)]; exact h40
    · unfold C4; rw [← r41, ← r42]; exact hok
  · set s2 := s1.N 40 1 with hs2
    have hs2N : ∀ r, r ≠ 40 → s2.nat r = s1.nat r := fun r hr => by simp [hs2, Function.update_apply, hr]
    obtain ⟨s3, e3, hn3, hr3⟩ := zeroN_spec s2 (m*k+m) (by rw [hs2N 1 (by decide)]; exact hb1.n1)
      (by rw [hs2N 7 (by decide)]; exact hb1.n7) (by simp [hs2, hb1.r30])
    have hlo : ∀ r, r < 64 → s3.real r = s1.real r := fun r hr => by
      rw [hr3]; simp only; rw [if_neg (by omega)]; rfl
    have hn3' : ∀ r, r ≠ 40 → r ≠ 45 → r ≠ 47 → r ≠ 48 → s3.nat r = s1.nat r := fun r a b c d => by
      rw [hn3 r b c d, hs2N r a]
    set t := execList rej4L s3 with ht
    have e4 : Ev (block rej4L) s3 t 11 := Ev.blk (l := rej4L) (by decide) s3
    have m41 : s3.nat 41 = i.val := by
      rw [hn3' 41 (by decide) (by decide) (by decide) (by decide), hn1 41 (by decide) (by decide)]; exact h41
    have m42 : s3.nat 42 = j.val := by
      rw [hn3' 42 (by decide) (by decide) (by decide) (by decide), hn1 42 (by decide) (by decide)]; exact h42
    have m4 : s3.nat 4 = k := by rw [hn3' 4 (by decide) (by decide) (by decide) (by decide)]; exact hb1.n4
    have m8 : s3.nat 8 = m*k := by rw [hn3' 8 (by decide) (by decide) (by decide) (by decide)]; exact hb1.n8
    have q31 : s3.real 31 = 1 := by rw [hlo 31 (by decide)]; exact hb1.r31
    have q43 : s3.real 43 = -1 := by rw [hlo 43 (by decide)]; exact hb1.r43
    have q36 : s3.real 36 = M.onRate j := by rw [hlo 36 (by decide)]; exact r36
    have q35 : s3.real 35 = M.patience i := by rw [hlo 35 (by decide)]; exact r35
    have q30 : s3.real 30 = 0 := by rw [hlo 30 (by decide)]; exact hb1.r30
    have htr : t.real = Function.update (Function.update (Function.update (Function.update
        (Function.update s3.real 41 (1 / M.onRate j)) (64 + (i.val*k+j.val)) (1 / M.onRate j))
        42 (-1 / M.patience i)) (64 + (m*k+i.val)) (-1 / M.patience i)) 63 0 := by
      simp only [ht, rej4L, execList, exec, Mem.N_real, Mem.R_real, Mem.N_nat, Mem.R_nat, Function.update_apply,
        Nat.reduceEqDiff, ite_true, ite_false, m41, m42, m4, m8, q31, q43, q36, q35, q30]
      funext r
      simp only [Function.update_apply, e11, e12,
        show (41:ℕ) ≠ 64 + (i.val*k+j.val) by omega, show (42:ℕ) ≠ 64 + (m*k+i.val) by omega,
        show (30:ℕ) ≠ 64 + (i.val*k+j.val) by omega, show (30:ℕ) ≠ 64 + (m*k+i.val) by omega,
        show (42:ℕ) ≠ 64 + (i.val*k+j.val) by omega, show (30:ℕ) ≠ 41 by omega, show (30:ℕ) ≠ 42 by omega,
        ite_false]
    have htn : ∀ r, r ≠ 44 → r ≠ 45 → t.nat r = s3.nat r := fun r a b => by
      simp [ht, rej4L, execList, exec, Function.update_apply, a, b]
    have hnorm_e : ∀ (i' : Fin m) (j' : Fin k), t.real (64 + (i'.val*k+j'.val)) =
        if i' = i ∧ j' = j then 1 / M.onRate j else 0 := by
      intro i' j'
      have := ik_lt i' j'
      rw [htr]
      simp only [Function.update_apply, if_neg (show 64 + (i'.val*k+j'.val) ≠ 63 by omega),
        if_neg (show 64 + (i'.val*k+j'.val) ≠ 64 + (m*k+i.val) by omega),
        if_neg (show 64 + (i'.val*k+j'.val) ≠ 42 by omega), if_neg (show 64 + (i'.val*k+j'.val) ≠ 41 by omega)]
      by_cases hij : i' = i ∧ j' = j
      · rw [if_pos (by rw [hij.1, hij.2]), if_pos hij]
      · rw [if_neg, if_neg hij, hr3]
        · simp only; rw [if_pos (by omega)]
        · intro h
          obtain ⟨a, b⟩ := ik_inj (k := k) j'.isLt j.isLt (by omega : i'.val * k + j'.val = i.val * k + j.val)
          exact hij ⟨Fin.ext a, Fin.ext b⟩
    have hnorm_a : ∀ i' : Fin m, t.real (64 + (m*k+i'.val)) = if i' = i then -1 / M.patience i else 0 := by
      intro i'
      rw [htr]
      simp only [Function.update_apply, if_neg (show 64 + (m*k+i'.val) ≠ 63 by omega)]
      by_cases hii : i' = i
      · rw [if_pos (by rw [hii]), if_pos hii]
      · rw [if_neg (fun h => hii (Fin.ext (by omega))), if_neg hii,
          if_neg (show 64 + (m*k+i'.val) ≠ 42 by omega), if_neg (by omega),
          if_neg (show 64 + (m*k+i'.val) ≠ 41 by omega), hr3]
        simp only; rw [if_pos (by omega)]
    have h63 : t.real 63 = 0 := by rw [htr]; simp
    refine ⟨t, Ev.mono (Ev.seq e1 (Ev.noR hok (Ev.seq (Ev.atom (ins := .natConst 40 1) trivial)
      (Ev.seq e3 e4)))) (by omega), ?_, ?_, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
    · refine hp1.trans ⟨fun r hr => ?_, fun r hr => ?_⟩
      · rw [htn r (by omega) (by omega), hn3' r (by omega) (by omega) (by omega) (by omega)]
      · rw [htr]
        simp only [Function.update_apply]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hr3]
        simp only; rw [if_neg (by omega)]; rfl
    · rw [htn 41 (by decide) (by decide)]; exact m41
    · rw [htn 42 (by decide) (by decide)]; exact m42
    · rw [htn 40 (by decide) (by decide), hn3 40 (by decide) (by decide) (by decide)]; simp [hs2]
    · rw [sum_two (fun l => t.real (64 + l)) y i j _ _ hnorm_e hnorm_a, h63]
      rw [r41, r42] at hok
      have : (decV m k y).abandon i / M.patience i < (decV m k y).edge i j / M.onRate j := lt_of_not_ge hok
      have h1 : 1 / M.onRate j * (decV m k y).edge i j = (decV m k y).edge i j / M.onRate j := by ring
      have h2 : -1 / M.patience i * (decV m k y).abandon i = -((decV m k y).abandon i / M.patience i) := by ring
      rw [h1, h2]; linarith
    · intro z hz
      rw [sum_two (fun l => t.real (64 + l)) z i j _ _ hnorm_e hnorm_a, h63]
      have := hz.2 i j
      have h1 : 1 / M.onRate j * (decV m k z).edge i j = (decV m k z).edge i j / M.onRate j := by ring
      have h2 : -1 / M.patience i * (decV m k z).abandon i = -((decV m k z).abandon i / M.patience i) := by ring
      rw [h1, h2]; linarith
lemma inner4_spec (M : Market m k) (HR FB : ℕ) (y : Fin (m*k+m) → ℝ) (P : Prop) (s : Mem)
    (i : Fin m) (hb : Base M HR FB s) (hHR : 64 + (m*k+m) ≤ HR) (h41 : s.nat 41 = i.val)
    (hs : St true M y P s) :
    ∃ t, Ev (forC 42 4 (.condN 40 2 body4 .skip)) s t (k*(6*(m*k+m)+37)+2) ∧ Prot (m*k+m) s t ∧
      t.nat 41 = i.val ∧ St true M y (P ∧ ∀ j : Fin k, C4 M (decV m k y) i j) t := by
  obtain ⟨t, et, ⟨hp, h41t, hst⟩, -⟩ := Ev.forC (c := 42) (b := 4) (N := k) (K := 6*(m*k+m)+34)
    (body := .condN 40 2 body4 .skip)
    (fun n s' => Prot (m*k+m) s s' ∧ s'.nat 41 = i.val ∧
      St true M y (P ∧ ∀ j : Fin k, j.val < n → C4 M (decV m k y) i j) s') s
    (by decide) (by decide) hb.n4 hb.n1
    ⟨Prot.N 42 0 (by decide), by simp [Function.update_apply, h41], by
      rcases hs with ⟨h40, hpt, hP⟩ | ⟨h40, hv⟩
      · exact Or.inl ⟨by simpa using h40, hpt, hP, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      · exact Or.inr ⟨by simpa using h40, hv⟩⟩
    (by
      intro n hn s' ⟨hp', h41', hst'⟩ hc h4 h1
      have hb' := hb.prot hHR hp'
      rcases hst' with ⟨h40, hpt, hP, hc4⟩ | ⟨h40, hv⟩
      · obtain ⟨t, et, hpt', ht41, ht42, hres⟩ := body4_spec M HR FB y s' i ⟨n, hn⟩ hb' hHR hpt h41' hc h40
        refine ⟨t, Ev.mono (Ev.yesN (by rw [h40, hb'.n2]) et) (by omega), ht42, ?_, ?_, ?_⟩
        · rw [hpt'.1 4 (by simp)]; exact h4
        · rw [hpt'.1 1 (by simp)]; exact h1
        · refine ⟨(hp'.trans hpt').trans (Prot.N 42 _ (by decide)), by simp [Function.update_apply, ht41], ?_⟩
          rcases hres with ⟨a, b, c⟩ | ⟨a, b⟩
          · refine Or.inl ⟨by simp [Function.update_apply, a], b, hP, fun j hj => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
            · exact hc4 j h
            · have : j = ⟨n, hn⟩ := Fin.ext h
              rw [this]; exact c
          · exact Or.inr ⟨by simp [Function.update_apply, a], b⟩
      · refine ⟨s', Ev.mono (Ev.noN (by rw [h40, hb'.n2]; omega) Ev.skip) (by omega), hc, h4, h1, ?_⟩
        exact ⟨hp'.trans (Prot.N 42 _ (by decide)), by simp [Function.update_apply, h41'],
          Or.inr ⟨by simp [Function.update_apply, h40], hv⟩⟩)
  refine ⟨t, Ev.mono et (by ring_nf; omega), hp, h41t, ?_⟩
  exact hst.mono (fun ⟨a, b⟩ => ⟨a, fun j => b j j.isLt⟩)
lemma check4_spec (M : Market m k) (HR FB : ℕ) (y : Fin (m*k+m) → ℝ) (P : Prop) (s : Mem)
    (hb : Base M HR FB s) (hHR : 64 + (m*k+m) ≤ HR) (hs : St true M y P s) :
    ∃ t, Ev check4 s t (m*(k*(6*(m*k+m)+37)+5)+2) ∧ Prot (m*k+m) s t ∧
      St true M y (P ∧ ∀ (i : Fin m) (j : Fin k), C4 M (decV m k y) i j) t := by
  obtain ⟨t, et, ⟨hp, hst⟩, -⟩ := Ev.forC (c := 41) (b := 3) (N := m) (K := k*(6*(m*k+m)+37)+2)
    (body := forC 42 4 (.condN 40 2 body4 .skip))
    (fun n s' => Prot (m*k+m) s s' ∧
      St true M y (P ∧ ∀ i : Fin m, i.val < n → ∀ j : Fin k, C4 M (decV m k y) i j) s') s
    (by decide) (by decide) hb.n3 hb.n1
    ⟨Prot.N 41 0 (by decide), by
      rcases hs with ⟨h40, hpt, hP⟩ | ⟨h40, hv⟩
      · exact Or.inl ⟨by simpa using h40, hpt, hP, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      · exact Or.inr ⟨by simpa using h40, hv⟩⟩
    (by
      intro n hn s' ⟨hp', hst'⟩ hc h3 h1
      have hb' := hb.prot hHR hp'
      obtain ⟨t, et, hpt, ht41, hst2⟩ := inner4_spec M HR FB y _ s' ⟨n, hn⟩ hb' hHR hc hst'
      refine ⟨t, et, ht41, ?_, ?_, ?_⟩
      · rw [hpt.1 3 (by simp)]; exact h3
      · rw [hpt.1 1 (by simp)]; exact h1
      · refine ⟨(hp'.trans hpt).trans (Prot.N 41 _ (by decide)), ?_⟩
        have hst3 := hst2.mono (Q := P ∧ ∀ i : Fin m, i.val < n + 1 → ∀ j : Fin k, C4 M (decV m k y) i j)
          (fun ⟨⟨a, b⟩, c⟩ => ⟨a, fun i hi j => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
            · exact b i h j
            · have : i = ⟨n, hn⟩ := Fin.ext h
              rw [this]; exact c j⟩)
        rcases hst3 with ⟨a, b, c⟩ | ⟨a, b⟩
        · exact Or.inl ⟨by simp [Function.update_apply, a], b, c⟩
        · exact Or.inr ⟨by simp [Function.update_apply, a], b⟩)
  refine ⟨t, Ev.mono et (by ring_nf; omega), hp, ?_⟩
  exact hst.mono (fun ⟨a, b⟩ => ⟨a, fun i => b i i.isLt⟩)
end SBMRam


