-- Prove2me | Definitions.hex_75.hex_e7.Def_ZI581_HL
-- name    : ZI581_HL
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T05:27:19.709897+00:00
-- url     : https://prove2.me/theorems/75e78638-8b06-4e43-8952-a62f8f46415b
-- title:
--   Zamir reduction library: HL
-- statement:
--   Library chunk for the formalization of Zamir's worst-case to average-case reduction for matrix multiplication (Theorem 1.1). It defines a small structured programming language (assignments, conditionals, bounded for- and while-loops, oracle calls) together with a compiler into the platform's oracle machine, proves that the compiled code simulates the structured semantics step by step, and provides a structural running-time bound. It also fixes the memory/register layout and the clean mathematical distributions (uniform matrices, Freivalds tests, the amplified inverter, the complementary Schur complement trial, the self-correction loop) that the concrete programs implement.
-- source:
--   Or Zamir, Worst-Case to Average-Case Reductions for Basic Linear Algebra (STOC 2027 submission #581), Section 2 (Proposition 2.1, Lemmas 2.2-2.5, Theorem 1.1)

import Mathlib
import Definitions.hex_da.hex_db.Def_ZamirInversion581_Mult_Machine
import Definitions.hex_04.hex_88.Def_ZamirInversion581_Mult_SchurExecution

section
set_option autoImplicit false
namespace ZamirInversion581.Mult.HL
open ZamirInversion581.Mult
theorem pmf_bind_congr {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff p a).2 ha)]
noncomputable def kIter {α : Type*} (K : α → PMF α) : ℕ → α → PMF α
  | 0, x => PMF.pure x
  | N + 1, x => (K x).bind (kIter K N)
theorem kIter_zero {α : Type*} (K : α → PMF α) (x : α) : kIter K 0 x = PMF.pure x := rfl
theorem kIter_succ {α : Type*} (K : α → PMF α) (N : ℕ) (x : α) :
    kIter K (N + 1) x = (K x).bind (kIter K N) := rfl
theorem kIter_add {α : Type*} (K : α → PMF α) (a b : ℕ) (x : α) :
    kIter K (a + b) x = (kIter K a x).bind (kIter K b) := by
  induction a generalizing x with
  | zero => simp [kIter]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, kIter_succ, kIter_succ, PMF.bind_bind]
    congr 1; funext y; exact ih y
theorem kIter_succ' {α : Type*} (K : α → PMF α) (N : ℕ) (x : α) :
    kIter K (N + 1) x = (kIter K N x).bind K := by
  rw [kIter_add]; congr 1; funext y; simp [kIter]
theorem kIter_fix {α : Type*} (K : α → PMF α) (x : α) (hx : K x = PMF.pure x) (N : ℕ) :
    kIter K N x = PMF.pure x := by
  induction N with
  | zero => rfl
  | succ N ih => rw [kIter_succ, hx, PMF.pure_bind, ih]
theorem absorb {α : Type*} (K K' : α → PMF α) (B : Set α)
    (hB : ∀ x ∈ B, K x = PMF.pure x) (hagree : ∀ x, x ∉ B → K' x = K x) :
    ∀ (N1 N2 : ℕ) (x : α), (∀ y ∈ (kIter K N1 x).support, y ∈ B) →
      (∀ y ∈ (kIter K N1 x).support, ∀ j, kIter K' (N2 + j) y = kIter K' N2 y) →
      kIter K' (N1 + N2) x = (kIter K N1 x).bind (kIter K' N2) := by
  intro N1
  induction N1 with
  | zero => intro N2 x _ _; simp [kIter]
  | succ N1 ih =>
    intro N2 x hsupp habs
    by_cases hx : x ∈ B
    · have hfix : kIter K (N1 + 1) x = PMF.pure x := kIter_fix K x (hB x hx) _
      rw [hfix, PMF.pure_bind]
      rw [hfix] at habs
      have := habs x (by simp) (N1 + 1)
      rw [show N1 + 1 + N2 = N2 + (N1 + 1) by omega, this]
    · rw [show N1 + 1 + N2 = (N1 + N2) + 1 by omega, kIter_succ, hagree x hx, kIter_succ,
        PMF.bind_bind]
      apply pmf_bind_congr
      intro y hy
      apply ih
      · intro z hz; apply hsupp; rw [kIter_succ, PMF.mem_support_bind_iff]; exact ⟨y, hy, hz⟩
      · intro z hz; apply habs; rw [kIter_succ, PMF.mem_support_bind_iff]; exact ⟨y, hy, hz⟩
theorem run_eq_kIter {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (I : InversionOracle F) (P : Program F) (N : ℕ) (σ : Config n F) :
    run n I P N σ = kIter (step n I P) N σ := by
  induction N with
  | zero => rfl
  | succ N ih => rw [run, ih, kIter_succ']
def insBasic {F : Type*} : Instr F → Bool
  | .jeq _ _ _ => false
  | .ijle _ _ _ => false
  | .jmp _ => false
  | .halt => false
  | .haltOut _ => false
  | _ => true
def insWI {F : Type*} : Instr F → Finset ℕ
  | .iset0 d => {d}
  | .icopy d _ => {d}
  | .iinc d => {d}
  | .idec d => {d}
  | .iadd d _ _ => {d}
  | .isub d _ _ => {d}
  | _ => ∅
inductive Stmt (F : Type*) where
  | ins (i : Instr F)
  | seq (s t : Stmt F)
  | ifEq (a b : ℕ) (s t : Stmt F)
  | ifLe (a b : ℕ) (s t : Stmt F)
  | forUp (i lim : ℕ) (body : Stmt F)
  | whileF (a b fuel c : ℕ) (body : Stmt F)
  | skip
namespace Stmt
variable {F : Type*}
def size : Stmt F → ℕ
  | ins _ => 1
  | seq s t => size s + size t
  | ifEq _ _ s t => size t + size s + 2
  | ifLe _ _ s t => size t + size s + 2
  | forUp _ _ body => size body + 4
  | whileF _ _ _ _ body => size body + 6
  | skip => 0
def compile : Stmt F → ℕ → List (Instr F)
  | ins i, _ => [i]
  | seq s t, b => compile s b ++ compile t (b + size s)
  | ifEq x y s t, b =>
      [Instr.jeq x y (b + 2 + size t)] ++ compile t (b + 1) ++
        [Instr.jmp (b + 2 + size t + size s)] ++ compile s (b + 2 + size t)
  | ifLe x y s t, b =>
      [Instr.ijle x y (b + 2 + size t)] ++ compile t (b + 1) ++
        [Instr.jmp (b + 2 + size t + size s)] ++ compile s (b + 2 + size t)
  | forUp i lim body, b =>
      [Instr.iset0 i, Instr.ijle lim i (b + 4 + size body)] ++ compile body (b + 2) ++
        [Instr.iinc i, Instr.jmp (b + 1)]
  | whileF x y fuel c body, b =>
      [Instr.iset0 c, Instr.ijle fuel c (b + 6 + size body), Instr.ijle x y (b + 4),
        Instr.jmp (b + 6 + size body)] ++ compile body (b + 4) ++ [Instr.iinc c, Instr.jmp (b + 1)]
  | skip, _ => []
theorem length_compile : ∀ (s : Stmt F) (b : ℕ), (compile s b).length = size s
  | ins _, _ => rfl
  | seq s t, b => by simp [compile, size, length_compile s, length_compile t]
  | ifEq _ _ s t, b => by simp [compile, size, length_compile s, length_compile t]; omega
  | ifLe _ _ s t, b => by simp [compile, size, length_compile s, length_compile t]; omega
  | forUp _ _ body, b => by simp [compile, size, length_compile body]
  | whileF _ _ _ _ body, b => by simp [compile, size, length_compile body]
  | skip, _ => rfl
def wI : Stmt F → Finset ℕ
  | ins i => insWI i
  | seq s t => wI s ∪ wI t
  | ifEq _ _ s t => wI s ∪ wI t
  | ifLe _ _ s t => wI s ∪ wI t
  | forUp i _ body => insert i (wI body)
  | whileF _ _ _ c body => insert c (wI body)
  | skip => ∅
def WF : Stmt F → Prop
  | ins i => insBasic i = true
  | seq s t => WF s ∧ WF t
  | ifEq _ _ s t => WF s ∧ WF t
  | ifLe _ _ s t => WF s ∧ WF t
  | forUp i lim body => i ≠ lim ∧ i ∉ wI body ∧ lim ∉ wI body ∧ WF body
  | whileF _ _ fuel c body => c ≠ fuel ∧ c ∉ wI body ∧ fuel ∉ wI body ∧ WF body
  | skip => True
end Stmt
structure AS (F : Type*) where
  reg : ℕ → F
  ireg : ℕ → ℤ
  mem : ℤ → F
structure St (F : Type*) where
  reg : ℕ → F
  ireg : ℕ → ℤ
  mem : ℤ → F
  ops : ℕ
  calls : ℕ →₀ ℕ
def St.toAS {F : Type*} (s : St F) : AS F := ⟨s.reg, s.ireg, s.mem⟩
def St.ofAS {F : Type*} (a : AS F) (o : ℕ) (c : ℕ →₀ ℕ) : St F := ⟨a.reg, a.ireg, a.mem, o, c⟩
@[simp] theorem St.toAS_ofAS {F : Type*} (a : AS F) (o : ℕ) (c : ℕ →₀ ℕ) :
    (St.ofAS a o c).toAS = a := rfl
def St.addOps {F : Type*} (s : St F) (k : ℕ) : St F := { s with ops := s.ops + k }
@[simp] theorem St.toAS_addOps {F : Type*} (s : St F) (k : ℕ) : (s.addOps k).toAS = s.toAS := rfl
def toCfg {F : Type*} (n : ℕ) (pc : ℕ) (s : St F) : Config n F :=
  ⟨pc, s.reg, s.ireg, s.mem, s.ops, s.calls, .running⟩
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def basicA (I : InversionOracle F) : Instr F → AS F → PMF (AS F)
  | .const d c, s => PMF.pure { s with reg := Function.update s.reg d c }
  | .add d a b, s => PMF.pure { s with reg := Function.update s.reg d (s.reg a + s.reg b) }
  | .sub d a b, s => PMF.pure { s with reg := Function.update s.reg d (s.reg a - s.reg b) }
  | .mul d a b, s => PMF.pure { s with reg := Function.update s.reg d (s.reg a * s.reg b) }
  | .inv d a, s => PMF.pure { s with reg := Function.update s.reg d (s.reg a)⁻¹ }
  | .sample d, s => (PMF.uniformOfFintype F).map fun c => { s with reg := Function.update s.reg d c }
  | .load d i, s => PMF.pure { s with reg := Function.update s.reg d (s.mem (s.ireg i)) }
  | .store i a, s => PMF.pure { s with mem := Function.update s.mem (s.ireg i) (s.reg a) }
  | .iset0 d, s => PMF.pure { s with ireg := Function.update s.ireg d 0 }
  | .icopy d a, s => PMF.pure { s with ireg := Function.update s.ireg d (s.ireg a) }
  | .iinc d, s => PMF.pure { s with ireg := Function.update s.ireg d (s.ireg d + 1) }
  | .idec d, s => PMF.pure { s with ireg := Function.update s.ireg d (s.ireg d - 1) }
  | .iadd d a b, s => PMF.pure { s with ireg := Function.update s.ireg d (s.ireg a + s.ireg b) }
  | .isub d a b, s => PMF.pure { s with ireg := Function.update s.ireg d (s.ireg a - s.ireg b) }
  | .query r a c, s =>
      let m := (s.ireg r).toNat
      (I m (readMat m s.mem (s.ireg a))).map fun W => { s with mem := writeMat m s.mem (s.ireg c) W }
  | _, s => PMF.pure s
def opsInc : Instr F → ℕ
  | .query _ _ _ => 0
  | _ => 1
noncomputable def callsInc (i : Instr F) (s : AS F) : ℕ →₀ ℕ :=
  match i with
  | .query r _ _ => Finsupp.single (s.ireg r).toNat 1
  | _ => 0
noncomputable def basicS (I : InversionOracle F) (i : Instr F) (s : St F) : PMF (St F) :=
  (basicA I i s.toAS).map fun a => St.ofAS a (s.ops + opsInc i) (s.calls + callsInc i s.toAS)
noncomputable def loopA (f : AS F → PMF (AS F)) (i : ℕ) : ℕ → AS F → PMF (AS F)
  | 0, s => PMF.pure s
  | k + 1, s => (f s).bind fun t =>
      loopA f i k { t with ireg := Function.update t.ireg i (t.ireg i + 1) }
noncomputable def loopWA (f : AS F → PMF (AS F)) (x y c : ℕ) : ℕ → AS F → PMF (AS F)
  | 0, s => PMF.pure s
  | k + 1, s => if s.ireg x ≤ s.ireg y then (f s).bind fun t =>
      loopWA f x y c k { t with ireg := Function.update t.ireg c (t.ireg c + 1) } else PMF.pure s
noncomputable def evalA (I : InversionOracle F) : Stmt F → AS F → PMF (AS F)
  | .ins i => basicA I i
  | .seq s t => fun a => (evalA I s a).bind (evalA I t)
  | .ifEq x y s t => fun a => if a.reg x = a.reg y then evalA I s a else evalA I t a
  | .ifLe x y s t => fun a => if a.ireg x ≤ a.ireg y then evalA I s a else evalA I t a
  | .forUp i lim body => fun a =>
      loopA (evalA I body) i (a.ireg lim).toNat { a with ireg := Function.update a.ireg i 0 }
  | .whileF x y fuel c body => fun a =>
      loopWA (evalA I body) x y c (a.ireg fuel).toNat { a with ireg := Function.update a.ireg c 0 }
  | .skip => PMF.pure
noncomputable def loopS (f : St F → PMF (St F)) (i : ℕ) : ℕ → St F → PMF (St F)
  | 0, s => PMF.pure (s.addOps 1)
  | k + 1, s => (f (s.addOps 1)).bind fun t =>
      loopS f i k { t with ireg := Function.update t.ireg i (t.ireg i + 1), ops := t.ops + 2 }
noncomputable def loopW (f : St F → PMF (St F)) (x y c : ℕ) : ℕ → St F → PMF (St F)
  | 0, s => PMF.pure (s.addOps 1)
  | k + 1, s => if s.ireg x ≤ s.ireg y then (f (s.addOps 2)).bind fun t =>
      loopW f x y c k { t with ireg := Function.update t.ireg c (t.ireg c + 1), ops := t.ops + 2 }
      else PMF.pure (s.addOps 3)
noncomputable def eval (I : InversionOracle F) : Stmt F → St F → PMF (St F)
  | .ins i => basicS I i
  | .seq s t => fun a => (eval I s a).bind (eval I t)
  | .ifEq x y s t => fun a =>
      if a.reg x = a.reg y then eval I s (a.addOps 1) else (eval I t (a.addOps 1)).map (St.addOps · 1)
  | .ifLe x y s t => fun a =>
      if a.ireg x ≤ a.ireg y then eval I s (a.addOps 1)
      else (eval I t (a.addOps 1)).map (St.addOps · 1)
  | .forUp i lim body => fun a =>
      loopS (eval I body) i (a.ireg lim).toNat
        { a with ireg := Function.update a.ireg i 0, ops := a.ops + 1 }
  | .whileF x y fuel c body => fun a =>
      loopW (eval I body) x y c (a.ireg fuel).toNat
        { a with ireg := Function.update a.ireg c 0, ops := a.ops + 1 }
  | .skip => PMF.pure
end ZamirInversion581.Mult.HL
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.HL
open ZamirInversion581.Mult
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem exec_basic (n : ℕ) (I : InversionOracle F) (i : Instr F) (hi : insBasic i = true)
    (pc : ℕ) (s : St F) :
    exec n I i (toCfg n pc s) = (basicS I i s).map (toCfg n (pc + 1)) := by
  cases i <;> simp_all [insBasic, exec, basicS, basicA, toCfg, St.ofAS, St.toAS, Config.tick, opsInc,
    callsInc, PMF.map_comp, Function.comp_def, PMF.pure_map]
def cnt (s : St F) : ℕ := s.ops + s.calls.sum (fun _ c => c)
theorem cnt_addOps (s : St F) (k : ℕ) : cnt (s.addOps k) = cnt s + k := by
  simp [cnt, St.addOps]; omega
theorem sum_add_single (c : ℕ →₀ ℕ) (m : ℕ) :
    (c + Finsupp.single m 1).sum (fun _ x => x) = c.sum (fun _ x => x) + 1 := by
  rw [Finsupp.sum_add_index' (by simp) (by intros; rfl)]
  simp
theorem cnt_basicS (I : InversionOracle F) (i : Instr F) (hi : insBasic i = true) (s : St F) :
    ∀ τ ∈ (basicS I i s).support, cnt τ = cnt s + 1 := by
  intro τ hτ
  simp only [basicS, PMF.support_map, Set.mem_image] at hτ
  obtain ⟨a, -, rfl⟩ := hτ
  cases i <;> simp_all [insBasic, cnt, St.ofAS, opsInc, callsInc, sum_add_single] <;> omega
theorem cnt_loopS_ge (f : St F → PMF (St F)) (hf : ∀ x, ∀ y ∈ (f x).support, cnt x ≤ cnt y)
    (i : ℕ) : ∀ (k : ℕ) (s : St F), ∀ τ ∈ (loopS f i k s).support, cnt s + 3 * k + 1 ≤ cnt τ := by
  intro k
  induction k with
  | zero => intro s τ hτ; simp [loopS] at hτ; subst hτ; simp [cnt_addOps]
  | succ k ih =>
    intro s τ hτ
    simp only [loopS, PMF.mem_support_bind_iff] at hτ
    obtain ⟨t, ht, hτ⟩ := hτ
    have h1 := hf _ t ht
    have h2 := ih _ τ hτ
    rw [cnt_addOps] at h1
    have : cnt { t with ireg := Function.update t.ireg i (t.ireg i + 1), ops := t.ops + 2 } =
        cnt t + 2 := by simp [cnt]; omega
    omega
theorem cnt_loopW_ge (f : St F → PMF (St F)) (hf : ∀ x, ∀ y ∈ (f x).support, cnt x ≤ cnt y)
    (x y c : ℕ) : ∀ (k : ℕ) (s : St F), ∀ τ ∈ (loopW f x y c k s).support, cnt s + 1 ≤ cnt τ := by
  intro k
  induction k with
  | zero => intro s τ hτ; simp [loopW] at hτ; subst hτ; simp [cnt_addOps]
  | succ k ih =>
    intro s τ hτ
    simp only [loopW] at hτ
    split_ifs at hτ
    · simp only [PMF.mem_support_bind_iff] at hτ
      obtain ⟨t, ht, hτ⟩ := hτ
      have h1 := hf _ t ht
      have h2 := ih _ τ hτ
      rw [cnt_addOps] at h1
      have : cnt { t with ireg := Function.update t.ireg c (t.ireg c + 1), ops := t.ops + 2 } =
          cnt t + 2 := by simp [cnt]; omega
      omega
    · simp at hτ; subst hτ; simp [cnt_addOps]
theorem cnt_mono (I : InversionOracle F) : ∀ (s : Stmt F), s.WF →
    ∀ (st : St F), ∀ τ ∈ (eval I s st).support, cnt st ≤ cnt τ := by
  intro s
  induction s with
  | ins i => intro hw st τ hτ; have := cnt_basicS I i hw st τ hτ; omega
  | seq s t ihs iht =>
    intro hw st τ hτ
    simp only [eval, PMF.mem_support_bind_iff] at hτ
    obtain ⟨u, hu, hτ⟩ := hτ
    exact le_trans (ihs hw.1 _ _ hu) (iht hw.2 _ _ hτ)
  | ifEq x y s t ihs iht =>
    intro hw st τ hτ
    simp only [eval] at hτ
    split_ifs at hτ
    · have := ihs hw.1 _ _ hτ; rw [cnt_addOps] at this; omega
    · simp only [PMF.support_map, Set.mem_image] at hτ
      obtain ⟨u, hu, rfl⟩ := hτ
      have := iht hw.2 _ _ hu; rw [cnt_addOps] at this; rw [cnt_addOps]; omega
  | ifLe x y s t ihs iht =>
    intro hw st τ hτ
    simp only [eval] at hτ
    split_ifs at hτ
    · have := ihs hw.1 _ _ hτ; rw [cnt_addOps] at this; omega
    · simp only [PMF.support_map, Set.mem_image] at hτ
      obtain ⟨u, hu, rfl⟩ := hτ
      have := iht hw.2 _ _ hu; rw [cnt_addOps] at this; rw [cnt_addOps]; omega
  | forUp i lim body ih =>
    intro hw st τ hτ
    simp only [eval] at hτ
    have := cnt_loopS_ge (eval I body) (ih hw.2.2.2) i _ _ τ hτ
    have h2 : cnt { st with ireg := Function.update st.ireg i 0, ops := st.ops + 1 } = cnt st + 1 := by
      simp [cnt]; omega
    omega
  | whileF x y fuel c body ih =>
    intro hw st τ hτ
    simp only [eval] at hτ
    have := cnt_loopW_ge (eval I body) (ih hw.2.2.2) x y c _ _ τ hτ
    have h2 : cnt { st with ireg := Function.update st.ireg c 0, ops := st.ops + 1 } = cnt st + 1 := by
      simp [cnt]; omega
    omega
  | skip => intro _ st τ hτ; simp [eval] at hτ; subst hτ; exact le_rfl
theorem basicA_ireg (I : InversionOracle F) (i : Instr F) (r : ℕ) (hr : r ∉ insWI i) (a : AS F) :
    ∀ b ∈ (basicA I i a).support, b.ireg r = a.ireg r := by
  intro b hb
  cases i <;> simp_all [basicA, insWI, Function.update_of_ne] <;>
    first
    | (obtain ⟨_, _, rfl⟩ := hb; rfl)
theorem eval_ireg (I : InversionOracle F) : ∀ (s : Stmt F) (r : ℕ), r ∉ s.wI →
    ∀ (st : St F), ∀ τ ∈ (eval I s st).support, τ.ireg r = st.ireg r := by
  intro s
  induction s with
  | ins i =>
    intro r hr st τ hτ
    simp only [eval, basicS, PMF.support_map, Set.mem_image] at hτ
    obtain ⟨a, ha, rfl⟩ := hτ
    exact basicA_ireg I i r hr _ a ha
  | seq s t ihs iht =>
    intro r hr st τ hτ
    simp only [Stmt.wI, Finset.mem_union, not_or] at hr
    simp only [eval, PMF.mem_support_bind_iff] at hτ
    obtain ⟨u, hu, hτ⟩ := hτ
    rw [iht r hr.2 _ _ hτ, ihs r hr.1 _ _ hu]
  | ifEq x y s t ihs iht =>
    intro r hr st τ hτ
    simp only [Stmt.wI, Finset.mem_union, not_or] at hr
    simp only [eval] at hτ
    split_ifs at hτ
    · exact ihs r hr.1 (st.addOps 1) _ hτ
    · simp only [PMF.support_map, Set.mem_image] at hτ
      obtain ⟨u, hu, rfl⟩ := hτ
      exact iht r hr.2 (st.addOps 1) u hu
  | ifLe x y s t ihs iht =>
    intro r hr st τ hτ
    simp only [Stmt.wI, Finset.mem_union, not_or] at hr
    simp only [eval] at hτ
    split_ifs at hτ
    · exact ihs r hr.1 (st.addOps 1) _ hτ
    · simp only [PMF.support_map, Set.mem_image] at hτ
      obtain ⟨u, hu, rfl⟩ := hτ
      exact iht r hr.2 (st.addOps 1) u hu
  | forUp i lim body ih =>
    intro r hr st τ hτ
    simp only [Stmt.wI, Finset.mem_insert, not_or] at hr
    simp only [eval] at hτ
    have key : ∀ (k : ℕ) (s : St F), ∀ τ ∈ (loopS (eval I body) i k s).support,
        τ.ireg r = s.ireg r := by
      intro k
      induction k with
      | zero => intro s τ hτ; simp [loopS] at hτ; subst hτ; rfl
      | succ k ihk =>
        intro s τ hτ
        simp only [loopS, PMF.mem_support_bind_iff] at hτ
        obtain ⟨t, ht, hτ⟩ := hτ
        rw [ihk _ τ hτ]
        simp only [Function.update_of_ne hr.1]
        exact ih r hr.2 (s.addOps 1) t ht
    rw [key _ _ τ hτ]
    simp [Function.update_of_ne hr.1]
  | whileF x y fuel c body ih =>
    intro r hr st τ hτ
    simp only [Stmt.wI, Finset.mem_insert, not_or] at hr
    simp only [eval] at hτ
    have key : ∀ (k : ℕ) (s : St F), ∀ τ ∈ (loopW (eval I body) x y c k s).support,
        τ.ireg r = s.ireg r := by
      intro k
      induction k with
      | zero => intro s τ hτ; simp [loopW] at hτ; subst hτ; rfl
      | succ k ihk =>
        intro s τ hτ
        simp only [loopW] at hτ
        split_ifs at hτ
        · simp only [PMF.mem_support_bind_iff] at hτ
          obtain ⟨t, ht, hτ⟩ := hτ
          rw [ihk _ τ hτ]
          simp only [Function.update_of_ne hr.1]
          exact ih r hr.2 (s.addOps 2) t ht
        · simp at hτ; subst hτ; rfl
    rw [key _ _ τ hτ]
    simp [Function.update_of_ne hr.1]
  | skip => intro r _ st τ hτ; simp [eval] at hτ; subst hτ; rfl
theorem loopS_erase (f : St F → PMF (St F)) (g : AS F → PMF (AS F))
    (hfg : ∀ s, (f s).map St.toAS = g s.toAS) (i : ℕ) :
    ∀ (k : ℕ) (s : St F), (loopS f i k s).map St.toAS = loopA g i k s.toAS := by
  intro k
  induction k with
  | zero => intro s; simp [loopS, loopA, PMF.pure_map]
  | succ k ih =>
    intro s
    simp only [loopS, loopA, PMF.map_bind]
    rw [show g s.toAS = (f (s.addOps 1)).map St.toAS by rw [hfg]; rfl, PMF.bind_map]
    congr 1
    funext t
    simp only [Function.comp_apply]
    rw [ih]
    rfl
theorem loopW_erase (f : St F → PMF (St F)) (g : AS F → PMF (AS F))
    (hfg : ∀ s, (f s).map St.toAS = g s.toAS) (x y c : ℕ) :
    ∀ (k : ℕ) (s : St F), (loopW f x y c k s).map St.toAS = loopWA g x y c k s.toAS := by
  intro k
  induction k with
  | zero => intro s; simp [loopW, loopWA, PMF.pure_map]
  | succ k ih =>
    intro s
    simp only [loopW, loopWA]
    by_cases h : s.ireg x ≤ s.ireg y
    · have h' : s.toAS.ireg x ≤ s.toAS.ireg y := h
      rw [if_pos h, if_pos h', PMF.map_bind]
      rw [show g s.toAS = (f (s.addOps 2)).map St.toAS by rw [hfg]; rfl, PMF.bind_map]
      congr 1
      funext t
      simp only [Function.comp_apply]
      rw [ih]
      rfl
    · have h' : ¬ s.toAS.ireg x ≤ s.toAS.ireg y := h
      rw [if_neg h, if_neg h', PMF.pure_map]; rfl
theorem eval_erase (I : InversionOracle F) :
    ∀ (s : Stmt F) (st : St F), (eval I s st).map St.toAS = evalA I s st.toAS := by
  intro s
  induction s with
  | ins i =>
    intro st
    simp only [eval, evalA, basicS, PMF.map_comp]
    have : (St.toAS ∘ fun a : AS F => St.ofAS a (st.ops + opsInc i) (st.calls + callsInc i st.toAS))
        = id := by funext a; rfl
    rw [this, PMF.map_id]
  | seq s t ihs iht =>
    intro st
    simp only [eval, evalA, PMF.map_bind]
    rw [← ihs st, PMF.bind_map]
    congr 1; funext u; simp only [Function.comp_apply]; exact iht u
  | ifEq x y s t ihs iht =>
    intro st
    simp only [eval, evalA]
    by_cases h : st.reg x = st.reg y
    · have h' : st.toAS.reg x = st.toAS.reg y := h
      rw [if_pos h, if_pos h', ihs]; rfl
    · have h' : ¬ st.toAS.reg x = st.toAS.reg y := h
      rw [if_neg h, if_neg h', PMF.map_comp]
      have : (St.toAS ∘ fun x : St F => x.addOps 1) = St.toAS := by funext a; rfl
      rw [this, iht]; rfl
  | ifLe x y s t ihs iht =>
    intro st
    simp only [eval, evalA]
    by_cases h : st.ireg x ≤ st.ireg y
    · have h' : st.toAS.ireg x ≤ st.toAS.ireg y := h
      rw [if_pos h, if_pos h', ihs]; rfl
    · have h' : ¬ st.toAS.ireg x ≤ st.toAS.ireg y := h
      rw [if_neg h, if_neg h', PMF.map_comp]
      have : (St.toAS ∘ fun x : St F => x.addOps 1) = St.toAS := by funext a; rfl
      rw [this, iht]; rfl
  | forUp i lim body ih =>
    intro st
    simp only [eval, evalA]
    rw [loopS_erase (eval I body) (evalA I body) ih]
    rfl
  | whileF x y fuel c body ih =>
    intro st
    simp only [eval, evalA]
    rw [loopW_erase (eval I body) (evalA I body) ih]
    rfl
  | skip => intro st; simp [eval, evalA, PMF.pure_map]
end ZamirInversion581.Mult.HL
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.HL
open ZamirInversion581.Mult
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def Kin (n : ℕ) (I : InversionOracle F) (P : Program F) (b e : ℕ) (σ : Config n F) :
    PMF (Config n F) :=
  if b ≤ σ.pc ∧ σ.pc < e then step n I P σ else PMF.pure σ
def CodeAt (P : Program F) (b : ℕ) (code : List (Instr F)) : Prop :=
  ∀ k, k < code.length → P[b + k]? = code[k]?
theorem CodeAt.left {P : Program F} {b : ℕ} {c1 d : List (Instr F)} (h : CodeAt P b (c1 ++ d)) :
    CodeAt P b c1 := by
  intro k hk
  rw [h k (by simp; omega), List.getElem?_append_left hk]
theorem CodeAt.right {P : Program F} {b : ℕ} {c1 d : List (Instr F)} (h : CodeAt P b (c1 ++ d)) :
    CodeAt P (b + c1.length) d := by
  intro k hk
  rw [show b + c1.length + k = b + (c1.length + k) by omega, h _ (by simp; omega),
    List.getElem?_append_right (by omega)]
  simp
theorem CodeAt.get {P : Program F} {b : ℕ} {code : List (Instr F)} (h : CodeAt P b code) (k : ℕ)
    (hk : k < code.length) : P[b + k]? = code[k]? := h k hk
theorem Kin_out (n : ℕ) (I : InversionOracle F) (P : Program F) (b e : ℕ) (σ : Config n F)
    (h : ¬ (b ≤ σ.pc ∧ σ.pc < e)) : Kin n I P b e σ = PMF.pure σ := by
  simp [Kin, h]
theorem Kin_in (n : ℕ) (I : InversionOracle F) (P : Program F) (b e pc : ℕ) (s : St F)
    (h : b ≤ pc ∧ pc < e) (ins : Instr F) (hP : P[pc]? = some ins) :
    Kin n I P b e (toCfg n pc s) = exec n I ins (toCfg n pc s) := by
  simp [Kin, step, toCfg, h, hP]
theorem exec_jeq (n : ℕ) (I : InversionOracle F) (x y L pc : ℕ) (s : St F) :
    exec n I (Instr.jeq x y L) (toCfg n pc s) =
      PMF.pure (if s.reg x = s.reg y then toCfg n L (s.addOps 1) else toCfg n (pc + 1) (s.addOps 1)) := by
  simp only [exec, toCfg, Config.jumpTo, Config.tick, St.addOps]
  split_ifs with hh <;> simp [hh]
theorem exec_ijle (n : ℕ) (I : InversionOracle F) (x y L pc : ℕ) (s : St F) :
    exec n I (Instr.ijle x y L) (toCfg n pc s) =
      PMF.pure (if s.ireg x ≤ s.ireg y then toCfg n L (s.addOps 1)
        else toCfg n (pc + 1) (s.addOps 1)) := by
  simp only [exec, toCfg, Config.jumpTo, Config.tick, St.addOps]
  split_ifs with hh <;> simp [hh]
theorem exec_jmp (n : ℕ) (I : InversionOracle F) (L pc : ℕ) (s : St F) :
    exec n I (Instr.jmp L) (toCfg n pc s) = PMF.pure (toCfg n L (s.addOps 1)) := rfl
theorem kin_widen (n : ℕ) (I : InversionOracle F) (P : Program F) (b e b' e' : ℕ)
    (hsub : b ≤ b' ∧ e' ≤ e) (N1 N2 : ℕ) (x : Config n F)
    (hsupp : ∀ y ∈ (kIter (Kin n I P b' e') N1 x).support, ¬ (b' ≤ y.pc ∧ y.pc < e'))
    (habs : ∀ y ∈ (kIter (Kin n I P b' e') N1 x).support, ∀ j,
      kIter (Kin n I P b e) (N2 + j) y = kIter (Kin n I P b e) N2 y) :
    kIter (Kin n I P b e) (N1 + N2) x =
      (kIter (Kin n I P b' e') N1 x).bind (kIter (Kin n I P b e) N2) := by
  apply absorb (Kin n I P b' e') (Kin n I P b e) {y | ¬ (b' ≤ y.pc ∧ y.pc < e')}
  · intro y hy; exact Kin_out n I P b' e' y hy
  · intro y hy
    simp only [Set.mem_ofPred_eq, not_not] at hy
    simp only [Kin, hy, and_self, if_true]
    rw [if_pos ⟨by omega, by omega⟩]
  · exact hsupp
  · exact habs
theorem kin_widen0 (n : ℕ) (I : InversionOracle F) (P : Program F) (b e b' e' : ℕ)
    (hsub : b ≤ b' ∧ e' ≤ e) (N : ℕ) (x : Config n F)
    (hsupp : ∀ y ∈ (kIter (Kin n I P b' e') N x).support, ¬ (b ≤ y.pc ∧ y.pc < e)) :
    kIter (Kin n I P b e) N x = kIter (Kin n I P b' e') N x := by
  have := kin_widen n I P b e b' e' hsub N 0 x (fun y hy h => hsupp y hy ⟨by omega, by omega⟩)
    (fun y hy j => by
      rw [kIter_fix _ y (Kin_out n I P b e y (hsupp y hy)), kIter_fix _ y (Kin_out n I P b e y (hsupp y hy))])
  rw [Nat.add_zero] at this
  rw [this]
  conv_rhs => rw [← PMF.bind_pure (kIter (Kin n I P b' e') N x)]
  apply pmf_bind_congr
  intro y hy
  exact kIter_fix _ y (Kin_out n I P b e y (hsupp y hy)) 0
namespace Stmt
def nb : Stmt F → ℕ → ℕ
  | ins _, _ => 1
  | seq s t, M => nb s M + nb t M
  | ifEq _ _ s t, M => 2 + nb s M + nb t M
  | ifLe _ _ s t, M => 2 + nb s M + nb t M
  | forUp _ _ body, M => 2 + M * (nb body M + 3)
  | whileF _ _ _ _ body, M => 4 + M * (nb body M + 4)
  | skip, _ => 0
end Stmt
theorem toCfg_pc (n pc : ℕ) (s : St F) : (toCfg n pc s).pc = pc := rfl
theorem supp_map_toCfg {n e : ℕ} (μ : PMF (St F)) :
    ∀ y ∈ (μ.map (toCfg n e)).support, y.pc = e := by
  intro y hy
  simp only [PMF.support_map, Set.mem_image] at hy
  obtain ⟨_, _, rfl⟩ := hy; rfl
theorem run_then (n : ℕ) (I : InversionOracle F) (P : Program F) (b e b' m : ℕ)
    (hsub : b ≤ b' ∧ m ≤ e) (x : Config n F) (N1 : ℕ) (μ : PMF (St F))
    (h1 : kIter (Kin n I P b' m) N1 x = μ.map (toCfg n m))
    (K2 : ℕ) (ν : St F → PMF (Config n F))
    (h2 : ∀ τ ∈ μ.support, ∀ N, K2 ≤ N → kIter (Kin n I P b e) N (toCfg n m τ) = ν τ) :
    ∀ N, N1 + K2 ≤ N → kIter (Kin n I P b e) N x = μ.bind ν := by
  intro N hN
  obtain ⟨N2, rfl⟩ : ∃ N2, N = N1 + N2 := ⟨N - N1, by omega⟩
  rw [kin_widen n I P b e b' m hsub N1 N2 x]
  · rw [h1, PMF.bind_map]
    apply pmf_bind_congr
    intro τ hτ
    exact h2 τ hτ N2 (by omega)
  · intro y hy; rw [h1] at hy; rw [supp_map_toCfg μ y hy]; omega
  · intro y hy j
    rw [h1] at hy
    simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨τ, hτ, rfl⟩ := hy
    rw [h2 τ hτ (N2 + j) (by omega), h2 τ hτ N2 (by omega)]
theorem lift_sub (n : ℕ) (I : InversionOracle F) (P : Program F) (b b' e : ℕ) (hb : b ≤ b')
    (x : Config n F) (K0 : ℕ) (μ : PMF (St F))
    (hres : ∀ N, K0 ≤ N → kIter (Kin n I P b' e) N x = μ.map (toCfg n e)) :
    ∀ N, K0 ≤ N → kIter (Kin n I P b e) N x = μ.map (toCfg n e) := by
  intro N hN
  rw [kin_widen0 n I P b e b' e ⟨hb, le_rfl⟩ N x, hres N hN]
  intro y hy; rw [hres N hN] at hy; rw [supp_map_toCfg μ y hy]; omega
theorem calls_add_zero (c : ℕ →₀ ℕ) : c + 0 = c := add_zero c
theorem compile_correct (n : ℕ) (I : InversionOracle F) (P : Program F) :
    ∀ (s : Stmt F) (b : ℕ), CodeAt P b (s.compile b) → s.WF → ∀ (M : ℕ) (st : St F),
      (∀ τ ∈ (eval I s st).support, cnt τ ≤ cnt st + M) → ∀ N, s.nb M ≤ N →
      kIter (Kin n I P b (b + s.size)) N (toCfg n b st) =
        (eval I s st).map (toCfg n (b + s.size)) := by
  intro s
  induction s with
  | ins i =>
    intro b hP hw M st hM N hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp [Stmt.nb] at hN; omega⟩
    have hPi : P[b]? = some i := by
      have := hP.get 0 (by simp [Stmt.compile]); simpa [Stmt.compile] using this
    simp only [Stmt.size]
    rw [kIter_succ, Kin_in n I P b (b + 1) b st ⟨le_rfl, by omega⟩ i hPi, exec_basic n I i hw,
      PMF.bind_map, eval, ← PMF.bind_pure_comp]
    apply pmf_bind_congr
    intro τ _
    simp only [Function.comp_apply]
    exact kIter_fix _ _ (Kin_out _ _ _ _ _ _ (by simp [toCfg])) _
  | seq s t ihs iht =>
    intro b hP hw M st hM N hN
    simp only [Stmt.compile] at hP
    have hPs := hP.left
    have hPt := hP.right
    rw [Stmt.length_compile] at hPt
    simp only [Stmt.nb] at hN
    simp only [Stmt.size, eval]
    have hMs : ∀ τ ∈ (eval I s st).support, cnt τ ≤ cnt st + M := by
      intro τ hτ
      obtain ⟨ρ, hρ⟩ := (eval I t τ).support_nonempty
      have h1 := cnt_mono I t hw.2 τ ρ hρ
      have h2 := hM ρ (by simp only [eval, PMF.mem_support_bind_iff]; exact ⟨τ, hτ, hρ⟩)
      omega
    have hMt : ∀ τ ∈ (eval I s st).support, ∀ ρ ∈ (eval I t τ).support, cnt ρ ≤ cnt τ + M := by
      intro τ hτ ρ hρ
      have h1 := cnt_mono I s hw.1 st τ hτ
      have h2 := hM ρ (by simp only [eval, PMF.mem_support_bind_iff]; exact ⟨τ, hτ, hρ⟩)
      omega
    rw [PMF.map_bind]
    refine run_then n I P b _ b (b + s.size) ⟨le_rfl, by omega⟩ _ (s.nb M) _
      (ihs b hPs hw.1 M st hMs _ le_rfl) (t.nb M) _ ?_ N (by omega)
    intro τ hτ N' hN'
    rw [show b + (s.size + t.size) = b + s.size + t.size by omega]
    exact lift_sub n I P b (b + s.size) (b + s.size + t.size) (by omega) _ _ _
      (fun N'' hN'' => iht _ hPt hw.2 M τ (hMt τ hτ) N'' hN'') N' hN'
  | ifEq x y s t ihs iht =>
    intro b hP hw M st hM N hN
    simp only [Stmt.compile] at hP
    have hP1 := hP.left.left.left
    have hPt := hP.left.left.right
    have hPj := hP.left.right
    have hPs := hP.right
    simp only [List.length_append, List.length_singleton, Stmt.length_compile] at hPt hPj hPs
    simp only [Stmt.nb] at hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have hjeq : P[b]? = some (Instr.jeq x y (b + 2 + t.size)) := by
      have := hP1.get 0 (by simp); simpa using this
    have hjmp : P[b + 1 + t.size]? = some (Instr.jmp (b + 2 + t.size + s.size)) := by
      have := hPj.get 0 (by simp); rw [show b + 1 + t.size = b + (1 + t.size) by omega]; simpa using this
    simp only [Stmt.size]
    rw [kIter_succ, Kin_in n I P b _ b st ⟨le_rfl, by omega⟩ _ hjeq, exec_jeq, PMF.pure_bind]
    simp only [eval]
    by_cases h : st.reg x = st.reg y
    · rw [if_pos h, if_pos h]
      have hM' : ∀ τ ∈ (eval I s (st.addOps 1)).support, cnt τ ≤ cnt (st.addOps 1) + M := by
        intro τ hτ; have := hM τ (by simp only [eval, if_pos h]; exact hτ)
        rw [cnt_addOps]; omega
      rw [show b + (t.size + s.size + 2) = b + 2 + t.size + s.size by omega]
      exact lift_sub n I P b (b + 2 + t.size) _ (by omega) _ _ _
        (fun N'' hN'' => ihs _ (by rw [show 1 + t.size + 1 = 2 + t.size by omega] at hPs
                                   rw [show b + (2 + t.size) = b + 2 + t.size by omega] at hPs
                                   exact hPs) hw.1 M _ hM' N'' hN'') N' (by omega)
    · rw [if_neg h, if_neg h]
      have hM' : ∀ τ ∈ (eval I t (st.addOps 1)).support, cnt τ ≤ cnt (st.addOps 1) + M := by
        intro τ hτ
        have := hM (τ.addOps 1) (by
          simp only [eval, if_neg h, PMF.support_map, Set.mem_image]; exact ⟨τ, hτ, rfl⟩)
        rw [cnt_addOps] at this ⊢; omega
      rw [PMF.map_comp, ← PMF.bind_pure_comp]
      refine run_then n I P b _ (b + 1) (b + 1 + t.size) ⟨by omega, by omega⟩ _ (t.nb M) _
        (iht (b + 1) hPt hw.2 M _ hM' _ le_rfl) 1 _ ?_ N' (by omega)
      intro τ _ N'' hN''
      obtain ⟨N3, rfl⟩ : ∃ N3, N'' = N3 + 1 := ⟨N'' - 1, by omega⟩
      rw [kIter_succ, Kin_in n I P b _ _ τ ⟨by omega, by omega⟩ _ hjmp, exec_jmp, PMF.pure_bind,
        kIter_fix _ _ (Kin_out _ _ _ _ _ _ (by simp [toCfg]; omega))]
      simp only [Function.comp_apply]
      congr 2; omega
  | ifLe x y s t ihs iht =>
    intro b hP hw M st hM N hN
    simp only [Stmt.compile] at hP
    have hP1 := hP.left.left.left
    have hPt := hP.left.left.right
    have hPj := hP.left.right
    have hPs := hP.right
    simp only [List.length_append, List.length_singleton, Stmt.length_compile] at hPt hPj hPs
    simp only [Stmt.nb] at hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have hjeq : P[b]? = some (Instr.ijle x y (b + 2 + t.size)) := by
      have := hP1.get 0 (by simp); simpa using this
    have hjmp : P[b + 1 + t.size]? = some (Instr.jmp (b + 2 + t.size + s.size)) := by
      have := hPj.get 0 (by simp); rw [show b + 1 + t.size = b + (1 + t.size) by omega]; simpa using this
    simp only [Stmt.size]
    rw [kIter_succ, Kin_in n I P b _ b st ⟨le_rfl, by omega⟩ _ hjeq, exec_ijle, PMF.pure_bind]
    simp only [eval]
    by_cases h : st.ireg x ≤ st.ireg y
    · rw [if_pos h, if_pos h]
      have hM' : ∀ τ ∈ (eval I s (st.addOps 1)).support, cnt τ ≤ cnt (st.addOps 1) + M := by
        intro τ hτ; have := hM τ (by simp only [eval, if_pos h]; exact hτ)
        rw [cnt_addOps]; omega
      rw [show b + (t.size + s.size + 2) = b + 2 + t.size + s.size by omega]
      exact lift_sub n I P b (b + 2 + t.size) _ (by omega) _ _ _
        (fun N'' hN'' => ihs _ (by rw [show 1 + t.size + 1 = 2 + t.size by omega] at hPs
                                   rw [show b + (2 + t.size) = b + 2 + t.size by omega] at hPs
                                   exact hPs) hw.1 M _ hM' N'' hN'') N' (by omega)
    · rw [if_neg h, if_neg h]
      have hM' : ∀ τ ∈ (eval I t (st.addOps 1)).support, cnt τ ≤ cnt (st.addOps 1) + M := by
        intro τ hτ
        have := hM (τ.addOps 1) (by
          simp only [eval, if_neg h, PMF.support_map, Set.mem_image]; exact ⟨τ, hτ, rfl⟩)
        rw [cnt_addOps] at this ⊢; omega
      rw [PMF.map_comp, ← PMF.bind_pure_comp]
      refine run_then n I P b _ (b + 1) (b + 1 + t.size) ⟨by omega, by omega⟩ _ (t.nb M) _
        (iht (b + 1) hPt hw.2 M _ hM' _ le_rfl) 1 _ ?_ N' (by omega)
      intro τ _ N'' hN''
      obtain ⟨N3, rfl⟩ : ∃ N3, N'' = N3 + 1 := ⟨N'' - 1, by omega⟩
      rw [kIter_succ, Kin_in n I P b _ _ τ ⟨by omega, by omega⟩ _ hjmp, exec_jmp, PMF.pure_bind,
        kIter_fix _ _ (Kin_out _ _ _ _ _ _ (by simp [toCfg]; omega))]
      simp only [Function.comp_apply]
      congr 2; omega
  | forUp i lim body ih =>
    intro b hP hw M st hM N hN
    obtain ⟨hil, hib, hlb, hwb⟩ := hw
    simp only [Stmt.compile] at hP
    have hP0 := hP.left.left
    have hPb := hP.left.right
    have hPe := hP.right
    simp only [List.length_append, List.length_cons, List.length_nil, Stmt.length_compile] at hPb hPe
    rw [show b + (0 + 1 + 1) = b + 2 by omega] at hPb
    rw [show b + (0 + 1 + 1 + body.size) = b + 2 + body.size by omega] at hPe
    have hiset : P[b]? = some (Instr.iset0 i) := by
      have := hP0.get 0 (by simp); simpa using this
    have hijle : P[b + 1]? = some (Instr.ijle lim i (b + 4 + body.size)) := by
      have := hP0.get 1 (by simp); simpa using this
    have hiinc : P[b + 2 + body.size]? = some (Instr.iinc i) := by
      have := hPe.get 0 (by simp); simpa using this
    have hjmp : P[b + 2 + body.size + 1]? = some (Instr.jmp (b + 1)) := by
      have := hPe.get 1 (by simp); simpa using this
    simp only [Stmt.size]
    set L := st.ireg lim with hLdef
    have head : ∀ (j : ℕ) (s0 : St F), s0.ireg lim = L → s0.ireg i = ((L.toNat - j : ℕ) : ℤ) →
        j ≤ L.toNat → (∀ τ ∈ (loopS (eval I body) i j s0).support, cnt τ ≤ cnt s0 + M) →
        ∀ N, j * (body.nb M + 3) + 1 ≤ N →
        kIter (Kin n I P b (b + (body.size + 4))) N (toCfg n (b + 1) s0) =
          (loopS (eval I body) i j s0).map (toCfg n (b + (body.size + 4))) := by
      intro j
      induction j with
      | zero =>
        intro s0 hl hi _ _ N hN
        obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
        have hle : s0.ireg lim ≤ s0.ireg i := by rw [hl, hi]; simp
        rw [kIter_succ, Kin_in n I P b _ (b + 1) s0 ⟨by omega, by omega⟩ _ hijle, exec_ijle,
          PMF.pure_bind, if_pos hle, kIter_fix _ _ (Kin_out _ _ _ _ _ _ (by simp [toCfg]; omega))]
        simp only [loopS, PMF.pure_map]
        congr 2; omega
      | succ j ihj =>
        intro s0 hl hi hj hM0 N hN
        set Q := j * (body.nb M + 3) with hQ
        have hQ' : (j + 1) * (body.nb M + 3) = Q + (body.nb M + 3) := by rw [hQ]; ring
        obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
        have hnle : ¬ s0.ireg lim ≤ s0.ireg i := by rw [hl, hi]; omega
        rw [kIter_succ, Kin_in n I P b _ (b + 1) s0 ⟨by omega, by omega⟩ _ hijle, exec_ijle,
          PMF.pure_bind, if_neg hnle]
        rw [show b + 1 + 1 = b + 2 by omega]
        have hMb : ∀ τ ∈ (eval I body (s0.addOps 1)).support, cnt τ ≤ cnt (s0.addOps 1) + M := by
          intro τ hτ
          obtain ⟨ρ, hρ⟩ := (loopS (eval I body) i j
            { τ with ireg := Function.update τ.ireg i (τ.ireg i + 1), ops := τ.ops + 2 }).support_nonempty
          have h1 := cnt_loopS_ge (eval I body) (cnt_mono I body hwb) i j _ ρ hρ
          have h2 := hM0 ρ (by simp only [loopS, PMF.mem_support_bind_iff]; exact ⟨τ, hτ, hρ⟩)
          have h3 : cnt { τ with ireg := Function.update τ.ireg i (τ.ireg i + 1), ops := τ.ops + 2 } =
              cnt τ + 2 := by simp [cnt]; omega
          rw [cnt_addOps]; omega
        simp only [loopS]
        rw [PMF.map_bind]
        refine run_then n I P b _ (b + 2) (b + 2 + body.size) ⟨by omega, by omega⟩ _ (body.nb M) _
          (ih (b + 2) hPb hwb M _ hMb _ le_rfl) (2 + (Q + 1)) _ ?_ N' (by omega)
        intro τ hτ N'' hN''
        obtain ⟨N3, rfl⟩ : ∃ N3, N'' = N3 + 1 + 1 := ⟨N'' - 2, by omega⟩
        rw [kIter_succ, Kin_in n I P b _ _ τ ⟨by omega, by omega⟩ _ hiinc, exec_basic n I _ rfl]
        simp only [basicS, basicA, opsInc, callsInc, St.toAS, PMF.pure_map, PMF.pure_bind]
        rw [kIter_succ, Kin_in n I P b _ _ _ ⟨by omega, by omega⟩ _ hjmp, exec_jmp, PMF.pure_bind]
        have hcfg : (St.addOps (St.ofAS ⟨τ.reg, Function.update τ.ireg i (τ.ireg i + 1), τ.mem⟩
            (τ.ops + 1) (τ.calls + 0)) 1) =
            { τ with ireg := Function.update τ.ireg i (τ.ireg i + 1), ops := τ.ops + 2 } := by
          simp [St.addOps, St.ofAS]
        rw [hcfg]
        have hτl : τ.ireg lim = s0.ireg lim := eval_ireg I body lim hlb (s0.addOps 1) τ hτ
        have hτi : τ.ireg i = s0.ireg i := eval_ireg I body i hib (s0.addOps 1) τ hτ
        apply ihj
        · simp [Function.update_of_ne (Ne.symm hil), hτl, hl]
        · simp only [Function.update_self]; rw [hτi, hi]; omega
        · omega
        · intro ρ hρ
          have h2 := hM0 ρ (by simp only [loopS, PMF.mem_support_bind_iff]; exact ⟨τ, hτ, hρ⟩)
          have h4 := cnt_mono I body hwb _ τ hτ
          have h3 : cnt { τ with ireg := Function.update τ.ireg i (τ.ireg i + 1), ops := τ.ops + 2 } =
              cnt τ + 2 := by simp [cnt]; omega
          rw [cnt_addOps] at h4; omega
        · omega
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp [Stmt.nb] at hN; omega⟩
    rw [kIter_succ, Kin_in n I P b _ b st ⟨le_rfl, by omega⟩ _ hiset, exec_basic n I _ rfl]
    simp only [basicS, basicA, opsInc, callsInc, St.toAS, PMF.pure_map, PMF.pure_bind]
    have hcfg : St.ofAS ⟨st.reg, Function.update st.ireg i 0, st.mem⟩ (st.ops + 1) (st.calls + 0) =
        { st with ireg := Function.update st.ireg i 0, ops := st.ops + 1 } := by
      simp [St.ofAS]
    rw [hcfg]
    simp only [eval]
    have hM0 : ∀ τ ∈ (loopS (eval I body) i L.toNat
        { st with ireg := Function.update st.ireg i 0, ops := st.ops + 1 }).support,
        cnt τ ≤ cnt { st with ireg := Function.update st.ireg i 0, ops := st.ops + 1 } + M := by
      intro τ hτ
      have := hM τ (by simp only [eval]; exact hτ)
      have h3 : cnt { st with ireg := Function.update st.ireg i 0, ops := st.ops + 1 } = cnt st + 1 := by
        simp [cnt]; omega
      omega
    have hLM : L.toNat ≤ M := by
      obtain ⟨ρ, hρ⟩ := (loopS (eval I body) i L.toNat
        { st with ireg := Function.update st.ireg i 0, ops := st.ops + 1 }).support_nonempty
      have h1 := cnt_loopS_ge (eval I body) (cnt_mono I body hwb) i _ _ ρ hρ
      have h2 := hM0 ρ hρ
      omega
    simp only [Stmt.nb] at hN
    have hmul : L.toNat * (body.nb M + 3) ≤ M * (body.nb M + 3) := Nat.mul_le_mul_right _ hLM
    apply head L.toNat _ (by simp [Function.update_of_ne (Ne.symm hil), hLdef]) (by simp) le_rfl hM0
    omega
  | whileF x y fuel c body ih =>
    intro b hP hw M st hM N hN
    obtain ⟨hcf, hcb, hfb, hwb⟩ := hw
    simp only [Stmt.compile] at hP
    have hP0 := hP.left.left
    have hPb := hP.left.right
    have hPe := hP.right
    simp only [List.length_append, List.length_cons, List.length_nil, Stmt.length_compile] at hPb hPe
    rw [show b + (0 + 1 + 1 + 1 + 1) = b + 4 by omega] at hPb
    rw [show b + (0 + 1 + 1 + 1 + 1 + body.size) = b + 4 + body.size by omega] at hPe
    have hiset : P[b]? = some (Instr.iset0 c) := by
      have := hP0.get 0 (by simp); simpa using this
    have hijf : P[b + 1]? = some (Instr.ijle fuel c (b + 6 + body.size)) := by
      have := hP0.get 1 (by simp); simpa using this
    have hijc : P[b + 2]? = some (Instr.ijle x y (b + 4)) := by
      have := hP0.get 2 (by simp); simpa using this
    have hjex : P[b + 3]? = some (Instr.jmp (b + 6 + body.size)) := by
      have := hP0.get 3 (by simp); simpa using this
    have hiinc : P[b + 4 + body.size]? = some (Instr.iinc c) := by
      have := hPe.get 0 (by simp); simpa using this
    have hjmp : P[b + 4 + body.size + 1]? = some (Instr.jmp (b + 1)) := by
      have := hPe.get 1 (by simp); simpa using this
    simp only [Stmt.size]
    set L := st.ireg fuel with hLdef
    have a12 : ∀ u : St F, (u.addOps 1).addOps 1 = u.addOps 2 := fun u => by simp [St.addOps]
    have a23 : ∀ u : St F, (u.addOps 2).addOps 1 = u.addOps 3 := fun u => by simp [St.addOps]
    have head : ∀ (j : ℕ) (s0 : St F) (M' : ℕ), M' ≤ M → s0.ireg fuel = L →
        s0.ireg c = ((L.toNat - j : ℕ) : ℤ) → j ≤ L.toNat →
        (∀ τ ∈ (loopW (eval I body) x y c j s0).support, cnt τ ≤ cnt s0 + M') →
        ∀ N, M' * (body.nb M + 4) + 3 ≤ N →
        kIter (Kin n I P b (b + (body.size + 6))) N (toCfg n (b + 1) s0) =
          (loopW (eval I body) x y c j s0).map (toCfg n (b + (body.size + 6))) := by
      intro j
      induction j with
      | zero =>
        intro s0 M' _ hl hi _ _ N hN
        obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
        have hle : s0.ireg fuel ≤ s0.ireg c := by rw [hl, hi]; simp
        rw [kIter_succ, Kin_in n I P b _ (b + 1) s0 ⟨by omega, by omega⟩ _ hijf, exec_ijle,
          PMF.pure_bind, if_pos hle, kIter_fix _ _ (Kin_out _ _ _ _ _ _ (by simp [toCfg]; omega))]
        simp only [loopW, PMF.pure_map]
        congr 2; omega
      | succ j ihj =>
        intro s0 M' hM'M hl hi hj hM0 N hN
        have hnle : ¬ s0.ireg fuel ≤ s0.ireg c := by rw [hl, hi]; omega
        obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
        rw [kIter_succ, Kin_in n I P b _ (b + 1) s0 ⟨by omega, by omega⟩ _ hijf, exec_ijle,
          PMF.pure_bind, if_neg hnle]
        rw [show b + 1 + 1 = b + 2 by omega]
        obtain ⟨N'', rfl⟩ : ∃ N'', N' = N'' + 1 := ⟨N' - 1, by omega⟩
        rw [kIter_succ, Kin_in n I P b _ (b + 2) _ ⟨by omega, by omega⟩ _ hijc, exec_ijle, PMF.pure_bind]
        by_cases hxy : s0.ireg x ≤ s0.ireg y
        · rw [if_pos (show (s0.addOps 1).ireg x ≤ (s0.addOps 1).ireg y from hxy), a12]
          have hM5 : 5 ≤ M' := by
            obtain ⟨ρ, hρ⟩ := (loopW (eval I body) x y c (j + 1) s0).support_nonempty
            have h2 := hM0 ρ hρ
            simp only [loopW, if_pos hxy, PMF.mem_support_bind_iff] at hρ
            obtain ⟨τ, hτ, hρ⟩ := hρ
            have h1 := cnt_loopW_ge (eval I body) (cnt_mono I body hwb) x y c j _ ρ hρ
            have h3 := cnt_mono I body hwb _ τ hτ
            have h4 : cnt { τ with ireg := Function.update τ.ireg c (τ.ireg c + 1), ops := τ.ops + 2 } =
                cnt τ + 2 := by simp [cnt]; omega
            have h5 : cnt (s0.addOps 2) = cnt s0 + 2 := cnt_addOps _ _
            omega
          have hMb : ∀ τ ∈ (eval I body (s0.addOps 2)).support, cnt τ ≤ cnt (s0.addOps 2) + M := by
            intro τ hτ
            obtain ⟨ρ, hρ⟩ := (loopW (eval I body) x y c j
              { τ with ireg := Function.update τ.ireg c (τ.ireg c + 1), ops := τ.ops + 2 }).support_nonempty
            have h1 := cnt_loopW_ge (eval I body) (cnt_mono I body hwb) x y c j _ ρ hρ
            have h2 := hM0 ρ (by simp only [loopW, if_pos hxy, PMF.mem_support_bind_iff]; exact ⟨τ, hτ, hρ⟩)
            have h3 : cnt { τ with ireg := Function.update τ.ireg c (τ.ireg c + 1), ops := τ.ops + 2 } =
                cnt τ + 2 := by simp [cnt]; omega
            rw [cnt_addOps]; omega
          simp only [loopW, if_pos hxy]
          rw [PMF.map_bind]
          set Q := (M' - 4) * (body.nb M + 4) with hQ
          have hQ' : M' * (body.nb M + 4) = Q + 4 * (body.nb M + 4) := by
            rw [hQ, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          refine run_then n I P b _ (b + 4) (b + 4 + body.size) ⟨by omega, by omega⟩ _ (body.nb M) _
            (ih (b + 4) hPb hwb M _ hMb _ le_rfl) (2 + (Q + 3)) _ ?_ N'' (by omega)
          intro τ hτ N3 hN3
          obtain ⟨N4, rfl⟩ : ∃ N4, N3 = N4 + 1 + 1 := ⟨N3 - 2, by omega⟩
          rw [kIter_succ, Kin_in n I P b _ _ τ ⟨by omega, by omega⟩ _ hiinc, exec_basic n I _ rfl]
          simp only [basicS, basicA, opsInc, callsInc, St.toAS, PMF.pure_map, PMF.pure_bind]
          rw [kIter_succ, Kin_in n I P b _ _ _ ⟨by omega, by omega⟩ _ hjmp, exec_jmp, PMF.pure_bind]
          have hcfg : (St.addOps (St.ofAS ⟨τ.reg, Function.update τ.ireg c (τ.ireg c + 1), τ.mem⟩
              (τ.ops + 1) (τ.calls + 0)) 1) =
              { τ with ireg := Function.update τ.ireg c (τ.ireg c + 1), ops := τ.ops + 2 } := by
            simp [St.addOps, St.ofAS]
          rw [hcfg]
          have hτl : τ.ireg fuel = s0.ireg fuel := eval_ireg I body fuel hfb (s0.addOps 2) τ hτ
          have hτi : τ.ireg c = s0.ireg c := eval_ireg I body c hcb (s0.addOps 2) τ hτ
          apply ihj _ (M' - 4) (by omega)
          · simp [Function.update_of_ne (Ne.symm hcf), hτl, hl]
          · simp only [Function.update_self]; rw [hτi, hi]; omega
          · omega
          · intro ρ hρ
            have h2 := hM0 ρ (by simp only [loopW, if_pos hxy, PMF.mem_support_bind_iff]; exact ⟨τ, hτ, hρ⟩)
            have h4 := cnt_mono I body hwb _ τ hτ
            have h3 : cnt { τ with ireg := Function.update τ.ireg c (τ.ireg c + 1), ops := τ.ops + 2 } =
                cnt τ + 2 := by simp [cnt]; omega
            rw [cnt_addOps] at h4; omega
          · omega
        · rw [if_neg (show ¬ (s0.addOps 1).ireg x ≤ (s0.addOps 1).ireg y from hxy), a12]
          obtain ⟨N3, rfl⟩ : ∃ N3, N'' = N3 + 1 := ⟨N'' - 1, by omega⟩
          rw [kIter_succ, Kin_in n I P b _ (b + 2 + 1) _ ⟨by omega, by omega⟩ _
            (by rw [show b + 2 + 1 = b + 3 by omega]; exact hjex), exec_jmp, PMF.pure_bind,
            kIter_fix _ _ (Kin_out _ _ _ _ _ _ (by simp [toCfg]; omega))]
          simp only [loopW, if_neg hxy, PMF.pure_map, a23]
          congr 2; omega
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp [Stmt.nb] at hN; omega⟩
    rw [kIter_succ, Kin_in n I P b _ b st ⟨le_rfl, by omega⟩ _ hiset, exec_basic n I _ rfl]
    simp only [basicS, basicA, opsInc, callsInc, St.toAS, PMF.pure_map, PMF.pure_bind]
    have hcfg : St.ofAS ⟨st.reg, Function.update st.ireg c 0, st.mem⟩ (st.ops + 1) (st.calls + 0) =
        { st with ireg := Function.update st.ireg c 0, ops := st.ops + 1 } := by
      simp [St.ofAS]
    rw [hcfg]
    simp only [eval]
    have h3 : cnt { st with ireg := Function.update st.ireg c 0, ops := st.ops + 1 } = cnt st + 1 := by
      simp [cnt]; omega
    have hM1 : 1 ≤ M := by
      obtain ⟨ρ, hρ⟩ := (loopW (eval I body) x y c L.toNat
        { st with ireg := Function.update st.ireg c 0, ops := st.ops + 1 }).support_nonempty
      have h1 := cnt_loopW_ge (eval I body) (cnt_mono I body hwb) x y c _ _ ρ hρ
      have h2 := hM ρ (by simp only [eval]; exact hρ)
      omega
    simp only [Stmt.nb] at hN
    have hmul : (M - 1) * (body.nb M + 4) ≤ M * (body.nb M + 4) := Nat.mul_le_mul_right _ (by omega)
    apply head L.toNat _ (M - 1) (by omega) (by simp [Function.update_of_ne (Ne.symm hcf), hLdef])
      (by simp) le_rfl
    · intro τ hτ
      have := hM τ (by simp only [eval]; exact hτ)
      omega
    · omega
  | skip =>
    intro b _ _ M st _ N _
    simp only [Stmt.size, eval, Nat.add_zero, PMF.pure_map]
    exact kIter_fix _ _ (Kin_out _ _ _ _ _ _ (by simp [toCfg])) _
end ZamirInversion581.Mult.HL
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.HL
open ZamirInversion581.Mult
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def tt (T : ℕ → ℝ) (s : St F) : ℝ :=
  (s.ops : ℝ) + s.calls.sum (fun m c => (c : ℝ) * T m)
namespace Stmt
noncomputable def tub (T : ℕ → ℝ) (env : ℕ → ℕ) : Stmt F → ℝ
  | ins (.query r _ _) => T (env r)
  | ins _ => 1
  | seq s t => tub T env s + tub T env t
  | ifEq _ _ s t => 2 + max (tub T env s) (tub T env t)
  | ifLe _ _ s t => 2 + max (tub T env s) (tub T env t)
  | forUp _ lim body => 2 + (env lim : ℝ) * (tub T env body + 3)
  | whileF _ _ fuel _ body => 4 + (env fuel : ℝ) * max (tub T env body + 4) 0
  | skip => 0
def OkC (C : Finset ℕ) : Stmt F → Prop
  | ins i => (∀ r ∈ insWI i, r ∉ C) ∧ (∀ r a c, i = Instr.query r a c → r ∈ C)
  | seq s t => OkC C s ∧ OkC C t
  | ifEq _ _ s t => OkC C s ∧ OkC C t
  | ifLe _ _ s t => OkC C s ∧ OkC C t
  | forUp i lim body => lim ∈ C ∧ i ∉ C ∧ OkC C body
  | whileF _ _ fuel c body => fuel ∈ C ∧ c ∉ C ∧ OkC C body
  | skip => True
theorem OkC_wI {C : Finset ℕ} : ∀ (s : Stmt F), s.OkC C → ∀ r ∈ C, r ∉ s.wI
  | ins i, h, r, hr => fun h' => h.1 r h' hr
  | seq s t, h, r, hr => by
      simp only [wI, Finset.mem_union, not_or]; exact ⟨OkC_wI s h.1 r hr, OkC_wI t h.2 r hr⟩
  | ifEq _ _ s t, h, r, hr => by
      simp only [wI, Finset.mem_union, not_or]; exact ⟨OkC_wI s h.1 r hr, OkC_wI t h.2 r hr⟩
  | ifLe _ _ s t, h, r, hr => by
      simp only [wI, Finset.mem_union, not_or]; exact ⟨OkC_wI s h.1 r hr, OkC_wI t h.2 r hr⟩
  | forUp i _ body, h, r, hr => by
      simp only [wI, Finset.mem_insert, not_or]
      exact ⟨fun e => h.2.1 (e ▸ hr), OkC_wI body h.2.2 r hr⟩
  | whileF _ _ _ c body, h, r, hr => by
      simp only [wI, Finset.mem_insert, not_or]
      exact ⟨fun e => h.2.1 (e ▸ hr), OkC_wI body h.2.2 r hr⟩
  | skip, _, _, _ => by simp [wI]
end Stmt
theorem tt_addOps (T : ℕ → ℝ) (s : St F) (k : ℕ) : tt T (s.addOps k) = tt T s + k := by
  simp [tt, St.addOps]; ring
theorem tt_upd (T : ℕ → ℝ) (t : St F) (i : ℕ) (v : ℤ) :
    tt T { t with ireg := Function.update t.ireg i v, ops := t.ops + 2 } = tt T t + 2 := by
  simp [tt]; ring
theorem tt_basicS (I : InversionOracle F) (T : ℕ → ℝ) (i : Instr F) (hi : insBasic i = true)
    (st : St F) : ∀ τ ∈ (basicS I i st).support,
      tt T τ = tt T st + (match i with | .query r _ _ => T (st.ireg r).toNat | _ => 1) := by
  intro τ hτ
  simp only [basicS, PMF.support_map, Set.mem_image] at hτ
  obtain ⟨a, -, rfl⟩ := hτ
  cases i <;> simp_all [tt, St.ofAS, opsInc, callsInc, St.toAS] <;> try ring
  case query r a c =>
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]
    simp [Finsupp.sum_single_index]; ring
theorem cost_le (I : InversionOracle F) (T : ℕ → ℝ) (env : ℕ → ℕ) (C : Finset ℕ) :
    ∀ (s : Stmt F), s.WF → s.OkC C → ∀ (st : St F), (∀ r ∈ C, st.ireg r = env r) →
      ∀ τ ∈ (eval I s st).support, tt T τ ≤ tt T st + s.tub T env := by
  intro s
  induction s with
  | ins i =>
    intro hw hok st hC τ hτ
    rw [tt_basicS I T i hw st τ hτ]
    cases i <;> simp only [Stmt.tub] <;> try exact le_rfl
    case query r a c =>
      have hr := hok.2 r a c rfl
      rw [hC r hr]; simp
  | seq s t ihs iht =>
    intro hw hok st hC τ hτ
    simp only [eval, PMF.mem_support_bind_iff] at hτ
    obtain ⟨u, hu, hτ⟩ := hτ
    have hCu : ∀ r ∈ C, u.ireg r = env r := fun r hr => by
      rw [eval_ireg I s r (Stmt.OkC_wI s hok.1 r hr) st u hu, hC r hr]
    have h1 := ihs hw.1 hok.1 st hC u hu
    have h2 := iht hw.2 hok.2 u hCu τ hτ
    simp only [Stmt.tub]; linarith
  | ifEq x y s t ihs iht =>
    intro hw hok st hC τ hτ
    simp only [eval] at hτ
    simp only [Stmt.tub]
    split_ifs at hτ
    · have := ihs hw.1 hok.1 (st.addOps 1) hC τ hτ
      rw [tt_addOps] at this
      have := le_max_left (s.tub T env) (t.tub T env); push_cast at *; linarith
    · simp only [PMF.support_map, Set.mem_image] at hτ
      obtain ⟨u, hu, rfl⟩ := hτ
      have := iht hw.2 hok.2 (st.addOps 1) hC u hu
      rw [tt_addOps] at this; rw [tt_addOps]
      have := le_max_right (s.tub T env) (t.tub T env); push_cast at *; linarith
  | ifLe x y s t ihs iht =>
    intro hw hok st hC τ hτ
    simp only [eval] at hτ
    simp only [Stmt.tub]
    split_ifs at hτ
    · have := ihs hw.1 hok.1 (st.addOps 1) hC τ hτ
      rw [tt_addOps] at this
      have := le_max_left (s.tub T env) (t.tub T env); push_cast at *; linarith
    · simp only [PMF.support_map, Set.mem_image] at hτ
      obtain ⟨u, hu, rfl⟩ := hτ
      have := iht hw.2 hok.2 (st.addOps 1) hC u hu
      rw [tt_addOps] at this; rw [tt_addOps]
      have := le_max_right (s.tub T env) (t.tub T env); push_cast at *; linarith
  | forUp i lim body ih =>
    intro hw hok st hC τ hτ
    obtain ⟨hil, hib, hlb, hwb⟩ := hw
    obtain ⟨hlC, hiC, hokb⟩ := hok
    simp only [eval] at hτ
    have key : ∀ (k : ℕ) (s' : St F), (∀ r ∈ C, s'.ireg r = env r) →
        ∀ τ ∈ (loopS (eval I body) i k s').support,
          tt T τ ≤ tt T s' + 1 + k * (body.tub T env + 3) := by
      intro k
      induction k with
      | zero => intro s' _ τ hτ; simp [loopS] at hτ; subst hτ; rw [tt_addOps]; simp
      | succ k ihk =>
        intro s' hC' τ hτ
        simp only [loopS, PMF.mem_support_bind_iff] at hτ
        obtain ⟨t, ht, hτ⟩ := hτ
        have h1 := ih hwb hokb (s'.addOps 1) hC' t ht
        rw [tt_addOps] at h1
        have hCt : ∀ r ∈ C, (Function.update t.ireg i (t.ireg i + 1)) r = env r := by
          intro r hr
          have hri : r ≠ i := fun e => hiC (e ▸ hr)
          simp only [Function.update_of_ne hri]
          rw [eval_ireg I body r (Stmt.OkC_wI body hokb r hr) _ t ht]; exact hC' r hr
        have h2 := ihk _ hCt τ hτ
        rw [tt_upd] at h2
        push_cast at *; nlinarith
    have hC0 : ∀ r ∈ C, ({ st with ireg := Function.update st.ireg i 0, ops := st.ops + 1 } : St F).ireg r
        = env r := by
      intro r hr
      have hri : r ≠ i := fun e => hiC (e ▸ hr)
      simp only [Function.update_of_ne hri]; exact hC r hr
    have h := key _ _ hC0 τ hτ
    have ht0 : tt T ({ st with ireg := Function.update st.ireg i 0, ops := st.ops + 1 } : St F) =
        tt T st + 1 := by simp [tt]; ring
    rw [ht0, hC lim hlC] at h
    simp only [Int.toNat_natCast] at h
    simp only [Stmt.tub]; linarith
  | whileF x y fuel c body ih =>
    intro hw hok st hC τ hτ
    obtain ⟨hcf, hcb, hfb, hwb⟩ := hw
    obtain ⟨hfC, hcC, hokb⟩ := hok
    simp only [eval] at hτ
    have key : ∀ (k : ℕ) (s' : St F), (∀ r ∈ C, s'.ireg r = env r) →
        ∀ τ ∈ (loopW (eval I body) x y c k s').support,
          tt T τ ≤ tt T s' + 3 + k * (max (body.tub T env + 4) 0) := by
      intro k
      induction k with
      | zero => intro s' _ τ hτ; simp [loopW] at hτ; subst hτ; rw [tt_addOps]; push_cast; linarith
      | succ k ihk =>
        intro s' hC' τ hτ
        simp only [loopW] at hτ
        split_ifs at hτ
        · simp only [PMF.mem_support_bind_iff] at hτ
          obtain ⟨t, ht, hτ⟩ := hτ
          have h1 := ih hwb hokb (s'.addOps 2) hC' t ht
          rw [tt_addOps] at h1
          have hCt : ∀ r ∈ C, (Function.update t.ireg c (t.ireg c + 1)) r = env r := by
            intro r hr
            have hri : r ≠ c := fun e => hcC (e ▸ hr)
            simp only [Function.update_of_ne hri]
            rw [eval_ireg I body r (Stmt.OkC_wI body hokb r hr) _ t ht]; exact hC' r hr
          have h2 := ihk _ hCt τ hτ
          rw [tt_upd] at h2
          have hm := le_max_left (body.tub T env + 4) 0
          have hm0 := le_max_right (body.tub T env + 4) 0
          push_cast at *; nlinarith
        · simp at hτ; subst hτ; rw [tt_addOps]
          have hm0 := le_max_right (body.tub T env + 4) 0
          push_cast; nlinarith
    have hC0 : ∀ r ∈ C, ({ st with ireg := Function.update st.ireg c 0, ops := st.ops + 1 } : St F).ireg r
        = env r := by
      intro r hr
      have hri : r ≠ c := fun e => hcC (e ▸ hr)
      simp only [Function.update_of_ne hri]; exact hC r hr
    have h := key _ _ hC0 τ hτ
    have ht0 : tt T ({ st with ireg := Function.update st.ireg c 0, ops := st.ops + 1 } : St F) =
        tt T st + 1 := by simp [tt]; ring
    rw [ht0, hC fuel hfC] at h
    simp only [Int.toNat_natCast] at h
    simp only [Stmt.tub]
    linarith
  | skip => intro _ _ st _ τ hτ; simp [eval] at hτ; subst hτ; simp [Stmt.tub]
theorem tt_one (s : St F) : tt (fun _ => (1 : ℝ)) s = (cnt s : ℝ) := by
  simp [tt, cnt, Finsupp.sum]
def mkProg (s : Stmt F) (out : ℕ) : Program F := s.compile 0 ++ [Instr.haltOut out]
def cfgSt {n : ℕ} (σ : Config n F) : St F := ⟨σ.reg, σ.ireg, σ.mem, σ.ops, σ.calls⟩
def haltC (n e out : ℕ) (τ : St F) : Config n F :=
  ⟨e, τ.reg, τ.ireg, τ.mem, τ.ops + 1, τ.calls, .done (some (readMat n τ.mem (τ.ireg out)))⟩
theorem map_inj_apply {α β : Type*} (q : PMF α) (h : α → β) (hh : Function.Injective h) (x : α) :
    (q.map h) (h x) = q x := by
  rw [PMF.map_apply]
  rw [tsum_eq_single x]
  · simp
  · intro b hb; rw [if_neg]; intro e; exact hb (hh e).symm
theorem top_run (n : ℕ) (I : InversionOracle F) (s : Stmt F) (out : ℕ) (hwf : s.WF)
    (C : Finset ℕ) (env : ℕ → ℕ) (hok : s.OkC C) (σ0 : Config n F) (hpc : σ0.pc = 0)
    (hst : σ0.status = .running) (henv : ∀ r ∈ C, σ0.ireg r = env r) :
    run n I (mkProg s out) (s.nb ⌈s.tub (fun _ => 1) env⌉₊ + 1) σ0 =
      (eval I s (cfgSt σ0)).map (haltC n s.size out) := by
  have hσ : σ0 = toCfg n 0 (cfgSt σ0) := by
    cases σ0; simp_all [toCfg, cfgSt]
  set M := ⌈s.tub (fun _ => (1 : ℝ)) env⌉₊
  set P := mkProg s out
  have hcode : CodeAt P 0 (s.compile 0) := by
    intro k hk; simp only [P, mkProg, Nat.zero_add]; rw [List.getElem?_append_left hk]
  have hhalt : P[s.size]? = some (Instr.haltOut out) := by
    simp only [P, mkProg]; rw [List.getElem?_append_right (by rw [Stmt.length_compile])]
    simp [Stmt.length_compile]
  have hC0 : ∀ r ∈ C, (cfgSt σ0).ireg r = env r := henv
  have hM : ∀ τ ∈ (eval I s (cfgSt σ0)).support, cnt τ ≤ cnt (cfgSt σ0) + M := by
    intro τ hτ
    have h := cost_le I (fun _ => 1) env C s hwf hok (cfgSt σ0) hC0 τ hτ
    rw [tt_one, tt_one] at h
    have h2 := Nat.le_ceil (s.tub (fun _ => (1 : ℝ)) env)
    have : (cnt τ : ℝ) ≤ (cnt (cfgSt σ0) : ℝ) + (M : ℝ) := by linarith
    exact_mod_cast this
  rw [run_eq_kIter]
  rw [absorb (Kin n I P 0 s.size) (step n I P) {y | ¬ (0 ≤ y.pc ∧ y.pc < s.size)}
    (fun y hy => Kin_out n I P 0 _ y hy)
    (fun y hy => by simp only [Set.mem_ofPred_eq, not_not] at hy; simp [Kin, hy]) (s.nb M) 1 σ0]
  · rw [hσ]
    have := compile_correct n I P s 0 hcode hwf M (cfgSt σ0) hM (s.nb M) le_rfl
    simp only [Nat.zero_add] at this
    rw [this, PMF.bind_map, ← PMF.bind_pure_comp]
    · apply pmf_bind_congr
      intro τ _
      simp only [Function.comp_apply, kIter_succ]
      show (step n I P (toCfg n s.size τ)).bind PMF.pure = _
      rw [PMF.bind_pure]
      simp only [step, toCfg, hhalt]
      rfl
  · rw [hσ]
    have := compile_correct n I P s 0 hcode hwf M (cfgSt σ0) hM (s.nb M) le_rfl
    simp only [Nat.zero_add] at this
    rw [this]; intro y hy; show ¬ (0 ≤ y.pc ∧ y.pc < s.size); rw [supp_map_toCfg _ y hy]; simp
  · rw [hσ]
    have := compile_correct n I P s 0 hcode hwf M (cfgSt σ0) hM (s.nb M) le_rfl
    simp only [Nat.zero_add] at this
    rw [this]; intro y hy j
    simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨τ, _, rfl⟩ := hy
    have h1 : step n I P (toCfg n s.size τ) = PMF.pure (haltC n s.size out τ) := by
      simp only [step, toCfg, hhalt]; rfl
    have h2 : step n I P (haltC n s.size out τ) = PMF.pure (haltC n s.size out τ) := rfl
    rw [show 1 + j = j + 1 by omega, kIter_succ, h1, PMF.pure_bind, kIter_fix _ _ h2,
      kIter_succ, h1, PMF.pure_bind, kIter_fix _ _ h2]
theorem top_run' (n : ℕ) (I : InversionOracle F) (s : Stmt F) (out : ℕ) (hwf : s.WF)
    (σ0 : Config n F) (hpc : σ0.pc = 0)
    (hst : σ0.status = .running) (Bn : ℕ)
    (hB : ∀ τ ∈ (eval I s (cfgSt σ0)).support, cnt τ ≤ cnt (cfgSt σ0) + Bn) :
    run n I (mkProg s out) (s.nb Bn + 1) σ0 =
      (eval I s (cfgSt σ0)).map (haltC n s.size out) := by
  have hσ : σ0 = toCfg n 0 (cfgSt σ0) := by
    cases σ0; simp_all [toCfg, cfgSt]
  set M := Bn
  set P := mkProg s out
  have hcode : CodeAt P 0 (s.compile 0) := by
    intro k hk; simp only [P, mkProg, Nat.zero_add]; rw [List.getElem?_append_left hk]
  have hhalt : P[s.size]? = some (Instr.haltOut out) := by
    simp only [P, mkProg]; rw [List.getElem?_append_right (by rw [Stmt.length_compile])]
    simp [Stmt.length_compile]
  have hM := hB
  rw [run_eq_kIter]
  rw [absorb (Kin n I P 0 s.size) (step n I P) {y | ¬ (0 ≤ y.pc ∧ y.pc < s.size)}
    (fun y hy => Kin_out n I P 0 _ y hy)
    (fun y hy => by simp only [Set.mem_ofPred_eq, not_not] at hy; simp [Kin, hy]) (s.nb M) 1 σ0]
  · rw [hσ]
    have := compile_correct n I P s 0 hcode hwf M (cfgSt σ0) hM (s.nb M) le_rfl
    simp only [Nat.zero_add] at this
    rw [this, PMF.bind_map, ← PMF.bind_pure_comp]
    · apply pmf_bind_congr
      intro τ _
      simp only [Function.comp_apply, kIter_succ]
      show (step n I P (toCfg n s.size τ)).bind PMF.pure = _
      rw [PMF.bind_pure]
      simp only [step, toCfg, hhalt]
      rfl
  · rw [hσ]
    have := compile_correct n I P s 0 hcode hwf M (cfgSt σ0) hM (s.nb M) le_rfl
    simp only [Nat.zero_add] at this
    rw [this]; intro y hy; show ¬ (0 ≤ y.pc ∧ y.pc < s.size); rw [supp_map_toCfg _ y hy]; simp
  · rw [hσ]
    have := compile_correct n I P s 0 hcode hwf M (cfgSt σ0) hM (s.nb M) le_rfl
    simp only [Nat.zero_add] at this
    rw [this]; intro y hy j
    simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨τ, _, rfl⟩ := hy
    have h1 : step n I P (toCfg n s.size τ) = PMF.pure (haltC n s.size out τ) := by
      simp only [step, toCfg, hhalt]; rfl
    have h2 : step n I P (haltC n s.size out τ) = PMF.pure (haltC n s.size out τ) := rfl
    rw [show 1 + j = j + 1 by omega, kIter_succ, h1, PMF.pure_bind, kIter_fix _ _ h2,
      kIter_succ, h1, PMF.pure_bind, kIter_fix _ _ h2]
theorem top (n : ℕ) (I : InversionOracle F) (s : Stmt F) (out : ℕ) (hwf : s.WF)
    (C : Finset ℕ) (env : ℕ → ℕ) (hok : s.OkC C) (σ0 : Config n F) (hpc : σ0.pc = 0)
    (hst : σ0.status = .running) (henv : ∀ r ∈ C, σ0.ireg r = env r) :
    (∀ T : ℕ → NNReal, AllRunsHaltWithin n I (mkProg s out) σ0 (s.nb ⌈s.tub (fun _ => 1) env⌉₊ + 1) T
      (totalTime T σ0 + s.tub (fun m => (T m : ℝ)) env + 1)) ∧
    ∀ x, outputProb n I (mkProg s out) σ0 (s.nb ⌈s.tub (fun _ => 1) env⌉₊ + 1) x =
      ((evalA I s (cfgSt σ0).toAS).map (fun a => readMat n a.mem (a.ireg out)) x).toReal := by
  have hrun := top_run n I s out hwf C env hok σ0 hpc hst henv
  constructor
  · intro T σ hσ
    rw [hrun] at hσ
    simp only [PMF.support_map, Set.mem_image] at hσ
    obtain ⟨τ, hτ, rfl⟩ := hσ
    refine ⟨by simp [haltC], ?_⟩
    have h := cost_le I (fun m => (T m : ℝ)) env C s hwf hok (cfgSt σ0) henv τ hτ
    have e1 : totalTime T (haltC n s.size out τ) = tt (fun m => (T m : ℝ)) τ + 1 := by
      simp [totalTime, haltC, tt]; ring
    have e2 : totalTime T σ0 = tt (fun m => (T m : ℝ)) (cfgSt σ0) := by simp [totalTime, tt, cfgSt]
    rw [e1, e2]; linarith
  · intro x
    unfold outputProb
    rw [hrun, PMF.map_comp, ← eval_erase I s (cfgSt σ0), PMF.map_comp]
    have : (Config.status ∘ haltC n s.size out) =
        (fun o => Status.done (n := n) (F := F) (some o)) ∘
          ((fun a : AS F => readMat n a.mem (a.ireg out)) ∘ St.toAS) := by
      funext τ; rfl
    rw [this, ← PMF.map_comp, map_inj_apply]
    intro a b h; cases h; rfl
end ZamirInversion581.Mult.HL
namespace ZamirInversion581.Mult.HL
open ZamirInversion581.Mult
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem top' (n : ℕ) (I : InversionOracle F) (s : Stmt F) (out : ℕ) (hwf : s.WF)
    (σ0 : Config n F) (hpc : σ0.pc = 0) (hst : σ0.status = .running) (Bn : ℕ)
    (hB : ∀ τ ∈ (eval I s (cfgSt σ0)).support, cnt τ ≤ cnt (cfgSt σ0) + Bn)
    (Bt : (ℕ → NNReal) → ℝ)
    (hBt : ∀ T : ℕ → NNReal, ∀ τ ∈ (eval I s (cfgSt σ0)).support,
      tt (fun m => (T m : ℝ)) τ ≤ tt (fun m => (T m : ℝ)) (cfgSt σ0) + Bt T) :
    (∀ T : ℕ → NNReal, AllRunsHaltWithin n I (mkProg s out) σ0 (s.nb Bn + 1) T
      (totalTime T σ0 + Bt T + 1)) ∧
    ∀ x, outputProb n I (mkProg s out) σ0 (s.nb Bn + 1) x =
      ((evalA I s (cfgSt σ0).toAS).map (fun a => readMat n a.mem (a.ireg out)) x).toReal := by
  have hrun := top_run' n I s out hwf σ0 hpc hst Bn hB
  constructor
  · intro T σ hσ
    rw [hrun] at hσ
    simp only [PMF.support_map, Set.mem_image] at hσ
    obtain ⟨τ, hτ, rfl⟩ := hσ
    refine ⟨by simp [haltC], ?_⟩
    have h := hBt T τ hτ
    have e1 : totalTime T (haltC n s.size out τ) = tt (fun m => (T m : ℝ)) τ + 1 := by
      simp [totalTime, haltC, tt]; ring
    have e2 : totalTime T σ0 = tt (fun m => (T m : ℝ)) (cfgSt σ0) := by simp [totalTime, tt, cfgSt]
    rw [e1, e2]; linarith
  · intro x
    unfold outputProb
    rw [hrun, PMF.map_comp, ← eval_erase I s (cfgSt σ0), PMF.map_comp]
    have : (Config.status ∘ haltC n s.size out) =
        (fun o => Status.done (n := n) (F := F) (some o)) ∘
          ((fun a : AS F => readMat n a.mem (a.ireg out)) ∘ St.toAS) := by
      funext τ; rfl
    rw [this, ← PMF.map_comp, map_inj_apply]
    intro a b h; cases h; rfl
end ZamirInversion581.Mult.HL
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
variable {F : Type*}
def rd (a b : ℕ) (mem : ℤ → F) (base : ℤ) : Matrix (Fin a) (Fin b) F :=
  fun i j => mem (base + (b : ℤ) * (i : ℤ) + (j : ℤ))
open Classical in
noncomputable def wr (a b : ℕ) (mem : ℤ → F) (base : ℤ) (M : Matrix (Fin a) (Fin b) F) : ℤ → F :=
  fun x => if h : ∃ p : Fin a × Fin b, base + (b : ℤ) * (p.1 : ℤ) + (p.2 : ℤ) = x then
    M (Classical.choose h).1 (Classical.choose h).2 else mem x
def Disj (x : ℤ) (lx : ℕ) (y : ℤ) (ly : ℕ) : Prop := x + lx ≤ y ∨ y + ly ≤ x
theorem addr_inj {a b : ℕ} (base : ℤ) (p q : Fin a × Fin b)
    (h : base + (b : ℤ) * (p.1 : ℤ) + (p.2 : ℤ) = base + (b : ℤ) * (q.1 : ℤ) + (q.2 : ℤ)) : p = q := by
  have hp := p.2.isLt
  have hq := q.2.isLt
  have h' : b * (p.1 : ℕ) + (p.2 : ℕ) = b * (q.1 : ℕ) + (q.2 : ℕ) := by exact_mod_cast (by linarith : _)
  have h1 : (p.1 : ℕ) = q.1 := by
    have e1 := Nat.div_add_mod' (b * (p.1 : ℕ) + (p.2 : ℕ)) b
    have d1 : (b * (p.1 : ℕ) + (p.2 : ℕ)) / b = p.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hp, zero_add]
    have d2 : (b * (q.1 : ℕ) + (q.2 : ℕ)) / b = q.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hq, zero_add]
    rw [← d1, ← d2, h']
  have h2 : (p.2 : ℕ) = q.2 := by rw [h1] at h'; omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)
theorem addr_range {a b : ℕ} (base : ℤ) (i : Fin a) (j : Fin b) :
    base ≤ base + (b : ℤ) * (i : ℤ) + (j : ℤ) ∧ base + (b : ℤ) * (i : ℤ) + (j : ℤ) < base + (a : ℤ) * b := by
  have hi : (i : ℤ) + 1 ≤ a := by exact_mod_cast i.isLt
  have hj : (j : ℤ) < b := by exact_mod_cast j.isLt
  have hi0 : (0 : ℤ) ≤ i := by positivity
  have hj0 : (0 : ℤ) ≤ j := by positivity
  have hb0 : (0 : ℤ) ≤ b := by positivity
  constructor
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left hi hb0]
theorem wr_addr (a b : ℕ) (mem : ℤ → F) (base : ℤ) (M : Matrix (Fin a) (Fin b) F) (i : Fin a)
    (j : Fin b) : wr a b mem base M (base + (b : ℤ) * (i : ℤ) + (j : ℤ)) = M i j := by
  classical
  have hex : ∃ p : Fin a × Fin b, base + (b : ℤ) * (p.1 : ℤ) + (p.2 : ℤ) =
      base + (b : ℤ) * (i : ℤ) + (j : ℤ) := ⟨(i, j), rfl⟩
  simp only [wr, dif_pos hex]
  have := addr_inj base _ (i, j) (Classical.choose_spec hex)
  rw [this]
theorem wr_out (a b : ℕ) (mem : ℤ → F) (base : ℤ) (M : Matrix (Fin a) (Fin b) F) (x : ℤ)
    (hx : x < base ∨ base + (a : ℤ) * b ≤ x) : wr a b mem base M x = mem x := by
  classical
  have : ¬ ∃ p : Fin a × Fin b, base + (b : ℤ) * (p.1 : ℤ) + (p.2 : ℤ) = x := by
    rintro ⟨p, rfl⟩
    have := addr_range base p.1 p.2
    omega
  simp only [wr, dif_neg this]
theorem rd_wr_same (a b : ℕ) (mem : ℤ → F) (base : ℤ) (M : Matrix (Fin a) (Fin b) F) :
    rd a b (wr a b mem base M) base = M := by
  funext i j; exact wr_addr a b mem base M i j
theorem rd_wr_disj (a b a' b' : ℕ) (mem : ℤ → F) (base base' : ℤ) (M : Matrix (Fin a) (Fin b) F)
    (h : Disj base' (a' * b') base (a * b)) :
    rd a' b' (wr a b mem base M) base' = rd a' b' mem base' := by
  funext i j
  simp only [rd]
  apply wr_out
  have := addr_range base' i j
  simp only [Disj] at h
  push_cast at h
  omega
theorem rd_congr (a b : ℕ) (mem mem' : ℤ → F) (base : ℤ)
    (h : ∀ x, base ≤ x → x < base + (a : ℤ) * b → mem x = mem' x) : rd a b mem base = rd a b mem' base := by
  funext i j
  simp only [rd]
  have := addr_range base i j
  exact h _ this.1 this.2
theorem readMat_eq (m : ℕ) (mem : ℤ → F) (base : ℤ) : readMat m mem base = rd m m mem base := rfl
theorem writeMat_eq (m : ℕ) (mem : ℤ → F) (base : ℤ) (W : Matrix (Fin m) (Fin m) F) :
    writeMat m mem base W = wr m m mem base W := by
  classical
  funext x
  simp only [writeMat]
  by_cases hex : ∃ p : Fin m × Fin m, base + (m : ℤ) * (p.1 : ℤ) + (p.2 : ℤ) = x
  · obtain ⟨p, rfl⟩ := hex
    rw [wr_addr]
    have hmem : p ∈ ((List.finRange m).flatMap fun i => (List.finRange m).map fun j => (i, j)) := by
      simp
    cases hf : ((List.finRange m).flatMap fun i => (List.finRange m).map fun j => (i, j)).find?
        (fun q : Fin m × Fin m => decide (base + (m : ℤ) * (q.1 : ℤ) + (q.2 : ℤ) =
          base + (m : ℤ) * (p.1 : ℤ) + (p.2 : ℤ))) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simp) (hf p hmem)
    | some q =>
      have := List.find?_some hf
      simp only [decide_eq_true_eq] at this
      have := addr_inj base q p this
      subst this; rfl
  · rw [wr, dif_neg hex]
    cases hf : ((List.finRange m).flatMap fun i => (List.finRange m).map fun j => (i, j)).find?
        (fun q : Fin m × Fin m => decide (base + (m : ℤ) * (q.1 : ℤ) + (q.2 : ℤ) = x)) with
    | none => rfl
    | some q =>
      have := List.find?_some hf
      simp only [decide_eq_true_eq] at this
      exact absurd ⟨q, this⟩ hex
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def unifM (a b : ℕ) : PMF (Matrix (Fin a) (Fin b) F) := PMF.uniformOfFintype _
noncomputable def freiv {m : ℕ} (B C Q : Matrix (Fin m) (Fin m) F) : ℕ → PMF Bool
  | 0 => PMF.pure true
  | k + 1 => (PMF.uniformOfFintype (Fin m → F)).bind fun w =>
      (freiv B C Q k).map fun b => decide (B *ᵥ (C *ᵥ w) = Q *ᵥ w) && b
noncomputable def freivId {m : ℕ} (B C : Matrix (Fin m) (Fin m) F) : ℕ → PMF Bool
  | 0 => PMF.pure true
  | k + 1 => (PMF.uniformOfFintype (Fin m → F)).bind fun w =>
      (freivId B C k).map fun b => decide (B *ᵥ (C *ᵥ w) = w) && b
noncomputable def woodZ {m r : ℕ} (J : Matrix (Fin m) (Fin m) F) (U : Matrix (Fin m) (Fin r) F)
    (Vt : Matrix (Fin r) (Fin m) F) : Matrix (Fin m) (Fin m) F :=
  J + (J * U) * (1 - Vt * (J * U))⁻¹ * (Vt * J)
noncomputable def ampTrial (I : InversionOracle F) (m r d : ℕ) (X : Matrix (Fin m) (Fin m) F) :
    PMF (Option (Matrix (Fin m) (Fin m) F)) :=
  (unifM m r).bind fun U => (unifM r m).bind fun Vt => (I m (X + U * Vt)).bind fun J =>
    (freivId X (woodZ J U Vt) d).map fun ok => if ok then some (woodZ J U Vt) else none
noncomputable def ampIter (I : InversionOracle F) (m r d : ℕ) (X : Matrix (Fin m) (Fin m) F) :
    ℕ → Option (Matrix (Fin m) (Fin m) F) → PMF (Option (Matrix (Fin m) (Fin m) F))
  | 0, o => PMF.pure o
  | k + 1, o => (if o.isSome then PMF.pure o else ampTrial I m r d X).bind (ampIter I m r d X k)
noncomputable def ampOut (I : InversionOracle F) (m s r d : ℕ) (X : Matrix (Fin m) (Fin m) F) :
    PMF (Matrix (Fin m) (Fin m) F) :=
  (ampIter I m r d X s none).map fun o => o.getD 0
noncomputable def ampOracle (I : InversionOracle F) (s r d : ℕ) : InversionOracle F :=
  fun m X => ampOut I m s r d X
noncomputable def schurTrial (J : InversionOracle F) (n : ℕ) (B C : Matrix (Fin n) (Fin n) F) :
    PMF (Matrix (Fin n) (Fin n) F) :=
  (unifM n n).bind fun R => (J n R).bind fun D => (J n (1 - R)).bind fun D' =>
  (unifM n n).bind fun A => (unifM n n).bind fun A' =>
  (J (2 * n) (blockMat A B C D)).bind fun G => (J n (upperLeft G)).bind fun Hi =>
  (J (2 * n) (blockMat A' B C D')).bind fun G' => (J n (upperLeft G')).map fun Hi' =>
    A + A' - Hi - Hi'
noncomputable def pairTrial (J : InversionOracle F) (n dO : ℕ) (B C : Matrix (Fin n) (Fin n) F) :
    PMF (Option (Matrix (Fin n) (Fin n) F)) :=
  (schurTrial J n B C).bind fun Q => (freiv B C Q dO).map fun ok => if ok then some Q else none
noncomputable def pairIter (J : InversionOracle F) (n dO : ℕ) (B C : Matrix (Fin n) (Fin n) F) :
    ℕ → Option (Matrix (Fin n) (Fin n) F) → PMF (Option (Matrix (Fin n) (Fin n) F))
  | 0, o => PMF.pure o
  | k + 1, o => (if o.isSome then PMF.pure o else pairTrial J n dO B C).bind (pairIter J n dO B C k)
noncomputable def pairProc (J : InversionOracle F) (n L dO : ℕ) (B C : Matrix (Fin n) (Fin n) F) :
    PMF (Matrix (Fin n) (Fin n) F) :=
  (pairIter J n dO B C L none).map fun o => o.getD 0
noncomputable def attempt (J : InversionOracle F) (n L dO dF : ℕ) (X Y : Matrix (Fin n) (Fin n) F) :
    PMF (Option (Matrix (Fin n) (Fin n) F)) :=
  (unifM n n).bind fun U => (unifM n n).bind fun V =>
  (pairProc J n L dO (X + U) (Y + V)).bind fun Q1 => (pairProc J n L dO (X + U) V).bind fun Q2 =>
  (pairProc J n L dO U (Y + V)).bind fun Q3 => (pairProc J n L dO U V).bind fun Q4 =>
    (freiv X Y (Q1 - Q2 - Q3 + Q4) dF).map fun ok => if ok then some (Q1 - Q2 - Q3 + Q4) else none
noncomputable def topIter (J : InversionOracle F) (n L dO dF : ℕ) (X Y : Matrix (Fin n) (Fin n) F) :
    ℕ → Option (Matrix (Fin n) (Fin n) F) → PMF (Option (Matrix (Fin n) (Fin n) F))
  | 0, o => PMF.pure o
  | k + 1, o => (if o.isSome then PMF.pure o else attempt J n L dO dF X Y).bind (topIter J n L dO dF X Y k)
noncomputable def topDist (J : InversionOracle F) (n L dO dF A : ℕ) (X Y : Matrix (Fin n) (Fin n) F) :
    PMF (Matrix (Fin n) (Fin n) F) :=
  (topIter J n L dO dF X Y A none).map fun o => o.getD 0
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
abbrev rZero : ℕ := 10
abbrev rN : ℕ := 11
abbrev rN2 : ℕ := 12
abbrev rS : ℕ := 13
abbrev rR : ℕ := 14
abbrev rD : ℕ := 15
abbrev rL : ℕ := 16
abbrev rDO : ℕ := 17
abbrev rA : ℕ := 18
abbrev rDF : ℕ := 19
abbrev rZ : ℕ := 20
abbrev rOne : ℕ := 21
abbrev rNN : ℕ := 22
abbrev rB (k : ℕ) : ℕ := 30 + k
abbrev gU : ℕ := 1
abbrev gVt : ℕ := 2
abbrev gY : ℕ := 3
abbrev gJ : ℕ := 4
abbrev gJU : ℕ := 5
abbrev gVJ : ℕ := 6
abbrev gW : ℕ := 7
abbrev gWi : ℕ := 8
abbrev gT1 : ℕ := 9
abbrev gZc : ℕ := 10
abbrev gG1 : ℕ := 11
abbrev gAO : ℕ := 38
abbrev gG2 : ℕ := 39
abbrev gw : ℕ := 12
abbrev gv1 : ℕ := 13
abbrev gv2 : ℕ := 14
abbrev gv3 : ℕ := 15
abbrev gR : ℕ := 16
abbrev gD : ℕ := 17
abbrev gT : ℕ := 18
abbrev gD' : ℕ := 19
abbrev gA : ℕ := 20
abbrev gA' : ℕ := 21
abbrev gM : ℕ := 22
abbrev gG : ℕ := 23
abbrev gH : ℕ := 24
abbrev gHi : ℕ := 25
abbrev gHi' : ℕ := 26
abbrev gCand : ℕ := 27
abbrev gQ1 : ℕ := 28
abbrev gQ2 : ℕ := 29
abbrev gQ3 : ℕ := 30
abbrev gQ4 : ℕ := 31
abbrev gU' : ℕ := 32
abbrev gV' : ℕ := 33
abbrev gP1 : ℕ := 34
abbrev gP2 : ℕ := 35
abbrev gRes : ℕ := 36
abbrev gOut : ℕ := 37
def ampRegions : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 38, 39]
def chkRegions : List ℕ := [12, 13, 14, 15]
structure Lay where
  n : ℕ
  s : ℕ
  r : ℕ
  d : ℕ
  L : ℕ
  dO : ℕ
  A : ℕ
  dF : ℕ
def Lay.Z (ly : Lay) : ℕ := (2 * ly.n + ly.r) ^ 2
def constRegs : Finset ℕ := Finset.Icc 10 22 ∪ Finset.Ico 30 70
def Lay.env (ly : Lay) (x : ℕ) : ℕ :=
  if 30 ≤ x ∧ x < 70 then (x - 30) * ly.Z
  else if x = rZero then 0 else if x = rN then ly.n else if x = rN2 then 2 * ly.n
  else if x = rS then ly.s else if x = rR then ly.r else if x = rD then ly.d
  else if x = rL then ly.L else if x = rDO then ly.dO else if x = rA then ly.A
  else if x = rDF then ly.dF else if x = rZ then ly.Z else if x = rOne then 1
  else if x = rNN then ly.n * ly.n else 0
variable {F : Type*}
def LayOK (ly : Lay) (st : AS F) : Prop := ∀ x ∈ constRegs, st.ireg x = (ly.env x : ℤ)
def TZ [Zero F] (lo hi : ℕ) (st : AS F) : Prop := ∀ x, lo ≤ x → x < hi → st.ireg x = 0 ∧ st.reg x = 0
def RZ [Zero F] (ly : Lay) (k : ℕ) (st : AS F) : Prop :=
  ∀ x : ℤ, (k : ℤ) * ly.Z ≤ x → x < ((k : ℤ) + 1) * ly.Z → st.mem x = 0
def Outside (ly : Lay) (b : ℤ) (len : ℕ) (ks : List ℕ) : Prop :=
  ∀ k ∈ ks, Disj b len ((k : ℤ) * ly.Z) ly.Z
theorem LayOK.get {ly : Lay} {st : AS F} (h : LayOK ly st) (x : ℕ) (hx : x ∈ constRegs) :
    st.ireg x = (ly.env x : ℤ) := h x hx
@[simp] theorem env_rZero (ly : Lay) : ly.env rZero = 0 := by simp [Lay.env, rZero, rN, rN2, rS, rR, rD, rL, rDO, rA, rDF, rZ, rOne, rNN]
@[simp] theorem env_rN (ly : Lay) : ly.env rN = ly.n := by simp [Lay.env, rZero, rN, rN2, rS, rR, rD, rL, rDO, rA, rDF, rZ, rOne, rNN]
@[simp] theorem env_rN2 (ly : Lay) : ly.env rN2 = 2 * ly.n := by simp [Lay.env, rZero, rN, rN2, rS, rR, rD, rL, rDO, rA, rDF, rZ, rOne, rNN]
@[simp] theorem env_rS (ly : Lay) : ly.env rS = ly.s := by simp [Lay.env, rZero, rN, rN2, rS, rR, rD, rL, rDO, rA, rDF, rZ, rOne, rNN]
@[simp] theorem env_rR (ly : Lay) : ly.env rR = ly.r := by simp [Lay.env, rZero, rN, rN2, rS, rR, rD, rL, rDO, rA, rDF, rZ, rOne, rNN]
@[simp] theorem env_rD (ly : Lay) : ly.env rD = ly.d := by simp [Lay.env, rZero, rN, rN2, rS, rR, rD, rL, rDO, rA, rDF, rZ, rOne, rNN]
@[simp] theorem env_rL (ly : Lay) : ly.env rL = ly.L := by simp [Lay.env, rZero, rN, rN2, rS, rR, rD, rL, rDO, rA, rDF, rZ, rOne, rNN]
@[simp] theorem env_rDO (ly : Lay) : ly.env rDO = ly.dO := by simp [Lay.env, rZero, rN, rN2, rS, rR, rD, rL, rDO, rA, rDF, rZ, rOne, rNN]
@[simp] theorem env_rA (ly : Lay) : ly.env rA = ly.A := by simp [Lay.env, rZero, rN, rN2, rS, rR, rD, rL, rDO, rA, rDF, rZ, rOne, rNN]
@[simp] theorem env_rDF (ly : Lay) : ly.env rDF = ly.dF := by simp [Lay.env, rZero, rN, rN2, rS, rR, rD, rL, rDO, rA, rDF, rZ, rOne, rNN]
@[simp] theorem env_rZ (ly : Lay) : ly.env rZ = ly.Z := by simp [Lay.env, rZero, rN, rN2, rS, rR, rD, rL, rDO, rA, rDF, rZ, rOne, rNN]
@[simp] theorem env_rOne (ly : Lay) : ly.env rOne = 1 := by simp [Lay.env, rZero, rN, rN2, rS, rR, rD, rL, rDO, rA, rDF, rZ, rOne, rNN]
@[simp] theorem env_rNN (ly : Lay) : ly.env rNN = ly.n * ly.n := by simp [Lay.env, rZero, rN, rN2, rS, rR, rD, rL, rDO, rA, rDF, rZ, rOne, rNN]
@[simp] theorem env_rB (ly : Lay) (k : ℕ) (hk : k < 40) : ly.env (rB k) = k * ly.Z := by
  unfold Lay.env; rw [if_pos (by unfold rB; omega)]; congr 1; unfold rB; omega
theorem mem_constRegs_rB (k : ℕ) (hk : k < 40) : rB k ∈ constRegs := by
  simp [constRegs, rB]; omega
end ZamirInversion581.Mult.ZI
end


