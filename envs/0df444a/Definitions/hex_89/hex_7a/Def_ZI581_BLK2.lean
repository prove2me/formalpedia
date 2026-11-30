-- Prove2me | Definitions.hex_89.hex_7a.Def_ZI581_BLK2
-- name    : ZI581_BLK2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T06:31:42.952385+00:00
-- url     : https://prove2.me/theorems/897a0880-197b-5d7f-9fe7-dfb0cfd27a58
-- title:
--   Zamir reduction library: BLK2
-- statement:
--   Library chunk: verified machine blocks for matrix equality tests, uniform sampling of matrices, block-matrix assembly and the elementary matrix operations (zero, copy, add, subtract, $1-M$, upper-left block).
-- source:
--   Or Zamir, Worst-Case to Average-Case Reductions for Basic Linear Algebra (STOC 2027 submission #581), Section 2 (Proposition 2.1, Lemmas 2.2-2.5, Theorem 1.1)

import Definitions.hex_f7.hex_af.Def_ZI581_BLK1

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def eqBody : Stmt F :=
  .seq (.ins (.iadd 105 103 101)) <| .seq (.ins (.load 100 105)) <|
  .seq (.ins (.iadd 105 104 101)) <| .seq (.ins (.load 101 105)) <|
  .seq (.ifEq 100 101 .skip (.ins (.iset0 106))) <|
  .seq (.ins (.iset0 105)) <| .seq (.ins (.const 100 0)) (.ins (.const 101 0))
def eqRow (rb : ℕ) : Stmt F :=
  .seq (.ins (.iset0 101)) <| .seq (.ins (.iadd 103 103 rb)) (.ins (.iadd 104 104 rb))
def eqProg (ra rb s1 s2 rf : ℕ) : Stmt F :=
  .seq (.ins (.iinc 106)) <| .seq (.ins (.icopy 103 s1)) <| .seq (.ins (.icopy 104 s2)) <|
  .seq (.forUp 100 ra (.seq (.forUp 101 rb eqBody) (eqRow rb))) <|
  .seq (.ins (.icopy rf 106)) <| .seq (.ins (.iset0 106)) <| .seq (.ins (.iset0 100)) <|
  .seq (.ins (.iset0 103)) (.ins (.iset0 104))
theorem eqBody_eval (I : InversionOracle F) (s : AS F) (h0 : s.reg 100 = 0) (h1 : s.reg 101 = 0)
    (h5 : s.ireg 105 = 0) :
    evalA I eqBody s = PMF.pure { s with ireg := (if s.mem (s.ireg 103 + s.ireg 101) =
      s.mem (s.ireg 104 + s.ireg 101) then s.ireg else Function.update s.ireg 106 0) } := by
  simp only [eqBody, evalA_seq, evalA_ins, basicA, PMF.pure_bind, evalA_ifEq, Function.update_apply,
    ↓reduceIte, Nat.reduceEqDiff]
  by_cases he : s.mem (s.ireg 103 + s.ireg 101) = s.mem (s.ireg 104 + s.ireg 101)
  · simp only [if_pos he, evalA_skip, PMF.pure_bind, evalA_seq, evalA_ins, basicA]
    congr 1
    apply AS_ext
    · funext x; simp only [Function.update_apply]; split_ifs with ha hb
      · subst ha; exact h1.symm
      · subst hb; exact h0.symm
      · rfl
    · funext x; simp only [Function.update_apply]; split_ifs with ha
      · subst ha; exact h5.symm
      · rfl
    · rfl
  · simp only [if_neg he, PMF.pure_bind, evalA_seq, evalA_ins, basicA]
    congr 1
    apply AS_ext
    · funext x; simp only [Function.update_apply]; split_ifs with ha hb
      · subst ha; exact h1.symm
      · subst hb; exact h0.symm
      · rfl
    · funext x; simp only [Function.update_apply]; split_ifs with ha hb <;> first | omega | rfl |
        (subst_vars; exact h5.symm)
    · rfl
def eqR (r0 : ℕ → ℤ) (b1 b2 B : ℤ) (i j : ℕ) (f : ℤ) : ℕ → ℤ :=
  fun r => if r = 100 then (i : ℤ) else if r = 101 then (j : ℤ) else if r = 103 then b1 + B * i
    else if r = 104 then b2 + B * i else if r = 106 then f else r0 r
section
variable (r0 : ℕ → ℤ) (b1 b2 B : ℤ) (i j : ℕ) (f : ℤ)
@[simp] theorem eqR_100 : eqR r0 b1 b2 B i j f 100 = i := by simp [eqR]
@[simp] theorem eqR_101 : eqR r0 b1 b2 B i j f 101 = j := by simp [eqR]
@[simp] theorem eqR_102 : eqR r0 b1 b2 B i j f 102 = r0 102 := by simp [eqR]
@[simp] theorem eqR_103 : eqR r0 b1 b2 B i j f 103 = b1 + B * i := by simp [eqR]
@[simp] theorem eqR_104 : eqR r0 b1 b2 B i j f 104 = b2 + B * i := by simp [eqR]
@[simp] theorem eqR_105 : eqR r0 b1 b2 B i j f 105 = r0 105 := by simp [eqR]
@[simp] theorem eqR_106 : eqR r0 b1 b2 B i j f 106 = f := by simp [eqR]
theorem eqR_out (x : ℕ) (h : x < 100 ∨ 107 ≤ x) : eqR r0 b1 b2 B i j f x = r0 x := by
  simp only [eqR]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
end
noncomputable def eqFl (m : ℤ → F) (b1 b2 : ℤ) (b : ℕ) (k : ℕ) : ℤ := by
  classical
  exact if ∀ l < k, m (b1 + (b : ℤ) * ((l / b : ℕ) : ℤ) + ((l % b : ℕ) : ℤ)) =
    m (b2 + (b : ℤ) * ((l / b : ℕ) : ℤ) + ((l % b : ℕ) : ℤ)) then 1 else 0
theorem eqFl_zero (m : ℤ → F) (b1 b2 : ℤ) (b : ℕ) : eqFl m b1 b2 b 0 = 1 := by
  simp [eqFl]
theorem eqFl_succ (m : ℤ → F) (b1 b2 : ℤ) (b i j : ℕ) (hj : j < b) :
    eqFl m b1 b2 b (i * b + j + 1) = if m (b1 + b * i + j) = m (b2 + b * i + j) then
      eqFl m b1 b2 b (i * b + j) else 0 := by
  classical
  have hd := divmod_lin (i := i) hj
  simp only [eqFl]
  by_cases he : m (b1 + b * i + j) = m (b2 + b * i + j)
  · rw [if_pos he]
    congr 1
    apply propext
    constructor
    · intro h l hl; exact h l (by omega)
    · intro h l hl
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h' | h'
      · exact h l h'
      · subst h'; rw [hd.1, hd.2]; exact he
  · rw [if_neg he, if_neg]
    intro h
    apply he
    have := h (i * b + j) (by omega)
    rw [hd.1, hd.2] at this; exact this
theorem eqFl_full (m : ℤ → F) (b1 b2 : ℤ) (a b : ℕ) :
    eqFl m b1 b2 b (a * b) = if rd a b m b1 = rd a b m b2 then 1 else 0 := by
  classical
  simp only [eqFl]
  congr 1
  apply propext
  constructor
  · intro h
    funext i j
    have := h (i * b + j) (lin_lt i.isLt j.isLt)
    rw [(divmod_lin (i := (i : ℕ)) j.isLt).1, (divmod_lin (i := (i : ℕ)) j.isLt).2] at this
    exact this
  · intro h l hl
    obtain ⟨h1, h2⟩ := lin_div_lt hl
    exact congrFun (congrFun h ⟨l / b, h1⟩) ⟨l % b, h2⟩
theorem eqProg_spec (I : InversionOracle F) (ra rb s1 s2 rf : ℕ)
    (hp : ra < 100 ∧ rb < 100 ∧ s1 < 100 ∧ s2 < 100 ∧ (rf < 100 ∨ 120 ≤ rf))
    (st : AS F) (a b : ℕ) (b1 b2 : ℤ) (ha : st.ireg ra = a) (hb : st.ireg rb = b)
    (h1 : st.ireg s1 = b1) (h2 : st.ireg s2 = b2)
    (hT : TZ 100 120 st) :
    evalA I (eqProg ra rb s1 s2 rf) st = PMF.pure { st with ireg := (Function.update st.ireg rf
      (if rd a b st.mem b1 = rd a b st.mem b2 then 1 else 0)) } := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := hp
  have hz : ∀ x, 100 ≤ x → x < 120 → st.ireg x = 0 := fun x h1 h2 => (hT x h1 h2).1
  have hz0 : st.reg 100 = 0 := (hT 100 (by omega) (by omega)).2
  have hz1 : st.reg 101 = 0 := (hT 101 (by omega) (by omega)).2
  set fl := eqFl st.mem b1 b2 b with hfl
  set S : ℕ → ℕ → AS F := fun i j => ⟨st.reg, eqR st.ireg b1 b2 b i j (fl (i * b + j)), st.mem⟩
    with hS
  have hRo : ∀ i j f x, x < 100 ∨ 107 ≤ x → eqR st.ireg b1 b2 b i j f x = st.ireg x :=
    fun i j f x hx => eqR_out _ _ _ _ _ _ _ x hx
  have hloop : ∀ s0 : AS F, s0.reg = st.reg → s0.mem = st.mem →
      s0.ireg = Function.update (Function.update (Function.update st.ireg 106 1) 103 b1) 104 b2 →
      evalA I (.forUp 100 ra (.seq (.forUp 101 rb eqBody) (eqRow rb))) s0 = PMF.pure (S a 0) := by
    intro s0 hr hm hi
    apply nest_pure I 100 101 ra rb _ _ s0 a b S
    · rw [hi, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), ha]
    · apply AS_ext
      · exact hr
      · rw [hi]
        apply regs_ext 100 107
        · intro x hx1 hx2
          interval_cases x <;> simp [hS, Function.update_apply, hz, hfl, eqFl_zero]
        · intro x hx
          simp (disch := omega) only [hS, Function.update_of_ne, hRo]
      · exact hm
    · intro i _; exact (hRo i 0 _ rb (by omega)).trans hb
    · intro i _; simp [hS]
    · intro i hi j hj
      refine ⟨_, eqBody_eval I (S i j) hz0 hz1 (by simp [hS, hz]), ?_⟩
      apply AS_ext
      · rfl
      · simp only [incR, hS, eqR_103, eqR_104, eqR_101]
        have e : fl (i * b + j + 1) = if st.mem (b1 + b * i + j) = st.mem (b2 + b * i + j) then
            fl (i * b + j) else 0 := by rw [hfl]; exact eqFl_succ _ _ _ _ _ _ hj
        rw [← Nat.add_assoc, e]
        apply regs_ext 100 107
        · intro x hx1 hx2
          by_cases he : st.mem (b1 + ↑b * ↑i + ↑j) = st.mem (b2 + ↑b * ↑i + ↑j)
          · interval_cases x <;> simp [Function.update_apply, he]
          · interval_cases x <;> simp [Function.update_apply, he]
        · intro x hx
          split_ifs <;> simp (disch := omega) only [Function.update_of_ne, hRo]
      · rfl
    · intro i _
      refine ⟨⟨st.reg, Function.update (eqR st.ireg b1 b2 b (i + 1) 0 (fl ((i + 1) * b + 0))) 100 i,
        st.mem⟩, ?_, ?_⟩
      · simp only [eqRow, evalA_seq, evalA_ins, basicA, PMF.pure_bind]
        congr 1
        apply AS_ext
        · rfl
        · simp only [hS]
          have e6 : ∀ f, eqR st.ireg b1 b2 b i b f rb = b :=
            fun f => (hRo i b f rb (by omega)).trans hb
          have n1 : rb ≠ 101 := by omega
          have n2 : rb ≠ 103 := by omega
          have e7 : fl (i * b + b) = fl ((i + 1) * b + 0) := by congr 1; ring
          apply regs_ext 100 107
          · intro x hx1 hx2
            interval_cases x <;> simp [Function.update_apply, n1, n2, e6, hb, e7] <;> ring
          · intro x hx
            simp (disch := omega) only [Function.update_of_ne, hRo]
        · rfl
      · apply AS_ext
        · rfl
        · simp only [incR, hS]
          apply regs_ext 100 107
          · intro x hx1 hx2
            interval_cases x <;> simp [Function.update_apply]
          · intro x hx
            simp (disch := omega) only [Function.update_of_ne, hRo]
        · rfl
  simp only [eqProg, evalA_seq, evalA_ins, basicA, PMF.pure_bind]
  rw [hloop _ ?_ ?_ ?_]
  rotate_left
  · rfl
  · rfl
  · simp only [Function.update_of_ne (show s2 ≠ 106 by omega),
      Function.update_of_ne (show s2 ≠ 103 by omega),
      Function.update_of_ne (show s1 ≠ 106 by omega), h1, h2, hz 106 (by omega) (by omega), zero_add]
  simp only [PMF.pure_bind, evalA_seq, evalA_ins, basicA]
  congr 1
  apply AS_ext
  · rfl
  · simp only [hS, eqR_106, Nat.add_zero, hfl, eqFl_full]
    apply regs_ext 100 107
    · intro x hx1 hx2
      have hne : x ≠ rf := by omega
      interval_cases x <;> simp [Function.update_apply, hz, hne, Ne.symm hne]
    · intro x hx
      by_cases hxr : x = rf
      · subst hxr
        simp (disch := omega) only [Function.update_of_ne, Function.update_self]
      · simp (disch := omega) only [Function.update_of_ne, hRo, hxr, ne_eq, not_false_eq_true]
  · rfl
theorem eqProg_wI (ra rb s1 s2 rf : ℕ) :
    (eqProg (F := F) ra rb s1 s2 rf).wI ⊆ insert rf (Finset.Ico 100 120) := by
  intro x
  simp only [eqProg, eqBody, eqRow, Stmt.wI, insWI, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.notMem_empty, Finset.mem_Ico, or_false, false_or]
  omega
theorem eqProg_wf (ra rb s1 s2 rf : ℕ) (hra : ra < 100) (hrb : rb < 100) :
    (eqProg (F := F) ra rb s1 s2 rf).WF := by
  simp only [eqProg, eqBody, eqRow, Stmt.WF, Stmt.wI, insWI, insBasic,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
    true_and, and_true, or_false, false_or]
  omega
theorem eqProg_okC (ra rb s1 s2 rf : ℕ) (C : Finset ℕ) (hC : ∀ x ∈ C, x < 100) (hra : ra ∈ C)
    (hrb : rb ∈ C) (hrf : rf ∉ C) : (eqProg (F := F) ra rb s1 s2 rf).OkC C := by
  have h : ∀ x, 100 ≤ x → x ∉ C := fun x hx hc => by have := hC x hc; omega
  simp only [eqProg, eqBody, eqRow, Stmt.OkC, insWI, hra, hrb, hrf, Finset.mem_singleton,
    Finset.notMem_empty, forall_eq, IsEmpty.forall_iff, implies_true, reduceCtorEq, and_true,
    true_and, h 100 (by omega), h 101 (by omega), h 103 (by omega),
    h 104 (by omega), h 105 (by omega), h 106 (by omega), not_false_eq_true]
theorem eqProg_tub (ra rb s1 s2 rf : ℕ) (T : ℕ → ℝ) (env : ℕ → ℕ) :
    (eqProg (F := F) ra rb s1 s2 rf).tub T env ≤ 20 * ((env ra : ℝ) + 1) * ((env rb : ℝ) + 1) := by
  simp only [eqProg, eqBody, eqRow, Stmt.tub]
  have hm : max (0 : ℝ) 1 = 1 := by norm_num
  rw [hm]
  have h1 : (0 : ℝ) ≤ env ra := by positivity
  have h2 : (0 : ℝ) ≤ env rb := by positivity
  nlinarith [mul_nonneg h1 h2]
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def smpBody : Stmt F :=
  .seq (.ins (.sample 100)) <| .seq (.ins (.iadd 105 102 101)) <| .seq (.ins (.store 105 100)) <|
  .seq (.ins (.iset0 105)) (.ins (.const 100 0))
def smpRow (rb : ℕ) : Stmt F := .seq (.ins (.iset0 101)) (.ins (.iadd 102 102 rb))
def smpProg (ra rb sd : ℕ) : Stmt F :=
  .seq (.ins (.icopy 102 sd)) <| .seq (.forUp 100 ra (.seq (.forUp 101 rb smpBody) (smpRow rb))) <|
  .seq (.ins (.iset0 100)) (.ins (.iset0 102))
theorem smpBody_eval (I : InversionOracle F) (s : AS F) (h0 : s.reg 100 = 0) (h5 : s.ireg 105 = 0) :
    evalA I smpBody s = (PMF.uniformOfFintype F).map fun c =>
      { s with mem := Function.update s.mem (s.ireg 102 + s.ireg 101) c } := by
  simp only [smpBody, evalA_seq, evalA_ins, basicA, PMF.bind_map]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext c
  simp only [Function.comp, PMF.pure_bind, evalA_seq, evalA_ins, basicA, Function.update_apply,
    ↓reduceIte, Nat.reduceEqDiff]
  congr 1
  apply AS_ext
  · funext x; simp only [Function.update_apply]; split_ifs with h
    · subst h; exact h0.symm
    · rfl
  · funext x; simp only [Function.update_apply]; split_ifs with h
    · subst h; exact h5.symm
    · rfl
  · rfl
def smpR (r0 : ℕ → ℤ) (bd B : ℤ) (i j : ℕ) : ℕ → ℤ :=
  fun r => if r = 100 then (i : ℤ) else if r = 101 then (j : ℤ) else if r = 102 then bd + B * i
    else r0 r
section
variable (r0 : ℕ → ℤ) (bd B : ℤ) (i j : ℕ)
@[simp] theorem smpR_100 : smpR r0 bd B i j 100 = i := by simp [smpR]
@[simp] theorem smpR_101 : smpR r0 bd B i j 101 = j := by simp [smpR]
@[simp] theorem smpR_102 : smpR r0 bd B i j 102 = bd + B * i := by simp [smpR]
@[simp] theorem smpR_103 : smpR r0 bd B i j 103 = r0 103 := by simp [smpR]
@[simp] theorem smpR_104 : smpR r0 bd B i j 104 = r0 104 := by simp [smpR]
@[simp] theorem smpR_105 : smpR r0 bd B i j 105 = r0 105 := by simp [smpR]
theorem smpR_out (x : ℕ) (h : x < 100 ∨ 103 ≤ x) : smpR r0 bd B i j x = r0 x := by
  simp only [smpR]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
end
theorem smpProg_spec (I : InversionOracle F) (ra rb sd : ℕ) (hp : ra < 100 ∧ rb < 100 ∧ sd < 100)
    (st : AS F) (a b : ℕ) (bd : ℤ) (ha : st.ireg ra = a) (hb : st.ireg rb = b) (hd : st.ireg sd = bd)
    (hT : TZ 100 120 st) :
    evalA I (smpProg ra rb sd) st =
      (PMF.uniformOfFintype (Fin a → Fin b → F)).map fun W => { st with mem := wr a b st.mem bd W } := by
  obtain ⟨p1, p2, p3⟩ := hp
  have hz : ∀ x, 100 ≤ x → x < 120 → st.ireg x = 0 := fun x h1 h2 => (hT x h1 h2).1
  have hz0 : st.reg 100 = 0 := (hT 100 (by omega) (by omega)).2
  have hRo : ∀ i j x, x < 100 ∨ 103 ≤ x → smpR st.ireg bd b i j x = st.ireg x :=
    fun i j x hx => smpR_out _ _ _ _ _ x hx
  let Sin : (i : ℕ) → (Fin i → Fin b → F) → (j : ℕ) → (Fin j → F) → AS F := fun i W j v =>
    ⟨st.reg, smpR st.ireg bd b i j, wrRow (wrRows st.mem bd b i W) (bd + (b : ℤ) * i) j v⟩
  let Sout : (i : ℕ) → (Fin i → Fin b → F) → AS F := fun i W =>
    ⟨st.reg, smpR st.ireg bd b i 0, wrRows st.mem bd b i W⟩
  have hinner : ∀ i (W : Fin i → Fin b → F),
      evalA I (.forUp 101 rb smpBody) (Sout i W) =
        (PMF.uniformOfFintype (Fin b → F)).map (Sin i W b) := by
    intro i W
    rw [evalA_forUp]
    have e1 : (Sout i W).ireg rb = b := (hRo i 0 rb (by omega)).trans hb
    have e2 : { Sout i W with ireg := Function.update (Sout i W).ireg 101 0 } = Sin i W 0 Fin.elim0 := by
      apply AS_ext
      · rfl
      · apply regs_ext 100 103
        · intro x hx1 hx2; interval_cases x <;> simp [Sout, Sin]
        · intro x hx; simp (disch := omega) only [Sout, Sin, Function.update_of_ne, hRo]
      · rfl
    rw [e1, e2, Int.toNat_natCast, loopA_eq_kIter]
    apply unif_loop _ (Sin i W)
    intro j hj v
    rw [smpBody_eval I (Sin i W j v) hz0 (by simp [Sin, hz]), PMF.map_comp]
    congr 1
    funext c
    apply AS_ext
    · rfl
    · simp only [Function.comp, incR, Sin]
      apply regs_ext 100 103
      · intro x hx1 hx2; interval_cases x <;> simp [Function.update_apply]
      · intro x hx; simp (disch := omega) only [Function.update_of_ne, hRo]
    · simp only [Function.comp, incR, Sin, wrRow_snoc, smpR_101, smpR_102]
  have hrow : ∀ i (W : Fin i → Fin b → F) (v : Fin b → F),
      evalA I (smpRow rb) (Sin i W b v) =
        PMF.pure ⟨st.reg, Function.update (smpR st.ireg bd b (i + 1) 0) 100 i,
          wrRows st.mem bd b (i + 1) (Fin.snoc W v)⟩ := by
    intro i W v
    simp only [smpRow, evalA_seq, evalA_ins, basicA, PMF.pure_bind]
    congr 1
    apply AS_ext
    · rfl
    · have n1 : rb ≠ 101 := by omega
      have e6 : smpR st.ireg bd b i b rb = b := (hRo i b rb (by omega)).trans hb
      apply regs_ext 100 103
      · intro x hx1 hx2
        interval_cases x <;> simp [Sin, Function.update_apply, n1, e6] <;> ring
      · intro x hx; simp (disch := omega) only [Sin, Function.update_of_ne, hRo]
    · rw [wrRows_snoc]
  have houter : evalA I (.forUp 100 ra (.seq (.forUp 101 rb smpBody) (smpRow rb)))
      ⟨st.reg, Function.update st.ireg 102 bd, st.mem⟩ =
        (PMF.uniformOfFintype (Fin a → Fin b → F)).map (Sout a) := by
    rw [evalA_forUp]
    have e1 : (Function.update st.ireg 102 bd) ra = a := by
      rw [Function.update_of_ne (by omega), ha]
    have e2 : (⟨st.reg, Function.update (Function.update st.ireg 102 bd) 100 0, st.mem⟩ : AS F) =
        Sout 0 Fin.elim0 := by
      apply AS_ext
      · rfl
      · apply regs_ext 100 103
        · intro x hx1 hx2; interval_cases x <;> simp [Sout, Function.update_apply, hz]
        · intro x hx; simp (disch := omega) only [Sout, Function.update_of_ne, hRo]
      · rfl
    dsimp only
    rw [e1, e2, Int.toNat_natCast, loopA_eq_kIter]
    apply unif_loop _ Sout
    intro i hi W
    rw [evalA_seq, hinner, PMF.bind_map]
    have e3 : (evalA I (smpRow rb) ∘ Sin i W b) = PMF.pure ∘ fun v =>
        (⟨st.reg, Function.update (smpR st.ireg bd b (i + 1) 0) 100 i,
          wrRows st.mem bd b (i + 1) (Fin.snoc W v)⟩ : AS F) := by
      funext v; exact hrow i W v
    rw [e3, PMF.bind_pure_comp, PMF.map_comp]
    congr 1
    funext v
    apply AS_ext
    · rfl
    · simp only [Function.comp, incR, Sout]
      apply regs_ext 100 103
      · intro x hx1 hx2; interval_cases x <;> simp [Function.update_apply]
      · intro x hx; simp (disch := omega) only [Function.update_of_ne, hRo]
    · rfl
  simp only [smpProg, evalA_seq, evalA_ins, basicA, PMF.pure_bind]
  rw [hd, houter, PMF.bind_map]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext W
  simp only [Function.comp, evalA_seq, evalA_ins, basicA, PMF.pure_bind]
  congr 1
  apply AS_ext
  · rfl
  · apply regs_ext 100 103
    · intro x hx1 hx2; interval_cases x <;> simp [Sout, Function.update_apply, hz]
    · intro x hx; simp (disch := omega) only [Sout, Function.update_of_ne, hRo]
  · simp only [Sout, wrRows_eq_wr]
theorem smpProg_wI (ra rb sd : ℕ) : (smpProg (F := F) ra rb sd).wI ⊆ Finset.Ico 100 120 := by
  intro x
  simp only [smpProg, smpBody, smpRow, Stmt.wI, insWI, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.notMem_empty, Finset.mem_Ico, or_false, false_or]
  omega
theorem smpProg_wf (ra rb sd : ℕ) (hra : ra < 100) (hrb : rb < 100) :
    (smpProg (F := F) ra rb sd).WF := by
  simp only [smpProg, smpBody, smpRow, Stmt.WF, Stmt.wI, insWI, insBasic,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
    true_and, and_true, or_false, false_or]
  omega
theorem smpProg_okC (ra rb sd : ℕ) (C : Finset ℕ) (hC : ∀ x ∈ C, x < 100) (hra : ra ∈ C)
    (hrb : rb ∈ C) : (smpProg (F := F) ra rb sd).OkC C := by
  have h : ∀ x, 100 ≤ x → x ∉ C := fun x hx hc => by have := hC x hc; omega
  simp only [smpProg, smpBody, smpRow, Stmt.OkC, insWI, hra, hrb, Finset.mem_singleton,
    Finset.notMem_empty, forall_eq, IsEmpty.forall_iff, implies_true, reduceCtorEq, and_true,
    true_and, h 100 (by omega), h 101 (by omega), h 102 (by omega),
    h 105 (by omega), not_false_eq_true]
theorem smpProg_tub (ra rb sd : ℕ) (T : ℕ → ℝ) (env : ℕ → ℕ) :
    (smpProg (F := F) ra rb sd).tub T env ≤ 20 * ((env ra : ℝ) + 1) * ((env rb : ℝ) + 1) := by
  simp only [smpProg, smpBody, smpRow, Stmt.tub]
  have h1 : (0 : ℝ) ≤ env ra := by positivity
  have h2 : (0 : ℝ) ≤ env rb := by positivity
  nlinarith [mul_nonneg h1 h2]
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def blkBody (rn sA sB sC sD : ℕ) : Stmt F :=
  .seq (.ins (.iadd 104 103 101)) <| .seq (.ins (.iadd 109 102 101)) <|
  .seq (.ins (.iadd 105 104 sA)) <| .seq (.ins (.load 100 105)) <| .seq (.ins (.store 109 100)) <|
  .seq (.ins (.iadd 105 104 sB)) <| .seq (.ins (.load 100 105)) <| .seq (.ins (.iadd 105 109 rn)) <|
  .seq (.ins (.store 105 100)) <|
  .seq (.ins (.iadd 105 104 sC)) <| .seq (.ins (.load 100 105)) <| .seq (.ins (.iadd 105 109 107)) <|
  .seq (.ins (.store 105 100)) <|
  .seq (.ins (.iadd 105 104 sD)) <| .seq (.ins (.load 100 105)) <| .seq (.ins (.iadd 105 109 108)) <|
  .seq (.ins (.store 105 100)) <|
  .seq (.ins (.iset0 104)) <| .seq (.ins (.iset0 109)) <| .seq (.ins (.iset0 105)) (.ins (.const 100 0))
def blkRow (rn : ℕ) : Stmt F :=
  .seq (.ins (.iset0 101)) <| .seq (.ins (.iadd 102 102 106)) (.ins (.iadd 103 103 rn))
def blkProg (rn sA sB sC sD sd : ℕ) : Stmt F :=
  .seq (.ins (.iadd 106 rn rn)) <| .seq (.forUp 110 rn (.ins (.iadd 107 107 106))) <|
  .seq (.ins (.iset0 110)) <| .seq (.ins (.iadd 108 107 rn)) <| .seq (.ins (.icopy 102 sd)) <|
  .seq (.forUp 100 rn (.seq (.forUp 101 rn (blkBody rn sA sB sC sD)) (blkRow rn))) <|
  .seq (.ins (.iset0 100)) <| .seq (.ins (.iset0 102)) <| .seq (.ins (.iset0 103)) <|
  .seq (.ins (.iset0 106)) <| .seq (.ins (.iset0 107)) (.ins (.iset0 108))
def blk4 (m : ℤ → F) (e sa sb sc sd o2 o3 o4 : ℤ) : ℤ → F :=
  let m1 := Function.update m e (m sa)
  let m2 := Function.update m1 (e + o2) (m1 sb)
  let m3 := Function.update m2 (e + o3) (m2 sc)
  Function.update m3 (e + o4) (m3 sd)
theorem blkBody_eval (I : InversionOracle F) (rn sA sB sC sD : ℕ) (hrn : rn < 100) (hA : sA < 100)
    (hB : sB < 100) (hC : sC < 100) (hD : sD < 100) (s : AS F) (h0 : s.reg 100 = 0)
    (h4 : s.ireg 104 = 0) (h5 : s.ireg 105 = 0) (h9 : s.ireg 109 = 0) :
    evalA I (blkBody rn sA sB sC sD) s = PMF.pure { s with mem := (blk4 s.mem
      (s.ireg 102 + s.ireg 101) (s.ireg 103 + s.ireg 101 + s.ireg sA)
      (s.ireg 103 + s.ireg 101 + s.ireg sB) (s.ireg 103 + s.ireg 101 + s.ireg sC)
      (s.ireg 103 + s.ireg 101 + s.ireg sD) (s.ireg rn) (s.ireg 107) (s.ireg 108)) } := by
  simp (disch := omega) only [blkBody, evalA_seq, evalA_ins, basicA, PMF.pure_bind,
    Function.update_self, Function.update_of_ne]
  congr 1
  apply AS_ext
  · funext x; simp only [Function.update_apply]; split_ifs with h
    · subst h; exact h0.symm
    · rfl
  · apply regs_ext 104 110
    · intro x hx1 hx2
      interval_cases x <;> simp [Function.update_apply, h4, h5, h9]
    · intro x hx; simp (disch := omega) only [Function.update_of_ne]
  · rfl
open Classical in
theorem blk4_eq (m V : ℤ → F) (W : ℤ → Prop) (e sa sb sc sd o2 o3 o4 : ℤ)
    (hW : ∀ x, W x ↔ x = e ∨ x = e + o2 ∨ x = e + o3 ∨ x = e + o4)
    (hsa : ¬ W sa) (hsb : ¬ W sb) (hsc : ¬ W sc) (hsd : ¬ W sd)
    (va : V e = m sa) (vb : V (e + o2) = m sb) (vc : V (e + o3) = m sc) (vd : V (e + o4) = m sd) :
    blk4 m e sa sb sc sd o2 o3 o4 = fun x => if W x then V x else m x := by
  classical
  have nb1 : sb ≠ e := fun h => hsb ((hW _).2 (Or.inl h))
  have nc1 : sc ≠ e := fun h => hsc ((hW _).2 (Or.inl h))
  have nc2 : sc ≠ e + o2 := fun h => hsc ((hW _).2 (Or.inr (Or.inl h)))
  have nd1 : sd ≠ e := fun h => hsd ((hW _).2 (Or.inl h))
  have nd2 : sd ≠ e + o2 := fun h => hsd ((hW _).2 (Or.inr (Or.inl h)))
  have nd3 : sd ≠ e + o3 := fun h => hsd ((hW _).2 (Or.inr (Or.inr (Or.inl h))))
  funext x
  simp only [blk4, Function.update_apply, nb1, nc1, nc2, nd1, nd2, nd3, if_false]
  by_cases x4 : x = e + o4
  · subst x4; rw [if_pos rfl, if_pos ((hW _).2 (by tauto)), vd]
  · rw [if_neg x4]
    by_cases x3 : x = e + o3
    · subst x3; rw [if_pos rfl, if_pos ((hW _).2 (by tauto)), vc]
    · rw [if_neg x3]
      by_cases x2 : x = e + o2
      · subst x2; rw [if_pos rfl, if_pos ((hW _).2 (by tauto)), vb]
      · rw [if_neg x2]
        by_cases x1 : x = e
        · subst x1; rw [if_pos rfl, if_pos ((hW _).2 (by tauto)), va]
        · rw [if_neg x1, if_neg (fun hw => by rw [hW] at hw; tauto)]
def blkW (bd : ℤ) (n : ℕ) : ℕ → ℤ → Prop := fun l x =>
  x = bd + 2 * (n : ℤ) * ((l / n : ℕ) : ℤ) + ((l % n : ℕ) : ℤ) ∨
  x = bd + 2 * (n : ℤ) * ((l / n : ℕ) : ℤ) + ((l % n : ℕ) : ℤ) + n ∨
  x = bd + 2 * (n : ℤ) * ((l / n : ℕ) : ℤ) + ((l % n : ℕ) : ℤ) + 2 * (n : ℤ) * n ∨
  x = bd + 2 * (n : ℤ) * ((l / n : ℕ) : ℤ) + ((l % n : ℕ) : ℤ) + (2 * (n : ℤ) * n + n)
theorem blkW_iff (bd : ℤ) {n i j : ℕ} (hj : j < n) (x : ℤ) :
    blkW bd n (i * n + j) x ↔ (x = bd + 2 * (n : ℤ) * i + j ∨ x = bd + 2 * (n : ℤ) * i + j + n ∨
      x = bd + 2 * (n : ℤ) * i + j + 2 * (n : ℤ) * n ∨
      x = bd + 2 * (n : ℤ) * i + j + (2 * (n : ℤ) * n + n)) := by
  simp only [blkW, (divmod_lin (i := i) hj).1, (divmod_lin (i := i) hj).2]
theorem blkW_range (bd : ℤ) (n l : ℕ) (hl : l < n * n) (x : ℤ) (h : blkW bd n l x) :
    bd ≤ x ∧ x < bd + (((2 * n) * (2 * n) : ℕ) : ℤ) := by
  obtain ⟨h1, h2⟩ := lin_div_lt hl
  have hi : ((l / n : ℕ) : ℤ) + 1 ≤ n := by exact_mod_cast h1
  have hj : ((l % n : ℕ) : ℤ) + 1 ≤ n := by exact_mod_cast h2
  have hi0 : (0 : ℤ) ≤ ((l / n : ℕ) : ℤ) := by positivity
  have hj0 : (0 : ℤ) ≤ ((l % n : ℕ) : ℤ) := by positivity
  have hn : (0 : ℤ) ≤ n := by positivity
  have hm := mul_le_mul_of_nonneg_left hi hn
  push_cast
  simp only [blkW] at h
  rcases h with h | h | h | h <;> subst h <;> constructor <;> nlinarith
theorem blockMat_ll {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) F) (i j : ℕ) (hi : i < n) (hj : j < n) :
    blockMat A B C D ⟨i, by omega⟩ ⟨j, by omega⟩ = A ⟨i, hi⟩ ⟨j, hj⟩ := by
  have e1 : (finCongr (two_mul n).symm).symm (⟨i, by omega⟩ : Fin (2 * n)) = Fin.castAdd n ⟨i, hi⟩ := rfl
  have e2 : (finCongr (two_mul n).symm).symm (⟨j, by omega⟩ : Fin (2 * n)) = Fin.castAdd n ⟨j, hj⟩ := rfl
  simp only [blockMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply, e1, e2,
    finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁]
theorem blockMat_lr {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) F) (i j : ℕ) (hi : i < n) (hj : j < n) :
    blockMat A B C D ⟨i, by omega⟩ ⟨n + j, by omega⟩ = B ⟨i, hi⟩ ⟨j, hj⟩ := by
  have e1 : (finCongr (two_mul n).symm).symm (⟨i, by omega⟩ : Fin (2 * n)) = Fin.castAdd n ⟨i, hi⟩ := rfl
  have e2 : (finCongr (two_mul n).symm).symm (⟨n + j, by omega⟩ : Fin (2 * n)) = Fin.natAdd n ⟨j, hj⟩ := rfl
  simp only [blockMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply, e1, e2,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₂]
theorem blockMat_rl {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) F) (i j : ℕ) (hi : i < n) (hj : j < n) :
    blockMat A B C D ⟨n + i, by omega⟩ ⟨j, by omega⟩ = C ⟨i, hi⟩ ⟨j, hj⟩ := by
  have e1 : (finCongr (two_mul n).symm).symm (⟨n + i, by omega⟩ : Fin (2 * n)) = Fin.natAdd n ⟨i, hi⟩ := rfl
  have e2 : (finCongr (two_mul n).symm).symm (⟨j, by omega⟩ : Fin (2 * n)) = Fin.castAdd n ⟨j, hj⟩ := rfl
  simp only [blockMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply, e1, e2,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₁]
theorem blockMat_rr {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) F) (i j : ℕ) (hi : i < n) (hj : j < n) :
    blockMat A B C D ⟨n + i, by omega⟩ ⟨n + j, by omega⟩ = D ⟨i, hi⟩ ⟨j, hj⟩ := by
  have e1 : (finCongr (two_mul n).symm).symm (⟨n + i, by omega⟩ : Fin (2 * n)) = Fin.natAdd n ⟨i, hi⟩ := rfl
  have e2 : (finCongr (two_mul n).symm).symm (⟨n + j, by omega⟩ : Fin (2 * n)) = Fin.natAdd n ⟨j, hj⟩ := rfl
  simp only [blockMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply, e1, e2,
    finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂]
def blkR (r0 : ℕ → ℤ) (bd : ℤ) (n i j : ℕ) : ℕ → ℤ := fun r =>
  if r = 100 then (i : ℤ) else if r = 101 then (j : ℤ) else if r = 102 then bd + 2 * (n : ℤ) * i
  else if r = 103 then (n : ℤ) * i else if r = 106 then 2 * (n : ℤ) else if r = 107 then 2 * (n : ℤ) * n
  else if r = 108 then 2 * (n : ℤ) * n + n else r0 r
section
variable (r0 : ℕ → ℤ) (bd : ℤ) (n i j : ℕ)
@[simp] theorem blkR_100 : blkR r0 bd n i j 100 = i := by simp [blkR]
@[simp] theorem blkR_101 : blkR r0 bd n i j 101 = j := by simp [blkR]
@[simp] theorem blkR_102 : blkR r0 bd n i j 102 = bd + 2 * (n : ℤ) * i := by simp [blkR]
@[simp] theorem blkR_103 : blkR r0 bd n i j 103 = (n : ℤ) * i := by simp [blkR]
@[simp] theorem blkR_104 : blkR r0 bd n i j 104 = r0 104 := by simp [blkR]
@[simp] theorem blkR_105 : blkR r0 bd n i j 105 = r0 105 := by simp [blkR]
@[simp] theorem blkR_106 : blkR r0 bd n i j 106 = 2 * (n : ℤ) := by simp [blkR]
@[simp] theorem blkR_107 : blkR r0 bd n i j 107 = 2 * (n : ℤ) * n := by simp [blkR]
@[simp] theorem blkR_108 : blkR r0 bd n i j 108 = 2 * (n : ℤ) * n + n := by simp [blkR]
@[simp] theorem blkR_109 : blkR r0 bd n i j 109 = r0 109 := by simp [blkR]
@[simp] theorem blkR_110 : blkR r0 bd n i j 110 = r0 110 := by simp [blkR]
theorem blkR_out (x : ℕ) (h : x < 100 ∨ 111 ≤ x) : blkR r0 bd n i j x = r0 x := by
  simp only [blkR]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]
end
theorem blkProg_spec (I : InversionOracle F) (rn sA sB sC sD sd : ℕ)
    (hp : rn < 100 ∧ sA < 100 ∧ sB < 100 ∧ sC < 100 ∧ sD < 100 ∧ sd < 100)
    (st : AS F) (n : ℕ) (bA bB bC bD bd : ℤ) (hn : st.ireg rn = n) (hA : st.ireg sA = bA)
    (hB : st.ireg sB = bB) (hC : st.ireg sC = bC) (hD : st.ireg sD = bD) (hd : st.ireg sd = bd)
    (hT : TZ 100 120 st)
    (hdA : Disj bA (n * n) bd ((2 * n) * (2 * n))) (hdB : Disj bB (n * n) bd ((2 * n) * (2 * n)))
    (hdC : Disj bC (n * n) bd ((2 * n) * (2 * n))) (hdD : Disj bD (n * n) bd ((2 * n) * (2 * n))) :
    evalA I (blkProg rn sA sB sC sD sd) st = PMF.pure { st with mem := (wr (2 * n) (2 * n) st.mem bd
      (blockMat (rd n n st.mem bA) (rd n n st.mem bB) (rd n n st.mem bC) (rd n n st.mem bD))) } := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  have hz : ∀ x, 100 ≤ x → x < 120 → st.ireg x = 0 := fun x h1 h2 => (hT x h1 h2).1
  have hz0 : st.reg 100 = 0 := (hT 100 (by omega) (by omega)).2
  set M := blockMat (rd n n st.mem bA) (rd n n st.mem bB) (rd n n st.mem bC) (rd n n st.mem bD)
    with hM
  set V := wr (2 * n) (2 * n) st.mem bd M with hV
  have hRo : ∀ i j x, x < 100 ∨ 111 ≤ x → blkR st.ireg bd n i j x = st.ireg x :=
    fun i j x hx => blkR_out _ _ _ _ _ x hx
  let S : ℕ → ℕ → AS F := fun i j =>
    ⟨st.reg, blkR st.ireg bd n i j, memA st.mem V (blkW bd n) (i * n + j)⟩
  have hsrc : ∀ bX : ℤ, Disj bX (n * n) bd ((2 * n) * (2 * n)) → ∀ i j, i < n → j < n →
      ∀ l, l < n * n → ¬ blkW bd n l ((n : ℤ) * i + j + bX) := by
    intro bX hX i j hi hj l hl hw
    have h1 := blkW_range bd n l hl _ hw
    have h2 := addr_range (a := n) (b := n) bX ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Disj] at hX
    simp only at h2
    push_cast at hX h1
    rcases hX with h | h <;> nlinarith
  have hval : ∀ i' j' (hi' : i' < 2 * n) (hj' : j' < 2 * n) (x : ℤ),
      x = bd + 2 * (n : ℤ) * i' + j' → V x = M ⟨i', hi'⟩ ⟨j', hj'⟩ := by
    intro i' j' hi' hj' x hx
    have := wr_addr (2 * n) (2 * n) st.mem bd M ⟨i', hi'⟩ ⟨j', hj'⟩
    rw [hV, hx, ← this]
    congr 1 <;> first | done | (push_cast; ring1)
  have hK : ∀ s0 : AS F, s0.ireg rn = n → s0.ireg 106 = 2 * n → s0.ireg 107 = 0 →
      evalA I (.forUp 110 rn (.ins (.iadd 107 107 106))) s0 = PMF.pure
        ⟨s0.reg, Function.update (Function.update s0.ireg 110 n) 107 (2 * n * n), s0.mem⟩ := by
    intro s0 h1 h2 h3
    rw [evalA_forUp, h1, Int.toNat_natCast]
    have e0 : { s0 with ireg := Function.update s0.ireg 110 0 } = (fun c : ℕ => (⟨s0.reg,
        Function.update (Function.update s0.ireg 110 c) 107 (2 * n * c), s0.mem⟩ : AS F)) 0 := by
      apply AS_ext
      · rfl
      · funext x; simp only [Function.update_apply]; split_ifs <;> simp_all
      · rfl
    rw [e0]
    apply loopA_pure _ _ _ (fun c : ℕ => (⟨s0.reg,
        Function.update (Function.update s0.ireg 110 c) 107 (2 * n * c), s0.mem⟩ : AS F))
    intro c _
    refine ⟨_, rfl, ?_⟩
    apply AS_ext
    · rfl
    · funext x
      simp only [incR, Function.update_apply]
      split_ifs <;> (try simp_all) <;> (try push_cast) <;> ring1
    · rfl
  have hloop : ∀ s0 : AS F, s0.reg = st.reg → s0.mem = st.mem → s0.ireg = blkR st.ireg bd n 0 0 →
      evalA I (.forUp 100 rn (.seq (.forUp 101 rn (blkBody rn sA sB sC sD)) (blkRow rn))) s0 =
        PMF.pure (S n 0) := by
    intro s0 hr hm hi
    apply nest_pure I 100 101 rn rn _ _ s0 n n S
    · rw [hi, hRo 0 0 rn (by omega), hn]
    · apply AS_ext
      · exact hr
      · rw [hi]
        apply regs_ext 100 111
        · intro x hx1 hx2
          interval_cases x <;> simp [S, hz]
        · intro x hx
          simp (disch := omega) only [S, Function.update_of_ne]
      · rw [hm]; simp only [S]; rw [Nat.zero_mul, Nat.add_zero, memA_zero]
    · intro i _; exact (hRo i 0 rn (by omega)).trans hn
    · intro i _; simp [S]
    · intro i hi j hj
      refine ⟨_, blkBody_eval I rn sA sB sC sD p1 p2 p3 p4 p5 (S i j) hz0 (by simp [S, hz])
        (by simp [S, hz]) (by simp [S, hz]), ?_⟩
      apply AS_ext
      · rfl
      · simp only [incR, S]
        apply regs_ext 100 111
        · intro x hx1 hx2
          interval_cases x <;> simp [Function.update_apply]
        · intro x hx
          simp (disch := omega) only [Function.update_of_ne, hRo]
      · show blk4 _ _ _ _ _ _ _ _ _ = memA st.mem V (blkW bd n) (i * n + (j + 1))
        simp only [S, blkR_101, blkR_102, blkR_103, blkR_107, blkR_108,
          hRo i j sA (by omega), hRo i j sB (by omega), hRo i j sC (by omega),
          hRo i j sD (by omega), hRo i j rn (by omega), hA, hB, hC, hD, hn]
        rw [← Nat.add_assoc, memA_succ]
        have hk : i * n + j < n * n := lin_lt hi hj
        have hout : ∀ bX : ℤ, Disj bX (n * n) bd ((2 * n) * (2 * n)) →
            memA st.mem V (blkW bd n) (i * n + j) ((n : ℤ) * i + j + bX) =
              st.mem ((n : ℤ) * i + j + bX) := fun bX hX =>
          memA_out _ _ _ _ _ (fun l hl => hsrc bX hX i j hi hj l (by omega))
        apply blk4_eq _ _ _ _ _ _ _ _ _ _ _ (blkW_iff bd hj)
        · exact hsrc bA hdA i j hi hj _ hk
        · exact hsrc bB hdB i j hi hj _ hk
        · exact hsrc bC hdC i j hi hj _ hk
        · exact hsrc bD hdD i j hi hj _ hk
        · rw [hout bA hdA, hval i j (by omega) (by omega) _ rfl, hM, blockMat_ll _ _ _ _ i j hi hj]
          simp only [rd]; congr 1; ring
        · rw [hout bB hdB, hval i (n + j) (by omega) (by omega) _ (by push_cast; ring), hM,
            blockMat_lr _ _ _ _ i j hi hj]
          simp only [rd]; congr 1; ring
        · rw [hout bC hdC, hval (n + i) j (by omega) (by omega) _ (by push_cast; ring), hM,
            blockMat_rl _ _ _ _ i j hi hj]
          simp only [rd]; congr 1; ring
        · rw [hout bD hdD, hval (n + i) (n + j) (by omega) (by omega) _ (by push_cast; ring), hM,
            blockMat_rr _ _ _ _ i j hi hj]
          simp only [rd]; congr 1; ring
    · intro i _
      refine ⟨⟨st.reg, Function.update (blkR st.ireg bd n (i + 1) 0) 100 i,
        memA st.mem V (blkW bd n) (i * n + n)⟩, ?_, ?_⟩
      · simp only [blkRow, evalA_seq, evalA_ins, basicA, PMF.pure_bind]
        congr 1
        apply AS_ext
        · rfl
        · simp only [S]
          have e6 : blkR st.ireg bd n i n rn = n := (hRo i n rn (by omega)).trans hn
          have n1 : rn ≠ 101 := by omega
          have n2 : rn ≠ 102 := by omega
          apply regs_ext 100 111
          · intro x hx1 hx2
            interval_cases x <;> simp [Function.update_apply, n1, n2, e6] <;> ring
          · intro x hx
            simp (disch := omega) only [Function.update_of_ne, hRo]
        · rfl
      · apply AS_ext
        · rfl
        · simp only [incR, S]
          apply regs_ext 100 111
          · intro x hx1 hx2
            interval_cases x <;> simp [Function.update_apply]
          · intro x hx
            simp (disch := omega) only [Function.update_of_ne, hRo]
        · show memA st.mem V (blkW bd n) (i * n + n) = memA st.mem V (blkW bd n) ((i + 1) * n + 0)
          congr 1; ring
  simp only [blkProg, evalA_seq, evalA_ins, basicA, PMF.pure_bind]
  rw [hK _ ?_ ?_ ?_]
  rotate_left
  · simp [Function.update_of_ne (show rn ≠ 106 by omega), hn]
  · simp [hn]; ring
  · simp [hz]
  simp only [PMF.pure_bind, evalA_seq, evalA_ins, basicA]
  rw [hloop _ ?_ ?_ ?_]
  rotate_left
  · rfl
  · rfl
  · have n1 : rn ≠ 106 := by omega
    have n2 : rn ≠ 107 := by omega
    have n3 : rn ≠ 108 := by omega
    have n4 : rn ≠ 110 := by omega
    have n5 : sd ≠ 106 := by omega
    have n6 : sd ≠ 107 := by omega
    have n7 : sd ≠ 108 := by omega
    have n8 : sd ≠ 110 := by omega
    apply regs_ext 100 111
    · intro x hx1 hx2
      interval_cases x <;> simp [Function.update_apply, hz, n1, n2, n3, n4, n5, n6, n7, n8, hn, hd] <;>
        ring
    · intro x hx
      simp (disch := omega) only [Function.update_of_ne, hRo]
  simp only [PMF.pure_bind, evalA_seq, evalA_ins, basicA]
  congr 1
  apply AS_ext
  · rfl
  · apply regs_ext 100 111
    · intro x hx1 hx2
      interval_cases x <;> simp [S, Function.update_apply, hz]
    · intro x hx
      simp (disch := omega) only [S, Function.update_of_ne, hRo]
  · show memA st.mem V (blkW bd n) (n * n + 0) = V
    apply memA_full
    intro x hx
    obtain ⟨i', hi', j', hj', rfl⟩ := wr_cover _ _ _ _ _ x hx
    by_cases hi : i' < n
    · by_cases hj : j' < n
      · refine ⟨i' * n + j', by have := lin_lt hi hj; omega, (blkW_iff bd hj _).2 (Or.inl ?_)⟩
        push_cast; ring
      · obtain ⟨j, rfl⟩ : ∃ j, j' = n + j := ⟨j' - n, by omega⟩
        refine ⟨i' * n + j, by have := lin_lt hi (show j < n by omega); omega,
          (blkW_iff bd (show j < n by omega) _).2 (Or.inr (Or.inl ?_))⟩
        push_cast; ring
    · obtain ⟨i, rfl⟩ : ∃ i, i' = n + i := ⟨i' - n, by omega⟩
      by_cases hj : j' < n
      · refine ⟨i * n + j', by have := lin_lt (show i < n by omega) hj; omega,
          (blkW_iff bd hj _).2 (Or.inr (Or.inr (Or.inl ?_)))⟩
        push_cast; ring
      · obtain ⟨j, rfl⟩ : ∃ j, j' = n + j := ⟨j' - n, by omega⟩
        refine ⟨i * n + j, by have := lin_lt (show i < n by omega) (show j < n by omega); omega,
          (blkW_iff bd (show j < n by omega) _).2 (Or.inr (Or.inr (Or.inr ?_)))⟩
        push_cast; ring
theorem blkProg_wI (rn sA sB sC sD sd : ℕ) :
    (blkProg (F := F) rn sA sB sC sD sd).wI ⊆ Finset.Ico 100 120 := by
  intro x
  simp only [blkProg, blkBody, blkRow, Stmt.wI, insWI, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.notMem_empty, Finset.mem_Ico, or_false, false_or]
  omega
theorem blkProg_wf (rn sA sB sC sD sd : ℕ) (hrn : rn < 100) :
    (blkProg (F := F) rn sA sB sC sD sd).WF := by
  simp only [blkProg, blkBody, blkRow, Stmt.WF, Stmt.wI, insWI, insBasic,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
    true_and, and_true, or_false, false_or]
  omega
theorem blkProg_okC (rn sA sB sC sD sd : ℕ) (C : Finset ℕ) (hC : ∀ x ∈ C, x < 100) (hrn : rn ∈ C) :
    (blkProg (F := F) rn sA sB sC sD sd).OkC C := by
  have h : ∀ x, 100 ≤ x → x ∉ C := fun x hx hc => by have := hC x hc; omega
  simp only [blkProg, blkBody, blkRow, Stmt.OkC, insWI, hrn, Finset.mem_singleton,
    Finset.notMem_empty, forall_eq, IsEmpty.forall_iff, implies_true, reduceCtorEq, and_true,
    true_and, h 100 (by omega), h 101 (by omega), h 102 (by omega), h 103 (by omega),
    h 104 (by omega), h 105 (by omega), h 106 (by omega), h 107 (by omega), h 108 (by omega),
    h 109 (by omega), h 110 (by omega), not_false_eq_true]
theorem blkProg_tub (rn sA sB sC sD sd : ℕ) (T : ℕ → ℝ) (env : ℕ → ℕ) :
    (blkProg (F := F) rn sA sB sC sD sd).tub T env ≤ 40 * ((env rn : ℝ) + 1) * ((env rn : ℝ) + 1) := by
  simp only [blkProg, blkBody, blkRow, Stmt.tub]
  have h1 : (0 : ℝ) ≤ env rn := by positivity
  nlinarith [mul_nonneg h1 h1]
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem src_out (a b a' b' : ℕ) (bs bd : ℤ) (h : Disj bs (a * b) bd (a' * b')) (i j : ℕ) (hi : i < a)
    (hj : j < b) : bs + (b : ℤ) * i + j < bd ∨ bd + (a' : ℤ) * b' ≤ bs + (b : ℤ) * i + j := by
  have := addr_range (a := a) (b := b) bs ⟨i, hi⟩ ⟨j, hj⟩
  simp only [Disj] at h
  push_cast at h
  simp only at this
  omega
noncomputable def zeroB (ra rb sd : ℕ) : Stmt F := mapProg ra rb sd sd sd rb rb rb (.ins (.const 100 0))
theorem zeroB_spec (I : InversionOracle F) (ra rb sd : ℕ) (hp : ra < 100 ∧ rb < 100 ∧ sd < 100)
    (st : AS F) (a b : ℕ) (bd : ℤ) (ha : st.ireg ra = a) (hb : st.ireg rb = b) (hd : st.ireg sd = bd)
    (hT : TZ 100 120 st) :
    evalA I (zeroB ra rb sd) st = PMF.pure { st with mem := wr a b st.mem bd 0 } := by
  obtain ⟨h1, h2, h3⟩ := hp
  apply mapProg_spec I ra rb sd sd sd rb rb rb _ (fun s => Function.update s.reg 100 0)
    (fun _ _ _ _ => 0) (fun s => rfl) (fun s => by simp)
    (fun s x hx _ => by simp [Function.update_of_ne hx]) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) st a b bd bd bd b b b ha hb hd hd hd hb hb hb
    (fun x h1 h2 => (hT x h1 (by omega)).1) (hT 100 (by omega) (by omega)).2
    (hT 101 (by omega) (by omega)).2
  · intro i hi j hj
    exact wr_addr a b st.mem bd 0 ⟨i, hi⟩ ⟨j, hj⟩
  · intro x hx; exact wr_cover a b _ _ _ x hx
theorem zeroB_wf (ra rb sd : ℕ) (hp : ra < 100 ∧ rb < 100 ∧ sd < 100) : (zeroB (F := F) ra rb sd).WF :=
  mapProg_wf _ _ _ _ _ _ _ _ _ rfl rfl (by omega) (by omega)
theorem zeroB_wI (ra rb sd : ℕ) : (zeroB (F := F) ra rb sd).wI ⊆ Finset.Ico 100 120 := by
  rw [zeroB, mapProg_wI]; intro x; simp [Stmt.wI, insWI]; omega
theorem zeroB_okC (ra rb sd : ℕ) (C : Finset ℕ) (hC : ∀ x ∈ C, x < 100) (h_ra : ra ∈ C) (h_rb : rb ∈ C) :
    (zeroB (F := F) ra rb sd).OkC C :=
  mapProg_okC _ _ _ _ _ _ _ _ _ C hC h_ra h_rb (by simp [Stmt.OkC, insWI])
theorem zeroB_tub (ra rb sd : ℕ) (T : ℕ → ℝ) (env : ℕ → ℕ) :
    (zeroB (F := F) ra rb sd).tub T env ≤ 20 * ((env ra : ℝ) + 1) * ((env rb : ℝ) + 1) :=
  mapProg_tub_le _ _ _ _ _ _ _ _ _ T env (by simp [Stmt.tub])
noncomputable def copyB (ra rb ss sd : ℕ) : Stmt F := mapProg ra rb ss ss sd rb rb rb .skip
theorem copyB_spec (I : InversionOracle F) (ra rb ss sd : ℕ) (hp : ra < 100 ∧ rb < 100 ∧ ss < 100 ∧ sd < 100)
    (st : AS F) (a b : ℕ) (bs bd : ℤ) (ha : st.ireg ra = a) (hb : st.ireg rb = b) (hs : st.ireg ss = bs)
    (hd : st.ireg sd = bd)
    (hT : TZ 100 120 st)
    (hdisj : Disj bs (a * b) bd (a * b)) :
    evalA I (copyB ra rb ss sd) st = PMF.pure { st with mem := wr a b st.mem bd (rd a b st.mem bs) } := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  apply mapProg_spec I ra rb ss ss sd rb rb rb _ (fun s => s.reg)
    (fun _ _ x _ => x) (fun s => rfl) (fun s => rfl)
    (fun s x _ _ => rfl) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) st a b bs bs bd b b b ha hb hs hs hd hb hb hb
    (fun x h1 h2 => (hT x h1 (by omega)).1) (hT 100 (by omega) (by omega)).2
    (hT 101 (by omega) (by omega)).2
  · intro i hi j hj
    show _ = memA _ _ _ _ _
    rw [memA_disj _ _ a b bd _ (by have := lin_lt hi hj; omega) _ (src_out a b a b bs bd hdisj i j hi hj)]
    exact wr_addr a b st.mem bd _ ⟨i, hi⟩ ⟨j, hj⟩
  · intro x hx; exact wr_cover a b _ _ _ x hx
theorem copyB_wf (ra rb ss sd : ℕ) (hp : ra < 100 ∧ rb < 100 ∧ ss < 100 ∧ sd < 100) : (copyB (F := F) ra rb ss sd).WF :=
  mapProg_wf _ _ _ _ _ _ _ _ _ trivial rfl (by omega) (by omega)
theorem copyB_wI (ra rb ss sd : ℕ) : (copyB (F := F) ra rb ss sd).wI ⊆ Finset.Ico 100 120 := by
  rw [copyB, mapProg_wI]; intro x; simp [Stmt.wI]; omega
theorem copyB_okC (ra rb ss sd : ℕ) (C : Finset ℕ) (hC : ∀ x ∈ C, x < 100) (h_ra : ra ∈ C) (h_rb : rb ∈ C) :
    (copyB (F := F) ra rb ss sd).OkC C :=
  mapProg_okC _ _ _ _ _ _ _ _ _ C hC h_ra h_rb trivial
theorem copyB_tub (ra rb ss sd : ℕ) (T : ℕ → ℝ) (env : ℕ → ℕ) :
    (copyB (F := F) ra rb ss sd).tub T env ≤ 20 * ((env ra : ℝ) + 1) * ((env rb : ℝ) + 1) :=
  mapProg_tub_le _ _ _ _ _ _ _ _ _ T env (by simp [Stmt.tub])
noncomputable def addB (ra rb s1 s2 sd : ℕ) : Stmt F := mapProg ra rb s1 s2 sd rb rb rb (.ins (.add 100 100 101))
theorem addB_spec (I : InversionOracle F) (ra rb s1 s2 sd : ℕ) (hp : ra < 100 ∧ rb < 100 ∧ s1 < 100 ∧ s2 < 100 ∧ sd < 100)
    (st : AS F) (a b : ℕ) (b1 b2 bd : ℤ) (ha : st.ireg ra = a) (hb : st.ireg rb = b) (h1 : st.ireg s1 = b1)
    (h2 : st.ireg s2 = b2) (hd : st.ireg sd = bd)
    (hT : TZ 100 120 st)
    (hdisj1 : Disj b1 (a * b) bd (a * b)) (hdisj2 : Disj b2 (a * b) bd (a * b)) :
    evalA I (addB ra rb s1 s2 sd) st = PMF.pure { st with mem := wr a b st.mem bd (rd a b st.mem b1 + rd a b st.mem b2) } := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := hp
  apply mapProg_spec I ra rb s1 s2 sd rb rb rb _ (fun s => Function.update s.reg 100 (s.reg 100 + s.reg 101))
    (fun _ _ x y => x + y) (fun s => rfl) (fun s => by simp)
    (fun s x hx _ => by simp [Function.update_of_ne hx]) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) st a b b1 b2 bd b b b ha hb h1 h2 hd hb hb hb
    (fun x h1 h2 => (hT x h1 (by omega)).1) (hT 100 (by omega) (by omega)).2
    (hT 101 (by omega) (by omega)).2
  · intro i hi j hj
    show _ = memA _ _ _ _ _ + memA _ _ _ _ _
    have hk : i * b + j ≤ a * b := by have := lin_lt hi hj; omega
    rw [memA_disj _ _ a b bd _ hk _ (src_out a b a b b1 bd hdisj1 i j hi hj),
      memA_disj _ _ a b bd _ hk _ (src_out a b a b b2 bd hdisj2 i j hi hj)]
    exact wr_addr a b st.mem bd _ ⟨i, hi⟩ ⟨j, hj⟩
  · intro x hx; exact wr_cover a b _ _ _ x hx
theorem addB_wf (ra rb s1 s2 sd : ℕ) (hp : ra < 100 ∧ rb < 100 ∧ s1 < 100 ∧ s2 < 100 ∧ sd < 100) : (addB (F := F) ra rb s1 s2 sd).WF :=
  mapProg_wf _ _ _ _ _ _ _ _ _ rfl rfl (by omega) (by omega)
theorem addB_wI (ra rb s1 s2 sd : ℕ) : (addB (F := F) ra rb s1 s2 sd).wI ⊆ Finset.Ico 100 120 := by
  rw [addB, mapProg_wI]; intro x; simp [Stmt.wI, insWI]; omega
theorem addB_okC (ra rb s1 s2 sd : ℕ) (C : Finset ℕ) (hC : ∀ x ∈ C, x < 100) (h_ra : ra ∈ C) (h_rb : rb ∈ C) :
    (addB (F := F) ra rb s1 s2 sd).OkC C :=
  mapProg_okC _ _ _ _ _ _ _ _ _ C hC h_ra h_rb (by simp [Stmt.OkC, insWI])
theorem addB_tub (ra rb s1 s2 sd : ℕ) (T : ℕ → ℝ) (env : ℕ → ℕ) :
    (addB (F := F) ra rb s1 s2 sd).tub T env ≤ 20 * ((env ra : ℝ) + 1) * ((env rb : ℝ) + 1) :=
  mapProg_tub_le _ _ _ _ _ _ _ _ _ T env (by simp [Stmt.tub])
noncomputable def subB (ra rb s1 s2 sd : ℕ) : Stmt F := mapProg ra rb s1 s2 sd rb rb rb (.ins (.sub 100 100 101))
theorem subB_spec (I : InversionOracle F) (ra rb s1 s2 sd : ℕ) (hp : ra < 100 ∧ rb < 100 ∧ s1 < 100 ∧ s2 < 100 ∧ sd < 100)
    (st : AS F) (a b : ℕ) (b1 b2 bd : ℤ) (ha : st.ireg ra = a) (hb : st.ireg rb = b) (h1 : st.ireg s1 = b1)
    (h2 : st.ireg s2 = b2) (hd : st.ireg sd = bd)
    (hT : TZ 100 120 st)
    (hdisj1 : Disj b1 (a * b) bd (a * b)) (hdisj2 : Disj b2 (a * b) bd (a * b)) :
    evalA I (subB ra rb s1 s2 sd) st = PMF.pure { st with mem := wr a b st.mem bd (rd a b st.mem b1 - rd a b st.mem b2) } := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := hp
  apply mapProg_spec I ra rb s1 s2 sd rb rb rb _ (fun s => Function.update s.reg 100 (s.reg 100 - s.reg 101))
    (fun _ _ x y => x - y) (fun s => rfl) (fun s => by simp)
    (fun s x hx _ => by simp [Function.update_of_ne hx]) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) st a b b1 b2 bd b b b ha hb h1 h2 hd hb hb hb
    (fun x h1 h2 => (hT x h1 (by omega)).1) (hT 100 (by omega) (by omega)).2
    (hT 101 (by omega) (by omega)).2
  · intro i hi j hj
    show _ = memA _ _ _ _ _ - memA _ _ _ _ _
    have hk : i * b + j ≤ a * b := by have := lin_lt hi hj; omega
    rw [memA_disj _ _ a b bd _ hk _ (src_out a b a b b1 bd hdisj1 i j hi hj),
      memA_disj _ _ a b bd _ hk _ (src_out a b a b b2 bd hdisj2 i j hi hj)]
    exact wr_addr a b st.mem bd _ ⟨i, hi⟩ ⟨j, hj⟩
  · intro x hx; exact wr_cover a b _ _ _ x hx
theorem subB_wf (ra rb s1 s2 sd : ℕ) (hp : ra < 100 ∧ rb < 100 ∧ s1 < 100 ∧ s2 < 100 ∧ sd < 100) : (subB (F := F) ra rb s1 s2 sd).WF :=
  mapProg_wf _ _ _ _ _ _ _ _ _ rfl rfl (by omega) (by omega)
theorem subB_wI (ra rb s1 s2 sd : ℕ) : (subB (F := F) ra rb s1 s2 sd).wI ⊆ Finset.Ico 100 120 := by
  rw [subB, mapProg_wI]; intro x; simp [Stmt.wI, insWI]; omega
theorem subB_okC (ra rb s1 s2 sd : ℕ) (C : Finset ℕ) (hC : ∀ x ∈ C, x < 100) (h_ra : ra ∈ C) (h_rb : rb ∈ C) :
    (subB (F := F) ra rb s1 s2 sd).OkC C :=
  mapProg_okC _ _ _ _ _ _ _ _ _ C hC h_ra h_rb (by simp [Stmt.OkC, insWI])
theorem subB_tub (ra rb s1 s2 sd : ℕ) (T : ℕ → ℝ) (env : ℕ → ℕ) :
    (subB (F := F) ra rb s1 s2 sd).tub T env ≤ 20 * ((env ra : ℝ) + 1) * ((env rb : ℝ) + 1) :=
  mapProg_tub_le _ _ _ _ _ _ _ _ _ T env (by simp [Stmt.tub])
def idOp : Stmt F :=
  .seq (.ins (.const 101 0)) <| .seq (.ifLe 100 101 (.ifLe 101 100 (.ins (.const 101 1)) .skip) .skip)
    (.ins (.sub 100 101 100))
theorem idOp_eval (I : InversionOracle F) (s : AS F) :
    evalA I idOp s = PMF.pure { s with reg := (Function.update (Function.update s.reg 101
      (if s.ireg 100 = s.ireg 101 then 1 else 0))
      100 ((if s.ireg 100 = s.ireg 101 then 1 else 0) - s.reg 100)) } := by
  simp only [idOp, evalA_seq, evalA_ins, basicA, PMF.pure_bind, evalA_ifLe, evalA_skip]
  by_cases h1 : s.ireg 100 ≤ s.ireg 101
  · by_cases h2 : s.ireg 101 ≤ s.ireg 100
    · have he : s.ireg 100 = s.ireg 101 := le_antisymm h1 h2
      simp only [if_pos h1, if_pos h2, PMF.pure_bind, if_pos he, evalA_ins, basicA]
      congr 2
      all_goals (funext x; simp [Function.update_apply])
    · have he : s.ireg 100 ≠ s.ireg 101 := fun e => h2 (e ▸ le_refl _)
      simp only [if_pos h1, if_neg h2, PMF.pure_bind, if_neg he, evalA_ins, basicA]
      congr 2
      all_goals (funext x; simp [Function.update_apply])
  · have he : s.ireg 100 ≠ s.ireg 101 := fun e => h1 (e ▸ le_refl _)
    simp only [if_neg h1, PMF.pure_bind, if_neg he, evalA_ins, basicA]
    congr 2
    all_goals (funext x; simp [Function.update_apply])
noncomputable def idSubB (ra ss sd : ℕ) : Stmt F := mapProg ra ra ss ss sd ra ra ra idOp
theorem idSubB_spec (I : InversionOracle F) (ra ss sd : ℕ) (hp : ra < 100 ∧ ss < 100 ∧ sd < 100)
    (st : AS F) (a : ℕ) (bs bd : ℤ) (ha : st.ireg ra = a) (hs : st.ireg ss = bs) (hd : st.ireg sd = bd)
    (hT : TZ 100 120 st)
    (hdisj : Disj bs (a * a) bd (a * a)) :
    evalA I (idSubB ra ss sd) st = PMF.pure { st with mem := wr a a st.mem bd (1 - rd a a st.mem bs) } := by
  obtain ⟨p1, p2, p3⟩ := hp
  apply mapProg_spec I ra ra ss ss sd ra ra ra _ (fun s => Function.update (Function.update s.reg 101
      (if s.ireg 100 = s.ireg 101 then 1 else 0))
      100 ((if s.ireg 100 = s.ireg 101 then 1 else 0) - s.reg 100))
    (fun i j x _ => (if i = j then 1 else 0) - x) (idOp_eval I) (fun s => by simp)
    (fun s x hx hx' => by simp [Function.update_of_ne hx, Function.update_of_ne hx'])
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) st a a bs bs bd a a a ha ha hs hs hd ha ha ha
    (fun x h1 h2 => (hT x h1 (by omega)).1) (hT 100 (by omega) (by omega)).2
    (hT 101 (by omega) (by omega)).2
  · intro i hi j hj
    show _ = (if (i : ℤ) = j then 1 else 0) - memA _ _ _ _ _
    rw [memA_disj _ _ a a bd _ (by have := lin_lt hi hj; omega) _ (src_out a a a a bs bd hdisj i j hi hj)]
    rw [wr_addr a a st.mem bd _ ⟨i, hi⟩ ⟨j, hj⟩]
    simp [Matrix.one_apply, rd, Fin.ext_iff]
  · intro x hx; exact wr_cover a a _ _ _ x hx
theorem idSubB_wf (ra ss sd : ℕ) (hp : ra < 100 ∧ ss < 100 ∧ sd < 100) : (idSubB (F := F) ra ss sd).WF :=
  mapProg_wf _ _ _ _ _ _ _ _ _ (by simp [idOp, Stmt.WF, insBasic]) (by simp [idOp, Stmt.wI, insWI])
    (by omega) (by omega)
theorem idSubB_wI (ra ss sd : ℕ) : (idSubB (F := F) ra ss sd).wI ⊆ Finset.Ico 100 120 := by
  rw [idSubB, mapProg_wI]; intro x; simp [idOp, Stmt.wI, insWI]; omega
theorem idSubB_okC (ra ss sd : ℕ) (C : Finset ℕ) (hC : ∀ x ∈ C, x < 100) (h_ra : ra ∈ C) :
    (idSubB (F := F) ra ss sd).OkC C :=
  mapProg_okC _ _ _ _ _ _ _ _ _ C hC h_ra h_ra (by simp [idOp, Stmt.OkC, insWI])
theorem idSubB_tub (ra ss sd : ℕ) (T : ℕ → ℝ) (env : ℕ → ℕ) :
    (idSubB (F := F) ra ss sd).tub T env ≤ 20 * ((env ra : ℝ) + 1) * ((env ra : ℝ) + 1) :=
  mapProg_tub_le _ _ _ _ _ _ _ _ _ T env (by simp [idOp, Stmt.tub]; norm_num)
noncomputable def sampleB (ra rb sd : ℕ) : Stmt F := smpProg ra rb sd
theorem sampleB_spec (I : InversionOracle F) (ra rb sd : ℕ) (hp : ra < 100 ∧ rb < 100 ∧ sd < 100)
    (st : AS F) (a b : ℕ) (bd : ℤ) (ha : st.ireg ra = a) (hb : st.ireg rb = b) (hd : st.ireg sd = bd)
    (hT : TZ 100 120 st) :
    evalA I (sampleB ra rb sd) st = (unifM a b).map fun M => { st with mem := wr a b st.mem bd M } :=
  smpProg_spec I ra rb sd hp st a b bd ha hb hd hT
theorem sampleB_wf (ra rb sd : ℕ) (hp : ra < 100 ∧ rb < 100 ∧ sd < 100) : (sampleB (F := F) ra rb sd).WF :=
  smpProg_wf ra rb sd hp.1 hp.2.1
theorem sampleB_wI (ra rb sd : ℕ) : (sampleB (F := F) ra rb sd).wI ⊆ Finset.Ico 100 120 :=
  smpProg_wI ra rb sd
theorem sampleB_okC (ra rb sd : ℕ) (C : Finset ℕ) (hC : ∀ x ∈ C, x < 100) (h_ra : ra ∈ C) (h_rb : rb ∈ C) :
    (sampleB (F := F) ra rb sd).OkC C :=
  smpProg_okC ra rb sd C hC h_ra h_rb
theorem sampleB_tub (ra rb sd : ℕ) (T : ℕ → ℝ) (env : ℕ → ℕ) :
    (sampleB (F := F) ra rb sd).tub T env ≤ 20 * ((env ra : ℝ) + 1) * ((env rb : ℝ) + 1) :=
  smpProg_tub ra rb sd T env
noncomputable def eqB (ra rb s1 s2 rf : ℕ) : Stmt F := eqProg ra rb s1 s2 rf
theorem eqB_spec (I : InversionOracle F) (ra rb s1 s2 rf : ℕ) (hp : ra < 100 ∧ rb < 100 ∧ s1 < 100 ∧ s2 < 100 ∧ (rf < 100 ∨ 120 ≤ rf))
    (st : AS F) (a b : ℕ) (b1 b2 : ℤ) (ha : st.ireg ra = a) (hb : st.ireg rb = b) (h1 : st.ireg s1 = b1)
    (h2 : st.ireg s2 = b2)
    (hT : TZ 100 120 st)
    (hrf : rf ≠ ra ∧ rf ≠ rb ∧ rf ≠ s1 ∧ rf ≠ s2) :
    evalA I (eqB ra rb s1 s2 rf) st = PMF.pure { st with ireg := (Function.update st.ireg rf
      (if rd a b st.mem b1 = rd a b st.mem b2 then 1 else 0)) } :=
  eqProg_spec I ra rb s1 s2 rf hp st a b b1 b2 ha hb h1 h2 hT
theorem eqB_wf (ra rb s1 s2 rf : ℕ) (hp : ra < 100 ∧ rb < 100 ∧ s1 < 100 ∧ s2 < 100 ∧ (rf < 100 ∨ 120 ≤ rf)) : (eqB (F := F) ra rb s1 s2 rf).WF :=
  eqProg_wf ra rb s1 s2 rf hp.1 hp.2.1
theorem eqB_wI (ra rb s1 s2 rf : ℕ) : (eqB (F := F) ra rb s1 s2 rf).wI ⊆ insert rf (Finset.Ico 100 120) :=
  eqProg_wI ra rb s1 s2 rf
theorem eqB_okC (ra rb s1 s2 rf : ℕ) (C : Finset ℕ) (hC : ∀ x ∈ C, x < 100) (h_ra : ra ∈ C) (h_rb : rb ∈ C) (h_rf : rf ∉ C) :
    (eqB (F := F) ra rb s1 s2 rf).OkC C :=
  eqProg_okC ra rb s1 s2 rf C hC h_ra h_rb h_rf
theorem eqB_tub (ra rb s1 s2 rf : ℕ) (T : ℕ → ℝ) (env : ℕ → ℕ) :
    (eqB (F := F) ra rb s1 s2 rf).tub T env ≤ 20 * ((env ra : ℝ) + 1) * ((env rb : ℝ) + 1) :=
  eqProg_tub ra rb s1 s2 rf T env
noncomputable def blockB (rn sA sB sC sD sd : ℕ) : Stmt F := blkProg rn sA sB sC sD sd
theorem blockB_spec (I : InversionOracle F) (rn sA sB sC sD sd : ℕ) (hp : rn < 100 ∧ sA < 100 ∧ sB < 100 ∧ sC < 100 ∧ sD < 100 ∧ sd < 100)
    (st : AS F) (n : ℕ) (bA bB bC bD bd : ℤ) (hn : st.ireg rn = n) (hA : st.ireg sA = bA) (hB : st.ireg sB = bB)
    (hC : st.ireg sC = bC) (hD : st.ireg sD = bD) (hd : st.ireg sd = bd)
    (hT : TZ 100 120 st)
    (hdA : Disj bA (n * n) bd ((2 * n) * (2 * n))) (hdB : Disj bB (n * n) bd ((2 * n) * (2 * n)))
    (hdC : Disj bC (n * n) bd ((2 * n) * (2 * n))) (hdD : Disj bD (n * n) bd ((2 * n) * (2 * n))) :
    evalA I (blockB rn sA sB sC sD sd) st = PMF.pure { st with mem := (wr (2 * n) (2 * n) st.mem bd
      (blockMat (rd n n st.mem bA) (rd n n st.mem bB) (rd n n st.mem bC) (rd n n st.mem bD))) } :=
  blkProg_spec I rn sA sB sC sD sd hp st n bA bB bC bD bd hn hA hB hC hD hd hT hdA hdB hdC hdD
theorem blockB_wf (rn sA sB sC sD sd : ℕ) (hp : rn < 100 ∧ sA < 100 ∧ sB < 100 ∧ sC < 100 ∧ sD < 100 ∧ sd < 100) : (blockB (F := F) rn sA sB sC sD sd).WF :=
  blkProg_wf rn sA sB sC sD sd hp.1
theorem blockB_wI (rn sA sB sC sD sd : ℕ) : (blockB (F := F) rn sA sB sC sD sd).wI ⊆ Finset.Ico 100 120 :=
  blkProg_wI rn sA sB sC sD sd
theorem blockB_okC (rn sA sB sC sD sd : ℕ) (C : Finset ℕ) (hC : ∀ x ∈ C, x < 100) (h_rn : rn ∈ C) :
    (blockB (F := F) rn sA sB sC sD sd).OkC C :=
  blkProg_okC rn sA sB sC sD sd C hC h_rn
theorem blockB_tub (rn sA sB sC sD sd : ℕ) (T : ℕ → ℝ) (env : ℕ → ℕ) :
    (blockB (F := F) rn sA sB sC sD sd).tub T env ≤ 40 * ((env rn : ℝ) + 1) * ((env rn : ℝ) + 1) :=
  blkProg_tub rn sA sB sC sD sd T env
noncomputable def ulB (rn ss sd : ℕ) : Stmt F :=
  .seq (.ins (.iadd 106 rn rn)) (.seq (mapProg rn rn ss ss sd 106 106 rn .skip) (.ins (.iset0 106)))
theorem ulB_spec (I : InversionOracle F) (rn ss sd : ℕ) (hp : rn < 100 ∧ ss < 100 ∧ sd < 100)
    (st : AS F) (n : ℕ) (bs bd : ℤ) (hn : st.ireg rn = n) (hs : st.ireg ss = bs) (hd : st.ireg sd = bd)
    (hT : TZ 100 120 st)
    (hdisj : Disj bs ((2 * n) * (2 * n)) bd (n * n)) :
    evalA I (ulB rn ss sd) st = PMF.pure { st with mem := wr n n st.mem bd (upperLeft (rd (2 * n) (2 * n) st.mem bs)) } := by
  obtain ⟨p1, p2, p3⟩ := hp
  simp only [ulB, evalA_seq, evalA_ins, basicA, PMF.pure_bind]
  have h6 : (Function.update st.ireg 106 (st.ireg rn + st.ireg rn)) 106 = ((2 * n : ℕ) : ℤ) := by
    simp [hn]; ring
  have key := mapProg_spec I rn rn ss ss sd 106 106 rn .skip (fun s => s.reg)
    (fun _ _ x _ => x) (fun s => rfl) (fun s => rfl)
    (fun s x _ _ => rfl) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    ⟨st.reg, Function.update st.ireg 106 (st.ireg rn + st.ireg rn), st.mem⟩ n n bs bs bd
    ((2 * n : ℕ) : ℤ) ((2 * n : ℕ) : ℤ) n
    (by simp [Function.update_of_ne (show rn ≠ 106 by omega), hn])
    (by simp [Function.update_of_ne (show rn ≠ 106 by omega), hn])
    (by simp [Function.update_of_ne (show ss ≠ 106 by omega), hs])
    (by simp [Function.update_of_ne (show ss ≠ 106 by omega), hs])
    (by simp [Function.update_of_ne (show sd ≠ 106 by omega), hd]) h6 h6
    (by simp [Function.update_of_ne (show rn ≠ 106 by omega), hn])
    (fun x h1 h2 => by simp [Function.update_of_ne (show x ≠ 106 by omega), (hT x h1 (by omega)).1])
    (hT 100 (by omega) (by omega)).2 (hT 101 (by omega) (by omega)).2
    (wr n n st.mem bd (upperLeft (rd (2 * n) (2 * n) st.mem bs)))
    (by
      intro i hi j hj
      show _ = memA _ _ _ _ _
      rw [memA_disj _ _ n n bd _ (by have := lin_lt hi hj; omega) _ (by
        have := src_out (2 * n) (2 * n) n n bs bd hdisj i j (by omega) (by omega)
        exact this)]
      rw [wr_addr n n st.mem bd _ ⟨i, hi⟩ ⟨j, hj⟩]
      simp [upperLeft, rd])
    (fun x hx => wr_cover n n _ _ _ x hx)
  rw [key, PMF.pure_bind, evalA_ins]
  simp only [basicA]
  congr 1
  apply AS_ext
  · rfl
  · funext x
    by_cases hx : x = 106
    · subst hx; simp [(hT 106 (by omega) (by omega)).1]
    · simp [Function.update_of_ne hx]
  · rfl
theorem ulB_wf (rn ss sd : ℕ) (hp : rn < 100 ∧ ss < 100 ∧ sd < 100) : (ulB (F := F) rn ss sd).WF :=
  ⟨rfl, mapProg_wf _ _ _ _ _ _ _ _ _ trivial rfl (by omega) (by omega), rfl⟩
theorem ulB_wI (rn ss sd : ℕ) : (ulB (F := F) rn ss sd).wI ⊆ Finset.Ico 100 120 := by
  simp only [ulB, Stmt.wI, mapProg_wI]; intro x; simp [Stmt.wI, insWI]; omega
theorem ulB_okC (rn ss sd : ℕ) (C : Finset ℕ) (hC : ∀ x ∈ C, x < 100) (h_rn : rn ∈ C) :
    (ulB (F := F) rn ss sd).OkC C := by
  have h : (106 : ℕ) ∉ C := fun hc => by have := hC _ hc; omega
  refine ⟨?_, mapProg_okC _ _ _ _ _ _ _ _ _ C hC h_rn h_rn trivial, ?_⟩ <;> simp [Stmt.OkC, insWI, h]
theorem ulB_tub (rn ss sd : ℕ) (T : ℕ → ℝ) (env : ℕ → ℕ) :
    (ulB (F := F) rn ss sd).tub T env ≤ 20 * ((env rn : ℝ) + 1) * ((env rn : ℝ) + 1) := by
  simp only [ulB, Stmt.tub, mapProg_tub]
  have h1 : (0 : ℝ) ≤ env rn := by positivity
  nlinarith [mul_nonneg h1 h1]
end ZamirInversion581.Mult.ZI
end


