-- Prove2me | Definitions.hex_f7.hex_af.Def_ZI581_BLK1
-- name    : ZI581_BLK1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T06:08:08.812501+00:00
-- url     : https://prove2.me/theorems/f7afe586-9aa0-4eed-9b01-a6fe56171e91
-- title:
--   Zamir reduction library: BLK1
-- statement:
--   Library chunk: verified machine blocks for matrix multiplication (triple loop) and a generic entrywise matrix loop, with exact semantics and cost bounds.
-- source:
--   Or Zamir, Worst-Case to Average-Case Reductions for Basic Linear Algebra (STOC 2027 submission #581), Section 2 (Proposition 2.1, Lemmas 2.2-2.5, Theorem 1.1)

import Definitions.hex_75.hex_e7.Def_ZI581_HL

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def Det (I : InversionOracle F) (s : Stmt F) (σ : AS F) (Q : AS F → Prop) : Prop :=
  ∃ τ, evalA I s σ = PMF.pure τ ∧ Q τ
theorem Det.seq {I : InversionOracle F} {s t : Stmt F} {σ : AS F} {Q : AS F → Prop}
    (h : Det I s σ (fun τ => Det I t τ Q)) : Det I (Stmt.seq s t) σ Q := by
  obtain ⟨τ, h1, τ', h2, hq⟩ := h
  exact ⟨τ', by simp only [evalA, h1, PMF.pure_bind, h2], hq⟩
theorem Det.skip {I : InversionOracle F} {σ : AS F} {Q : AS F → Prop} (h : Q σ) :
    Det I Stmt.skip σ Q := ⟨σ, rfl, h⟩
theorem Det.mono {I : InversionOracle F} {s : Stmt F} {σ : AS F} {Q Q' : AS F → Prop}
    (h : Det I s σ Q) (hQ : ∀ τ, Q τ → Q' τ) : Det I s σ Q' := by
  obtain ⟨τ, h1, hq⟩ := h; exact ⟨τ, h1, hQ τ hq⟩
theorem Det.const {I : InversionOracle F} {d : ℕ} {c : F} {σ : AS F} {Q : AS F → Prop}
    (h : Q { σ with reg := Function.update σ.reg d c }) : Det I (Stmt.ins (.const d c)) σ Q :=
  ⟨_, rfl, h⟩
theorem Det.add {I : InversionOracle F} {d a b : ℕ} {σ : AS F} {Q : AS F → Prop}
    (h : Q { σ with reg := Function.update σ.reg d (σ.reg a + σ.reg b) }) :
    Det I (Stmt.ins (.add d a b)) σ Q := ⟨_, rfl, h⟩
theorem Det.mul {I : InversionOracle F} {d a b : ℕ} {σ : AS F} {Q : AS F → Prop}
    (h : Q { σ with reg := Function.update σ.reg d (σ.reg a * σ.reg b) }) :
    Det I (Stmt.ins (.mul d a b)) σ Q := ⟨_, rfl, h⟩
theorem Det.load {I : InversionOracle F} {d i : ℕ} {σ : AS F} {Q : AS F → Prop}
    (h : Q { σ with reg := Function.update σ.reg d (σ.mem (σ.ireg i)) }) :
    Det I (Stmt.ins (.load d i)) σ Q := ⟨_, rfl, h⟩
theorem Det.store {I : InversionOracle F} {i a : ℕ} {σ : AS F} {Q : AS F → Prop}
    (h : Q { σ with mem := Function.update σ.mem (σ.ireg i) (σ.reg a) }) :
    Det I (Stmt.ins (.store i a)) σ Q := ⟨_, rfl, h⟩
theorem Det.iset0 {I : InversionOracle F} {d : ℕ} {σ : AS F} {Q : AS F → Prop}
    (h : Q { σ with ireg := Function.update σ.ireg d 0 }) :
    Det I (Stmt.ins (.iset0 d)) σ Q := ⟨_, rfl, h⟩
theorem Det.icopy {I : InversionOracle F} {d a : ℕ} {σ : AS F} {Q : AS F → Prop}
    (h : Q { σ with ireg := Function.update σ.ireg d (σ.ireg a) }) :
    Det I (Stmt.ins (.icopy d a)) σ Q := ⟨_, rfl, h⟩
theorem Det.iinc {I : InversionOracle F} {d : ℕ} {σ : AS F} {Q : AS F → Prop}
    (h : Q { σ with ireg := Function.update σ.ireg d (σ.ireg d + 1) }) :
    Det I (Stmt.ins (.iinc d)) σ Q := ⟨_, rfl, h⟩
theorem Det.iadd {I : InversionOracle F} {d a b : ℕ} {σ : AS F} {Q : AS F → Prop}
    (h : Q { σ with ireg := Function.update σ.ireg d (σ.ireg a + σ.ireg b) }) :
    Det I (Stmt.ins (.iadd d a b)) σ Q := ⟨_, rfl, h⟩
theorem loopA_det (f : AS F → PMF (AS F)) (i : ℕ) (Inv : ℕ → AS F → Prop) (N : ℕ)
    (hstep : ∀ n < N, ∀ σ, Inv n σ → ∃ τ, f σ = PMF.pure τ ∧
      Inv (n + 1) { τ with ireg := Function.update τ.ireg i (τ.ireg i + 1) }) :
    ∀ m n σ, n + m = N → Inv n σ → ∃ τ, loopA f i m σ = PMF.pure τ ∧ Inv N τ := by
  intro m
  induction m with
  | zero => intro n σ hn h; exact ⟨σ, rfl, by simpa [← hn] using h⟩
  | succ m ih =>
    intro n σ hn h
    obtain ⟨τ, h1, h2⟩ := hstep n (by omega) σ h
    obtain ⟨τ', h3, h4⟩ := ih (n + 1) _ (by omega) h2
    exact ⟨τ', by simp only [loopA, h1, PMF.pure_bind, h3], h4⟩
theorem Det.forUp {I : InversionOracle F} {i lim : ℕ} {body : Stmt F} {σ : AS F}
    {Q : AS F → Prop} (Inv : ℕ → AS F → Prop) (N : ℕ) (hN : σ.ireg lim = (N : ℤ))
    (h0 : Inv 0 { σ with ireg := Function.update σ.ireg i 0 })
    (hstep : ∀ n < N, ∀ σ, Inv n σ →
      Det I body σ (fun τ => Inv (n + 1) { τ with ireg := Function.update τ.ireg i (τ.ireg i + 1) }))
    (hpost : ∀ τ, Inv N τ → Q τ) : Det I (Stmt.forUp i lim body) σ Q := by
  obtain ⟨τ, h1, h2⟩ := loopA_det (evalA I body) i Inv N hstep N 0 _ (by omega) h0
  refine ⟨τ, ?_, hpost τ h2⟩
  simp only [evalA, hN, Int.toNat_natCast]
  exact h1
theorem wr_rd_self (a b : ℕ) (mem : ℤ → F) (base : ℤ) : wr a b mem base (rd a b mem base) = mem := by
  classical
  funext x
  by_cases hex : ∃ p : Fin a × Fin b, base + (b : ℤ) * (p.1 : ℤ) + (p.2 : ℤ) = x
  · obtain ⟨p, rfl⟩ := hex
    rw [wr_addr]; rfl
  · simp only [wr, dif_neg hex]
theorem wr_addr' (a b : ℕ) (mem : ℤ → F) (base : ℤ) (M : Matrix (Fin a) (Fin b) F) (i j : ℕ)
    (hi : i < a) (hj : j < b) : wr a b mem base M (base + (b : ℤ) * (i : ℤ) + (j : ℤ)) = M ⟨i, hi⟩ ⟨j, hj⟩ :=
  wr_addr a b mem base M ⟨i, hi⟩ ⟨j, hj⟩
theorem wr_eq_of (a b : ℕ) (mem : ℤ → F) (base : ℤ) (M M' : Matrix (Fin a) (Fin b) F) (x : ℤ)
    (h : ∀ p : Fin a × Fin b, base + (b : ℤ) * (p.1 : ℤ) + (p.2 : ℤ) = x → M p.1 p.2 = M' p.1 p.2) :
    wr a b mem base M x = wr a b mem base M' x := by
  classical
  by_cases hex : ∃ p : Fin a × Fin b, base + (b : ℤ) * (p.1 : ℤ) + (p.2 : ℤ) = x
  · obtain ⟨p, rfl⟩ := hex
    rw [wr_addr, wr_addr]; exact h p rfl
  · simp only [wr, dif_neg hex]
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def fmKBody (rc : ℕ) : Stmt F :=
  .seq (.ins (.load 101 106)) (.seq (.ins (.load 102 107)) (.seq (.ins (.mul 101 101 102))
    (.seq (.ins (.add 100 100 101)) (.seq (.ins (.iinc 106)) (.ins (.iadd 107 107 rc))))))
def fmJBody (rb rc : ℕ) : Stmt F :=
  .seq (.ins (.const 100 0)) (.seq (.ins (.icopy 106 103)) (.seq (.ins (.icopy 107 104))
    (.seq (.forUp 102 rb (fmKBody rc)) (.seq (.ins (.store 105 100))
      (.seq (.ins (.iinc 105)) (.ins (.iinc 104)))))))
def fmIBody (rb rc s2 : ℕ) : Stmt F :=
  .seq (.ins (.icopy 104 s2)) (.seq (.forUp 101 rc (fmJBody rb rc)) (.ins (.iadd 103 103 rb)))
def fmClean : Stmt F :=
  .seq (.ins (.iset0 100)) (.seq (.ins (.iset0 101)) (.seq (.ins (.iset0 102))
    (.seq (.ins (.iset0 103)) (.seq (.ins (.iset0 104)) (.seq (.ins (.iset0 105))
      (.seq (.ins (.iset0 106)) (.seq (.ins (.iset0 107))
        (.seq (.ins (.const 100 0)) (.seq (.ins (.const 101 0)) (.ins (.const 102 0)))))))))))
def fmProg (ra rb rc s1 s2 sd : ℕ) : Stmt F :=
  .seq (.ins (.icopy 103 s1)) (.seq (.ins (.icopy 105 sd))
    (.seq (.forUp 100 ra (fmIBody rb rc s2)) fmClean))
def FmFr (st σ : AS F) : Prop :=
  (∀ x, (x < 100 ∨ 108 ≤ x) → σ.ireg x = st.ireg x) ∧ (∀ x, (x < 100 ∨ 103 ≤ x) → σ.reg x = st.reg x)
noncomputable def FmW (st : AS F) (a b c : ℕ) (b1 b2 bd : ℤ) (n : ℕ) : ℤ → F :=
  wr a c st.mem bd (fun i j => if c * (i : ℕ) + (j : ℕ) < n then
    (rd a b st.mem b1 * rd b c st.mem b2) i j else rd a c st.mem bd i j)
def FmG (st : AS F) (b c : ℕ) (b1 b2 : ℤ) (i j t : ℕ) : F :=
  st.mem (b1 + (b : ℤ) * (i : ℤ) + (t : ℤ)) * st.mem (b2 + (c : ℤ) * (t : ℤ) + (j : ℤ))
def FmIK (st : AS F) (a b c : ℕ) (b1 b2 bd : ℤ) (i j kk : ℕ) (σ : AS F) : Prop :=
  σ.mem = FmW st a b c b1 b2 bd (c * i + j) ∧ FmFr st σ ∧
  σ.ireg 103 = b1 + (b : ℤ) * (i : ℤ) ∧ σ.ireg 104 = b2 + (j : ℤ) ∧
  σ.ireg 105 = bd + (c : ℤ) * (i : ℤ) + (j : ℤ) ∧
  σ.ireg 106 = b1 + (b : ℤ) * (i : ℤ) + (kk : ℤ) ∧ σ.ireg 107 = b2 + (c : ℤ) * (kk : ℤ) + (j : ℤ) ∧
  σ.reg 100 = ∑ t ∈ Finset.range kk, FmG st b c b1 b2 i j t
def FmIJ (st : AS F) (a b c : ℕ) (b1 b2 bd : ℤ) (i jj : ℕ) (σ : AS F) : Prop :=
  σ.mem = FmW st a b c b1 b2 bd (c * i + jj) ∧ FmFr st σ ∧
  σ.ireg 103 = b1 + (b : ℤ) * (i : ℤ) ∧ σ.ireg 104 = b2 + (jj : ℤ) ∧
  σ.ireg 105 = bd + (c : ℤ) * (i : ℤ) + (jj : ℤ)
def FmII (st : AS F) (a b c : ℕ) (b1 b2 bd : ℤ) (ii : ℕ) (σ : AS F) : Prop :=
  σ.mem = FmW st a b c b1 b2 bd (c * ii) ∧ FmFr st σ ∧
  σ.ireg 103 = b1 + (b : ℤ) * (ii : ℤ) ∧ σ.ireg 105 = bd + (c : ℤ) * (ii : ℤ)
theorem FmW_A (st : AS F) (a b c : ℕ) (b1 b2 bd : ℤ) (n : ℕ) (hdisj1 : Disj b1 (a * b) bd (a * c))
    (i k : ℕ) (hi : i < a) (hk : k < b) :
    FmW st a b c b1 b2 bd n (b1 + (b : ℤ) * (i : ℤ) + (k : ℤ)) = st.mem (b1 + (b : ℤ) * (i : ℤ) + (k : ℤ)) := by
  have := congrFun (congrFun (rd_wr_disj a c a b st.mem bd b1 (fun i j => if c * (i : ℕ) + (j : ℕ) < n then
    (rd a b st.mem b1 * rd b c st.mem b2) i j else rd a c st.mem bd i j) hdisj1) ⟨i, hi⟩) ⟨k, hk⟩
  unfold FmW; exact this
theorem FmW_B (st : AS F) (a b c : ℕ) (b1 b2 bd : ℤ) (n : ℕ) (hdisj2 : Disj b2 (b * c) bd (a * c))
    (k j : ℕ) (hk : k < b) (hj : j < c) :
    FmW st a b c b1 b2 bd n (b2 + (c : ℤ) * (k : ℤ) + (j : ℤ)) = st.mem (b2 + (c : ℤ) * (k : ℤ) + (j : ℤ)) := by
  have := congrFun (congrFun (rd_wr_disj a c b c st.mem bd b2 (fun i j => if c * (i : ℕ) + (j : ℕ) < n then
    (rd a b st.mem b1 * rd b c st.mem b2) i j else rd a c st.mem bd i j) hdisj2) ⟨k, hk⟩) ⟨j, hj⟩
  unfold FmW; exact this
theorem FmG_sum (st : AS F) (b c : ℕ) (b1 b2 : ℤ) (a i j : ℕ) (hi : i < a) (hj : j < c) :
    ∑ t ∈ Finset.range b, FmG st b c b1 b2 i j t = (rd a b st.mem b1 * rd b c st.mem b2) ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
  rfl
theorem FmW_zero (st : AS F) (a b c : ℕ) (b1 b2 bd : ℤ) : FmW st a b c b1 b2 bd 0 = st.mem := by
  have : (fun (i : Fin a) (j : Fin c) => if c * (i : ℕ) + (j : ℕ) < 0 then
    (rd a b st.mem b1 * rd b c st.mem b2) i j else rd a c st.mem bd i j) = rd a c st.mem bd := by
    funext i j; simp
  rw [FmW, this, wr_rd_self]
theorem FmW_full (st : AS F) (a b c : ℕ) (b1 b2 bd : ℤ) :
    FmW st a b c b1 b2 bd (c * a) = wr a c st.mem bd (rd a b st.mem b1 * rd b c st.mem b2) := by
  have : (fun (i : Fin a) (j : Fin c) => if c * (i : ℕ) + (j : ℕ) < c * a then
    (rd a b st.mem b1 * rd b c st.mem b2) i j else rd a c st.mem bd i j) = rd a b st.mem b1 * rd b c st.mem b2 := by
    funext i j
    have h1 : c * ((i : ℕ) + 1) ≤ c * a := Nat.mul_le_mul_left c i.isLt
    rw [if_pos (by have := j.isLt; rw [Nat.mul_add] at h1; omega)]
  rw [FmW, this]
theorem FmW_succ (st : AS F) (a b c : ℕ) (b1 b2 bd : ℤ) (i j : ℕ) (hi : i < a) (hj : j < c) :
    Function.update (FmW st a b c b1 b2 bd (c * i + j)) (bd + (c : ℤ) * (i : ℤ) + (j : ℤ))
      ((rd a b st.mem b1 * rd b c st.mem b2) ⟨i, hi⟩ ⟨j, hj⟩) = FmW st a b c b1 b2 bd (c * i + j + 1) := by
  funext x
  by_cases hx : x = bd + (c : ℤ) * (i : ℤ) + (j : ℤ)
  · subst hx
    rw [Function.update_self]
    unfold FmW
    exact ((wr_addr' a c st.mem bd _ i j hi hj).trans (if_pos (by simp only [Fin.val_mk]; omega))).symm
  · rw [Function.update_of_ne hx, FmW, FmW]
    apply wr_eq_of
    intro p hp
    have hne : c * (p.1 : ℕ) + (p.2 : ℕ) ≠ c * i + j := by
      intro h
      apply hx
      rw [← hp]
      have : ((c * (p.1 : ℕ) + (p.2 : ℕ) : ℕ) : ℤ) = ((c * i + j : ℕ) : ℤ) := by rw [h]
      push_cast at this
      linarith
    by_cases h1 : c * (p.1 : ℕ) + (p.2 : ℕ) < c * i + j
    · exact (if_pos h1).trans (if_pos (by omega)).symm
    · exact (if_neg h1).trans (if_neg (by omega)).symm
theorem fm_kstep (I : InversionOracle F) (st : AS F) (a b c : ℕ) (b1 b2 bd : ℤ) (rc : ℕ) (hrc : rc < 100)
    (hc : st.ireg rc = c) (hdisj1 : Disj b1 (a * b) bd (a * c)) (hdisj2 : Disj b2 (b * c) bd (a * c))
    (i j : ℕ) (hi : i < a) (hj : j < c) :
    ∀ n < b, ∀ σ, FmIK st a b c b1 b2 bd i j n σ →
      Det I (fmKBody rc) σ (fun τ => FmIK st a b c b1 b2 bd i j (n + 1)
        { τ with ireg := Function.update τ.ireg 102 (τ.ireg 102 + 1) }) := by
  intro n hn σ ⟨hm, hfr, h103, h104, h105, h106, h107, hacc⟩
  have hrc' : σ.ireg rc = c := by rw [hfr.1 rc (Or.inl hrc), hc]
  unfold fmKBody
  refine Det.seq (Det.load ?_)
  refine Det.seq (Det.load ?_)
  refine Det.seq (Det.mul ?_)
  refine Det.seq (Det.add ?_)
  refine Det.seq (Det.iinc ?_)
  refine Det.iadd ?_
  refine ⟨hm, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp (disch := omega) only [Function.update_of_ne]; exact hfr.1 x hx
  · intro x hx; simp (disch := omega) only [Function.update_of_ne]; exact hfr.2 x hx
  · simp [Function.update_apply, h103]
  · simp [Function.update_apply, h104]
  · simp [Function.update_apply, h105]
  · simp [Function.update_apply, h106]; ring
  · have hrc2 : rc ≠ 106 := by omega
    have hrc3 : rc ≠ 102 := by omega
    simp [Function.update_apply, h107, hrc2, hrc3, hrc']; ring
  · simp only [Function.update_apply]
    simp only [show (101 : ℕ) ≠ 100 by norm_num, show (102 : ℕ) ≠ 100 by norm_num,
      show (102 : ℕ) ≠ 101 by norm_num, if_true, if_false]
    rw [hm, h106, h107, FmW_A st a b c b1 b2 bd _ hdisj1 i n hi hn, FmW_B st a b c b1 b2 bd _ hdisj2 n j hn hj,
      hacc, Finset.sum_range_succ]
    rfl
theorem fm_jstep (I : InversionOracle F) (st : AS F) (a b c : ℕ) (b1 b2 bd : ℤ) (rb rc : ℕ) (hrb : rb < 100)
    (hrc : rc < 100) (hb : st.ireg rb = b) (hc : st.ireg rc = c)
    (hdisj1 : Disj b1 (a * b) bd (a * c)) (hdisj2 : Disj b2 (b * c) bd (a * c)) (i : ℕ) (hi : i < a) :
    ∀ n < c, ∀ σ, FmIJ st a b c b1 b2 bd i n σ →
      Det I (fmJBody rb rc) σ (fun τ => FmIJ st a b c b1 b2 bd i (n + 1)
        { τ with ireg := Function.update τ.ireg 101 (τ.ireg 101 + 1) }) := by
  intro n hn σ ⟨hm, hfr, h103, h104, h105⟩
  unfold fmJBody
  refine Det.seq (Det.const ?_)
  refine Det.seq (Det.icopy ?_)
  refine Det.seq (Det.icopy ?_)
  refine Det.seq (Det.forUp (FmIK st a b c b1 b2 bd i n) b ?_ ?_
    (fm_kstep I st a b c b1 b2 bd rc hrc hc hdisj1 hdisj2 i n hi hn) ?_)
  · have h1 : rb ≠ 107 := by omega
    have h2 : rb ≠ 106 := by omega
    simp [Function.update_apply, h1, h2, hfr.1 rb (Or.inl hrb), hb]
  · refine ⟨hm, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp (disch := omega) only [Function.update_of_ne]; exact hfr.1 x hx
    · intro x hx; simp (disch := omega) only [Function.update_of_ne]; exact hfr.2 x hx
    · simp [Function.update_apply, h103]
    · simp [Function.update_apply, h104]
    · simp [Function.update_apply, h105]
    · simp [Function.update_apply, h103]
    · simp [Function.update_apply, h104]
    · simp [Function.update_apply]
  · intro τ ⟨hm', hfr', h103', h104', h105', _, _, hacc'⟩
    refine Det.seq (Det.store ?_)
    refine Det.seq (Det.iinc ?_)
    refine Det.iinc ?_
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · show Function.update τ.mem (τ.ireg 105) (τ.reg 100) = FmW st a b c b1 b2 bd (c * i + n + 1)
      rw [hm', h105', hacc', FmG_sum st b c b1 b2 a i n hi hn, FmW_succ st a b c b1 b2 bd i n hi hn]
    · intro x hx; simp (disch := omega) only [Function.update_of_ne]; exact hfr'.1 x hx
    · intro x hx; exact hfr'.2 x hx
    · simp [Function.update_apply, h103']
    · simp [Function.update_apply, h104']; ring
    · simp [Function.update_apply, h105']; ring
theorem fm_istep (I : InversionOracle F) (st : AS F) (a b c : ℕ) (b1 b2 bd : ℤ) (rb rc s2 : ℕ) (hrb : rb < 100)
    (hrc : rc < 100) (hs2 : s2 < 100) (hb : st.ireg rb = b) (hc : st.ireg rc = c) (h2 : st.ireg s2 = b2)
    (hdisj1 : Disj b1 (a * b) bd (a * c)) (hdisj2 : Disj b2 (b * c) bd (a * c)) :
    ∀ n < a, ∀ σ, FmII st a b c b1 b2 bd n σ →
      Det I (fmIBody rb rc s2) σ (fun τ => FmII st a b c b1 b2 bd (n + 1)
        { τ with ireg := Function.update τ.ireg 100 (τ.ireg 100 + 1) }) := by
  intro n hn σ ⟨hm, hfr, h103, h105⟩
  unfold fmIBody
  refine Det.seq (Det.icopy ?_)
  refine Det.seq (Det.forUp (FmIJ st a b c b1 b2 bd n) c ?_ ?_
    (fm_jstep I st a b c b1 b2 bd rb rc hrb hrc hb hc hdisj1 hdisj2 n hn) ?_)
  · have h1 : rc ≠ 104 := by omega
    simp [Function.update_apply, h1, hfr.1 rc (Or.inl hrc), hc]
  · refine ⟨by simpa using hm, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro x hx; simp (disch := omega) only [Function.update_of_ne]; exact hfr.1 x hx
    · intro x hx; exact hfr.2 x hx
    · simp [Function.update_apply, h103]
    · simp [Function.update_apply, hfr.1 s2 (Or.inl hs2), h2]
    · simp [Function.update_apply, h105]
  · intro τ ⟨hm', hfr', h103', h104', h105'⟩
    refine Det.iadd ?_
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · show τ.mem = _
      rw [hm']; congr 1
    · intro x hx; simp (disch := omega) only [Function.update_of_ne]; exact hfr'.1 x hx
    · intro x hx; exact hfr'.2 x hx
    · have h1 : rb ≠ 103 := by omega
      simp [Function.update_apply, h103', h1, hfr'.1 rb (Or.inl hrb), hb]; ring
    · simp [Function.update_apply, h105']; ring
theorem fmProg_spec (I : InversionOracle F) (ra rb rc s1 s2 sd : ℕ)
    (hp : ra < 100 ∧ rb < 100 ∧ rc < 100 ∧ s1 < 100 ∧ s2 < 100 ∧ sd < 100)
    (st : AS F) (a b c : ℕ) (b1 b2 bd : ℤ) (ha : st.ireg ra = a) (hb : st.ireg rb = b) (hc : st.ireg rc = c)
    (h1 : st.ireg s1 = b1) (h2 : st.ireg s2 = b2) (hd : st.ireg sd = bd)
    (hT : TZ 100 120 st)
    (hdisj1 : Disj b1 (a * b) bd (a * c)) (hdisj2 : Disj b2 (b * c) bd (a * c)) :
    evalA I (fmProg ra rb rc s1 s2 sd) st =
      PMF.pure { st with mem := wr a c st.mem bd (rd a b st.mem b1 * rd b c st.mem b2) } := by
  obtain ⟨hra, hrb, hrc, hs1, hs2, hsd⟩ := hp
  suffices h : Det I (fmProg ra rb rc s1 s2 sd) st
      (fun τ => τ = { st with mem := wr a c st.mem bd (rd a b st.mem b1 * rd b c st.mem b2) }) by
    obtain ⟨τ, h, rfl⟩ := h; exact h
  unfold fmProg
  refine Det.seq (Det.icopy ?_)
  refine Det.seq (Det.icopy ?_)
  refine Det.seq (Det.forUp (FmII st a b c b1 b2 bd) a ?_ ?_
    (fm_istep I st a b c b1 b2 bd rb rc s2 hrb hrc hs2 hb hc h2 hdisj1 hdisj2) ?_)
  · have e1 : ra ≠ 105 := by omega
    have e2 : ra ≠ 103 := by omega
    simp [Function.update_apply, e1, e2, ha]
  · refine ⟨by simpa using (FmW_zero st a b c b1 b2 bd).symm, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro x hx; simp (disch := omega) only [Function.update_of_ne]
    · intro x hx; rfl
    · have e1 : s1 ≠ 103 := by omega
      simp [Function.update_apply, h1]
    · have e1 : sd ≠ 103 := by omega
      simp [Function.update_apply, e1, hd]
  · intro τ ⟨hm, hfr, _, _⟩
    unfold fmClean
    refine Det.seq (Det.iset0 ?_)
    refine Det.seq (Det.iset0 ?_)
    refine Det.seq (Det.iset0 ?_)
    refine Det.seq (Det.iset0 ?_)
    refine Det.seq (Det.iset0 ?_)
    refine Det.seq (Det.iset0 ?_)
    refine Det.seq (Det.iset0 ?_)
    refine Det.seq (Det.iset0 ?_)
    refine Det.seq (Det.const ?_)
    refine Det.seq (Det.const ?_)
    refine Det.const ?_
    have hm' : τ.mem = wr a c st.mem bd (rd a b st.mem b1 * rd b c st.mem b2) := by
      rw [hm]; exact FmW_full st a b c b1 b2 bd
    show AS.mk _ _ τ.mem = AS.mk st.reg st.ireg _
    rw [hm']
    congr 1
    · funext x
      by_cases hx : x < 100 ∨ 103 ≤ x
      · simp (disch := omega) only [Function.update_of_ne]; exact hfr.2 x hx
      · obtain rfl | rfl | rfl : x = 100 ∨ x = 101 ∨ x = 102 := by omega
        all_goals simp [Function.update_apply]
        all_goals exact ((hT _ (by norm_num) (by norm_num)).2).symm
    · funext x
      by_cases hx : x < 100 ∨ 108 ≤ x
      · simp (disch := omega) only [Function.update_of_ne]; exact hfr.1 x hx
      · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
          x = 100 ∨ x = 101 ∨ x = 102 ∨ x = 103 ∨ x = 104 ∨ x = 105 ∨ x = 106 ∨ x = 107 := by omega
        all_goals simp [Function.update_apply]
        all_goals exact ((hT _ (by norm_num) (by norm_num)).1).symm
theorem fmProg_wf (ra rb rc s1 s2 sd : ℕ) (hp : ra < 100 ∧ rb < 100 ∧ rc < 100 ∧ s1 < 100 ∧ s2 < 100 ∧ sd < 100) :
    (fmProg (F := F) ra rb rc s1 s2 sd).WF := by
  obtain ⟨hra, hrb, hrc, hs1, hs2, hsd⟩ := hp
  simp [fmProg, fmIBody, fmJBody, fmKBody, fmClean, Stmt.WF, Stmt.wI, insWI, insBasic]
  omega
theorem fmProg_wI (ra rb rc s1 s2 sd : ℕ) : (fmProg (F := F) ra rb rc s1 s2 sd).wI ⊆ Finset.Ico 100 120 := by
  simp [fmProg, fmIBody, fmJBody, fmKBody, fmClean, Stmt.wI, insWI, Finset.insert_subset_iff]
theorem fmProg_okC (ra rb rc s1 s2 sd : ℕ) (C : Finset ℕ) (hC : ∀ x ∈ C, x < 100) (h_ra : ra ∈ C)
    (h_rb : rb ∈ C) (h_rc : rc ∈ C) : (fmProg (F := F) ra rb rc s1 s2 sd).OkC C := by
  have hn : ∀ x, 100 ≤ x → x ∉ C := fun x hx h => by have := hC x h; omega
  simp [fmProg, fmIBody, fmJBody, fmKBody, fmClean, Stmt.OkC, insWI, h_ra, h_rb, h_rc,
    hn 100 (by norm_num), hn 101 (by norm_num), hn 102 (by norm_num), hn 103 (by norm_num),
    hn 104 (by norm_num), hn 105 (by norm_num), hn 106 (by norm_num), hn 107 (by norm_num)]
theorem fmProg_tub (ra rb rc s1 s2 sd : ℕ) (T : ℕ → ℝ) (env : ℕ → ℕ) :
    (fmProg (F := F) ra rb rc s1 s2 sd).tub T env ≤
      30 * ((env ra : ℝ) + 1) * ((env rb : ℝ) + 1) * ((env rc : ℝ) + 1) := by
  simp only [fmProg, fmIBody, fmJBody, fmKBody, fmClean, Stmt.tub]
  have hx : (0 : ℝ) ≤ env ra := by positivity
  have hy : (0 : ℝ) ≤ env rb := by positivity
  have hz : (0 : ℝ) ≤ env rc := by positivity
  have hxy := mul_nonneg hx hy
  have hxz := mul_nonneg hx hz
  have hyz := mul_nonneg hy hz
  have hxyz := mul_nonneg hxy hz
  nlinarith
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def mulB (ra rb rc s1 s2 sd : ℕ) : Stmt F := fmProg ra rb rc s1 s2 sd
theorem mulB_spec (I : InversionOracle F) (ra rb rc s1 s2 sd : ℕ) (hp : ra < 100 ∧ rb < 100 ∧ rc < 100 ∧ s1 < 100 ∧ s2 < 100 ∧ sd < 100)
    (st : AS F) (a b c : ℕ) (b1 b2 bd : ℤ) (ha : st.ireg ra = a) (hb : st.ireg rb = b) (hc : st.ireg rc = c)
    (h1 : st.ireg s1 = b1) (h2 : st.ireg s2 = b2) (hd : st.ireg sd = bd)
    (hT : TZ 100 120 st)
    (hdisj1 : Disj b1 (a * b) bd (a * c)) (hdisj2 : Disj b2 (b * c) bd (a * c)) :
    evalA I (mulB ra rb rc s1 s2 sd) st = PMF.pure { st with mem := wr a c st.mem bd (rd a b st.mem b1 * rd b c st.mem b2) } :=
  fmProg_spec I ra rb rc s1 s2 sd hp st a b c b1 b2 bd ha hb hc h1 h2 hd hT hdisj1 hdisj2
theorem mulB_wf (ra rb rc s1 s2 sd : ℕ) (hp : ra < 100 ∧ rb < 100 ∧ rc < 100 ∧ s1 < 100 ∧ s2 < 100 ∧ sd < 100) : (mulB (F := F) ra rb rc s1 s2 sd).WF :=
  fmProg_wf ra rb rc s1 s2 sd hp
theorem mulB_wI (ra rb rc s1 s2 sd : ℕ) : (mulB (F := F) ra rb rc s1 s2 sd).wI ⊆ Finset.Ico 100 120 :=
  fmProg_wI ra rb rc s1 s2 sd
theorem mulB_okC (ra rb rc s1 s2 sd : ℕ) (C : Finset ℕ) (hC : ∀ x ∈ C, x < 100) (h_ra : ra ∈ C) (h_rb : rb ∈ C) (h_rc : rc ∈ C) :
    (mulB (F := F) ra rb rc s1 s2 sd).OkC C :=
  fmProg_okC ra rb rc s1 s2 sd C hC h_ra h_rb h_rc
theorem mulB_tub (ra rb rc s1 s2 sd : ℕ) (T : ℕ → ℝ) (env : ℕ → ℕ) :
    (mulB (F := F) ra rb rc s1 s2 sd).tub T env ≤ 30 * ((env ra : ℝ) + 1) * ((env rb : ℝ) + 1) * ((env rc : ℝ) + 1) :=
  fmProg_tub ra rb rc s1 s2 sd T env
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem AS_ext {s t : AS F} (h1 : s.reg = t.reg) (h2 : s.ireg = t.ireg) (h3 : s.mem = t.mem) :
    s = t := by
  cases s; cases t; simp_all
theorem evalA_seq (I : InversionOracle F) (s t : Stmt F) (a : AS F) :
    evalA I (.seq s t) a = (evalA I s a).bind (evalA I t) := rfl
theorem evalA_ins (I : InversionOracle F) (i : Instr F) (a : AS F) :
    evalA I (.ins i) a = basicA I i a := rfl
theorem evalA_forUp (I : InversionOracle F) (i lim : ℕ) (body : Stmt F) (a : AS F) :
    evalA I (.forUp i lim body) a =
      loopA (evalA I body) i (a.ireg lim).toNat { a with ireg := Function.update a.ireg i 0 } := rfl
theorem evalA_ifEq (I : InversionOracle F) (x y : ℕ) (s t : Stmt F) (a : AS F) :
    evalA I (.ifEq x y s t) a = if a.reg x = a.reg y then evalA I s a else evalA I t a := rfl
theorem evalA_ifLe (I : InversionOracle F) (x y : ℕ) (s t : Stmt F) (a : AS F) :
    evalA I (.ifLe x y s t) a = if a.ireg x ≤ a.ireg y then evalA I s a else evalA I t a := rfl
theorem evalA_skip (I : InversionOracle F) (a : AS F) : evalA I .skip a = PMF.pure a := rfl
def incR (r : ℕ) (t : AS F) : AS F := { t with ireg := Function.update t.ireg r (t.ireg r + 1) }
theorem loopA_pure (f : AS F → PMF (AS F)) (r : ℕ) (N : ℕ) (S : ℕ → AS F)
    (h : ∀ k < N, ∃ T, f (S k) = PMF.pure T ∧ incR r T = S (k + 1)) :
    loopA f r N (S 0) = PMF.pure (S N) := by
  suffices H : ∀ m k, k + m = N → loopA f r m (S k) = PMF.pure (S N) from H N 0 (by omega)
  intro m
  induction m with
  | zero => intro k hk; simp only [Nat.add_zero] at hk; subst hk; rfl
  | succ m ih =>
    intro k hk
    obtain ⟨T, hT, hinc⟩ := h k (by omega)
    simp only [loopA, hT, PMF.pure_bind]
    have : { T with ireg := Function.update T.ireg r (T.ireg r + 1) } = S (k + 1) := hinc
    rw [this]; exact ih (k + 1) (by omega)
theorem nest_pure (I : InversionOracle F) (ri rj ra rb : ℕ) (body rowUpd : Stmt F) (s0 : AS F)
    (a b : ℕ) (S : ℕ → ℕ → AS F)
    (ha : s0.ireg ra = a) (h0 : { s0 with ireg := Function.update s0.ireg ri 0 } = S 0 0)
    (hb : ∀ i < a, (S i 0).ireg rb = b) (hj0 : ∀ i < a, (S i 0).ireg rj = 0)
    (hbody : ∀ i < a, ∀ j < b, ∃ T, evalA I body (S i j) = PMF.pure T ∧ incR rj T = S i (j + 1))
    (hrow : ∀ i < a, ∃ T, evalA I rowUpd (S i b) = PMF.pure T ∧ incR ri T = S (i + 1) 0) :
    evalA I (.forUp ri ra (.seq (.forUp rj rb body) rowUpd)) s0 = PMF.pure (S a 0) := by
  rw [evalA_forUp, ha, h0, Int.toNat_natCast]
  apply loopA_pure (S := fun i => S i 0)
  intro i hi
  obtain ⟨T, hT, hinc⟩ := hrow i hi
  refine ⟨T, ?_, hinc⟩
  have e1 : { S i 0 with ireg := Function.update (S i 0).ireg rj 0 } = S i 0 := by
    have : Function.update (S i 0).ireg rj 0 = (S i 0).ireg := by
      rw [← hj0 i hi]; exact Function.update_eq_self _ _
    rw [this]
  have hin : evalA I (.forUp rj rb body) (S i 0) = PMF.pure (S i b) := by
    rw [evalA_forUp, hb i hi, e1, Int.toNat_natCast]
    exact loopA_pure _ _ _ (fun j => S i j) (fun j hj => hbody i hi j hj)
  rw [evalA_seq, hin, PMF.pure_bind, hT]
theorem regs_ext (lo hi : ℕ) {f g : ℕ → ℤ} (hin : ∀ x, lo ≤ x → x < hi → f x = g x)
    (hout : ∀ x, x < lo ∨ hi ≤ x → f x = g x) : f = g := by
  funext x
  by_cases h : lo ≤ x ∧ x < hi
  · exact hin x h.1 h.2
  · exact hout x (by omega)
theorem fregs_ext (lo hi : ℕ) {f g : ℕ → F} (hin : ∀ x, lo ≤ x → x < hi → f x = g x)
    (hout : ∀ x, x < lo ∨ hi ≤ x → f x = g x) : f = g := by
  funext x
  by_cases h : lo ≤ x ∧ x < hi
  · exact hin x h.1 h.2
  · exact hout x (by omega)
open Classical in
noncomputable def memA (mem0 V : ℤ → F) (W : ℕ → ℤ → Prop) (k : ℕ) : ℤ → F :=
  fun x => if ∃ l < k, W l x then V x else mem0 x
theorem memA_zero (mem0 V : ℤ → F) (W : ℕ → ℤ → Prop) : memA mem0 V W 0 = mem0 := by
  funext x; simp [memA]
open Classical in
theorem memA_succ (mem0 V : ℤ → F) (W : ℕ → ℤ → Prop) (k : ℕ) :
    memA mem0 V W (k + 1) = fun x => if W k x then V x else memA mem0 V W k x := by
  classical
  funext x
  by_cases hk : W k x
  · rw [if_pos hk]; simp only [memA]; rw [if_pos ⟨k, by omega, hk⟩]
  · rw [if_neg hk]; simp only [memA]
    have : (∃ l < k + 1, W l x) ↔ (∃ l < k, W l x) := by
      constructor
      · rintro ⟨l, hl, hw⟩
        refine ⟨l, ?_, hw⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
        · exact h
        · subst h; exact absurd hw hk
      · rintro ⟨l, hl, hw⟩; exact ⟨l, by omega, hw⟩
    simp only [this]
theorem memA_succ_single (mem0 V : ℤ → F) (W : ℕ → ℤ → Prop) (k : ℕ) (d : ℤ)
    (hW : ∀ x, W k x ↔ x = d) :
    memA mem0 V W (k + 1) = Function.update (memA mem0 V W k) d (V d) := by
  classical
  rw [memA_succ]; funext x
  by_cases h : x = d
  · subst h; rw [Function.update_self, if_pos ((hW x).2 rfl)]
  · rw [Function.update_of_ne h, if_neg (fun hw => h ((hW x).1 hw))]
theorem memA_out (mem0 V : ℤ → F) (W : ℕ → ℤ → Prop) (k : ℕ) (x : ℤ) (h : ∀ l < k, ¬ W l x) :
    memA mem0 V W k x = mem0 x := by
  classical
  simp only [memA]; rw [if_neg]; rintro ⟨l, hl, hw⟩; exact h l hl hw
theorem memA_full (mem0 V : ℤ → F) (W : ℕ → ℤ → Prop) (k : ℕ)
    (h : ∀ x, V x ≠ mem0 x → ∃ l < k, W l x) : memA mem0 V W k = V := by
  classical
  funext x
  simp only [memA]
  split_ifs with hx
  · rfl
  · by_contra hne; exact hx (h x (Ne.symm hne))
theorem wr_cover (a b : ℕ) (mem : ℤ → F) (base : ℤ) (M : Matrix (Fin a) (Fin b) F) (x : ℤ)
    (h : wr a b mem base M x ≠ mem x) : ∃ i < a, ∃ j < b, x = base + (b : ℤ) * i + j := by
  classical
  by_contra hc
  apply h
  simp only [wr]
  rw [dif_neg]
  rintro ⟨p, hp⟩
  exact hc ⟨p.1, p.1.isLt, p.2, p.2.isLt, hp.symm⟩
theorem divmod_lin {i j b : ℕ} (hj : j < b) : (i * b + j) / b = i ∧ (i * b + j) % b = j := by
  have hb : 0 < b := by omega
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hj, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
theorem lin_lt {i j a b : ℕ} (hi : i < a) (hj : j < b) : i * b + j < a * b := by
  have : (i + 1) * b ≤ a * b := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at this; omega
theorem lin_div_lt {l a b : ℕ} (hl : l < a * b) : l / b < a ∧ l % b < b := by
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; simp at hl
    · exact h
  exact ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), Nat.mod_lt _ hb⟩
def mapW (d D : ℤ) (b : ℕ) : ℕ → ℤ → Prop :=
  fun l x => x = d + D * ((l / b : ℕ) : ℤ) + ((l % b : ℕ) : ℤ)
theorem mapW_iff (d D : ℤ) {b i j : ℕ} (hj : j < b) (x : ℤ) :
    mapW d D b (i * b + j) x ↔ x = d + D * i + j := by
  simp only [mapW, (divmod_lin (i := i) hj).1, (divmod_lin (i := i) hj).2]
theorem loopA_eq_kIter (f : AS F → PMF (AS F)) (r : ℕ) (N : ℕ) (s : AS F) :
    loopA f r N s = kIter (fun t => (f t).map (incR r)) N s := by
  induction N generalizing s with
  | zero => rfl
  | succ N ih =>
    simp only [loopA, kIter_succ, PMF.bind_map]
    congr 1; funext t; simp only [Function.comp, ih]; rfl
theorem unif_unique_map {α β : Type*} [Fintype α] [Nonempty α] [Subsingleton α] (g : α → β) (a : α) :
    (PMF.uniformOfFintype α).map g = PMF.pure (g a) := by
  have : PMF.uniformOfFintype α = PMF.pure a := by
    ext x
    rw [PMF.uniformOfFintype_apply, PMF.pure_apply, if_pos (Subsingleton.elim x a)]
    have : Fintype.card α = 1 := Fintype.card_eq_one_iff.2 ⟨a, fun y => Subsingleton.elim y a⟩
    simp [this]
  rw [this, PMF.pure_map]
theorem unif_bind_equiv {α β γ : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [Fintype γ] [Nonempty γ] (e : α × β ≃ γ) :
    (PMF.uniformOfFintype α).bind (fun x => (PMF.uniformOfFintype β).map fun y => e (x, y)) =
      PMF.uniformOfFintype γ := by
  classical
  ext z
  rw [PMF.bind_apply, PMF.uniformOfFintype_apply]
  have hz : ∀ x : α, (PMF.map (fun y => e (x, y)) (PMF.uniformOfFintype β)) z =
      if x = (e.symm z).1 then (Fintype.card β : ENNReal)⁻¹ else 0 := by
    intro x
    rw [PMF.map_apply]
    split_ifs with hx
    · rw [tsum_eq_single (e.symm z).2]
      · rw [if_pos, PMF.uniformOfFintype_apply]
        rw [hx]; simp
      · intro y hy
        rw [if_neg]
        intro h
        apply hy
        have := congrArg e.symm h
        rw [Equiv.symm_apply_apply] at this
        rw [this]
    · rw [ENNReal.tsum_eq_zero]
      intro y
      rw [if_neg]
      intro h
      apply hx
      rw [h, Equiv.symm_apply_apply]
  simp_rw [hz]
  rw [tsum_eq_single (e.symm z).1]
  · rw [if_pos rfl, PMF.uniformOfFintype_apply]
    have hc : Fintype.card γ = Fintype.card α * Fintype.card β := by
      rw [← Fintype.card_prod]; exact (Fintype.card_congr e).symm
    rw [hc, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
  · intro x hx; rw [if_neg hx, mul_zero]
def snocE (N : ℕ) (β : Type*) : (Fin N → β) × β ≃ (Fin (N + 1) → β) where
  toFun p := Fin.snoc p.1 p.2
  invFun w := (Fin.init w, w (Fin.last N))
  left_inv p := by simp
  right_inv w := by simp
theorem unif_snoc {β γ : Type*} [Fintype β] [Nonempty β] (N : ℕ) (g : (Fin (N + 1) → β) → γ) :
    (PMF.uniformOfFintype (Fin N → β)).bind
        (fun v => (PMF.uniformOfFintype β).map fun c => g (Fin.snoc v c)) =
      (PMF.uniformOfFintype (Fin (N + 1) → β)).map g := by
  rw [← unif_bind_equiv (snocE N β), PMF.map_bind]
  congr 1; funext v; rw [PMF.map_comp]; rfl
theorem unif_loop {α β : Type*} [Fintype β] [Nonempty β] (K : α → PMF α)
    (S : (N : ℕ) → (Fin N → β) → α) (N : ℕ)
    (hK : ∀ k < N, ∀ v : Fin k → β, K (S k v) = (PMF.uniformOfFintype β).map
      fun c => S (k + 1) (Fin.snoc v c)) (v0 : Fin 0 → β) :
    kIter K N (S 0 v0) = (PMF.uniformOfFintype (Fin N → β)).map (S N) := by
  induction N with
  | zero => rw [kIter_zero, unif_unique_map _ v0]
  | succ N ih =>
    rw [kIter_succ', ih (fun k hk v => hK k (by omega) v), PMF.bind_map]
    rw [← unif_snoc]
    congr 1; funext v; exact hK N (by omega) v
def wrRow (m : ℤ → F) (base : ℤ) : (j : ℕ) → (Fin j → F) → ℤ → F
  | 0, _ => m
  | j + 1, v => Function.update (wrRow m base j (Fin.init v)) (base + j) (v (Fin.last j))
theorem wrRow_snoc (m : ℤ → F) (base : ℤ) (j : ℕ) (v : Fin j → F) (c : F) :
    wrRow m base (j + 1) (Fin.snoc v c) = Function.update (wrRow m base j v) (base + j) c := by
  simp [wrRow]
theorem wrRow_addr (m : ℤ → F) (base : ℤ) (j : ℕ) (v : Fin j → F) (l : ℕ) (hl : l < j) :
    wrRow m base j v (base + l) = v ⟨l, hl⟩ := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [wrRow]
    by_cases h : l = j
    · subst h; simp [Fin.last]
    · rw [Function.update_of_ne (by intro e; apply h; exact_mod_cast (by linarith : (l : ℤ) = j))]
      rw [ih (Fin.init v) (by omega)]
      simp [Fin.init]
theorem wrRow_out (m : ℤ → F) (base : ℤ) (j : ℕ) (v : Fin j → F) (x : ℤ)
    (hx : x < base ∨ base + j ≤ x) : wrRow m base j v x = m x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [wrRow]
    rw [Function.update_of_ne (by push_cast at hx; omega)]
    exact ih _ (by push_cast at hx; omega)
def wrRows (m : ℤ → F) (bd : ℤ) (b : ℕ) : (i : ℕ) → (Fin i → Fin b → F) → ℤ → F
  | 0, _ => m
  | i + 1, W => wrRow (wrRows m bd b i (Fin.init W)) (bd + (b : ℤ) * i) b (W (Fin.last i))
theorem wrRows_snoc (m : ℤ → F) (bd : ℤ) (b i : ℕ) (W : Fin i → Fin b → F) (v : Fin b → F) :
    wrRows m bd b (i + 1) (Fin.snoc W v) = wrRow (wrRows m bd b i W) (bd + (b : ℤ) * i) b v := by
  simp [wrRows]
theorem wrRows_out (m : ℤ → F) (bd : ℤ) (b i : ℕ) (W : Fin i → Fin b → F) (x : ℤ)
    (hx : x < bd ∨ bd + (b : ℤ) * i ≤ x) : wrRows m bd b i W x = m x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [wrRows]
    have hb : (0 : ℤ) ≤ b := by positivity
    have h1 : x < bd + (b : ℤ) * i ∨ bd + (b : ℤ) * i + b ≤ x := by
      push_cast at hx
      rcases hx with h | h
      · left; nlinarith
      · right; linarith
    rw [wrRow_out _ _ _ _ _ h1]
    have h2 : x < bd ∨ bd + (b : ℤ) * i ≤ x := by
      push_cast at hx
      rcases hx with h | h
      · left; exact h
      · right; nlinarith
    exact ih _ h2
theorem wrRows_addr (m : ℤ → F) (bd : ℤ) (b i : ℕ) (W : Fin i → Fin b → F) (i' j : ℕ)
    (hi : i' < i) (hj : j < b) : wrRows m bd b i W (bd + (b : ℤ) * i' + j) = W ⟨i', hi⟩ ⟨j, hj⟩ := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [wrRows]
    by_cases h : i' = i
    · subst h
      rw [wrRow_addr _ _ _ _ _ hj]; simp [Fin.last]
    · have hi' : i' < i := by omega
      have hb : (0 : ℤ) ≤ b := by positivity
      have hjz : (j : ℤ) < b := by exact_mod_cast hj
      have hii : (i' : ℤ) + 1 ≤ i := by exact_mod_cast hi'
      rw [wrRow_out _ _ _ _ _ (Or.inl (by nlinarith))]
      rw [ih (Fin.init W) hi']
      simp [Fin.init]
theorem wrRows_eq_wr (m : ℤ → F) (bd : ℤ) (a b : ℕ) (W : Fin a → Fin b → F) :
    wrRows m bd b a W = wr a b m bd (fun i j => W i j) := by
  funext x
  by_cases hx : ∃ i < a, ∃ j < b, x = bd + (b : ℤ) * i + j
  · obtain ⟨i, hi, j, hj, rfl⟩ := hx
    rw [wrRows_addr _ _ _ _ _ _ _ hi hj]
    exact (wr_addr a b m bd (fun i j => W i j) ⟨i, hi⟩ ⟨j, hj⟩).symm
  · have h1 : wr a b m bd (fun i j => W i j) x = m x := by
      by_contra hne; exact hx (wr_cover a b m bd _ x hne)
    rw [h1]
    apply wrRows_out
    by_contra hc
    simp only [not_or, not_lt] at hc
    apply hx
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; simp at hc; omega
    · have hb' : (0 : ℤ) < b := by exact_mod_cast hb
      set y := x - bd with hy
      have hy0 : 0 ≤ y := by omega
      have h2 : 0 ≤ y / b := Int.ediv_nonneg hy0 (le_of_lt hb')
      refine ⟨(y / b).toNat, ?_, (y % b).toNat, ?_, ?_⟩
      · have : y / b < a := by
          rw [Int.ediv_lt_iff_lt_mul hb']; linarith
        omega
      · have := Int.emod_lt_of_pos y hb'; have := Int.emod_nonneg y (ne_of_gt hb'); omega
      · have h1 := Int.mul_ediv_add_emod y b
        have h3 := Int.emod_nonneg y (ne_of_gt hb')
        rw [Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h3]
        linarith
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def mapBody (op : Stmt F) : Stmt F :=
  .seq (.ins (.iadd 105 103 101)) <| .seq (.ins (.load 100 105)) <|
  .seq (.ins (.iadd 105 104 101)) <| .seq (.ins (.load 101 105)) <| .seq op <|
  .seq (.ins (.iadd 105 102 101)) <| .seq (.ins (.store 105 100)) <|
  .seq (.ins (.iset0 105)) <| .seq (.ins (.const 100 0)) (.ins (.const 101 0))
def mapRow (tD t1 t2 : ℕ) : Stmt F :=
  .seq (.ins (.iset0 101)) <| .seq (.ins (.iadd 102 102 tD)) <|
  .seq (.ins (.iadd 103 103 t1)) (.ins (.iadd 104 104 t2))
def mapProg (ra rb s1 s2 sd t1 t2 tD : ℕ) (op : Stmt F) : Stmt F :=
  .seq (.ins (.icopy 102 sd)) <| .seq (.ins (.icopy 103 s1)) <| .seq (.ins (.icopy 104 s2)) <|
  .seq (.forUp 100 ra (.seq (.forUp 101 rb (mapBody op)) (mapRow tD t1 t2))) <|
  .seq (.ins (.iset0 100)) <| .seq (.ins (.iset0 102)) <| .seq (.ins (.iset0 103)) (.ins (.iset0 104))
theorem mapBody_eval (I : InversionOracle F) (op : Stmt F) (opF : AS F → ℕ → F)
    (φ : ℤ → ℤ → F → F → F)
    (hop : ∀ s, evalA I op s = PMF.pure { s with reg := opF s })
    (hop100 : ∀ s, opF s 100 = φ (s.ireg 100) (s.ireg 101) (s.reg 100) (s.reg 101))
    (hopo : ∀ s x, x ≠ 100 → x ≠ 101 → opF s x = s.reg x)
    (s : AS F) (h0 : s.reg 100 = 0) (h1 : s.reg 101 = 0) (h5 : s.ireg 105 = 0) :
    evalA I (mapBody op) s = PMF.pure { s with mem := (Function.update s.mem (s.ireg 102 + s.ireg 101)
      (φ (s.ireg 100) (s.ireg 101) (s.mem (s.ireg 103 + s.ireg 101))
        (s.mem (s.ireg 104 + s.ireg 101)))) } := by
  simp only [mapBody, evalA_seq, evalA_ins, basicA, PMF.pure_bind, hop, Function.update_apply]
  simp only [Nat.reduceEqDiff, if_false, if_true]
  congr 1
  apply AS_ext
  · funext x
    simp only [Function.update_apply]
    split_ifs with ha hb
    · subst ha; exact h1.symm
    · subst hb; exact h0.symm
    · exact (hopo _ x hb ha).trans (by simp [Function.update_apply, ha, hb])
  · funext x
    simp only [Function.update_apply]
    split_ifs with ha
    · subst ha; exact h5.symm
    · rfl
  · simp [Function.update_apply, hop100]
def mapR (r0 : ℕ → ℤ) (bd D b1 B1 b2 B2 : ℤ) (i j : ℕ) : ℕ → ℤ :=
  fun r => if r = 100 then (i : ℤ) else if r = 101 then (j : ℤ) else if r = 102 then bd + D * i
    else if r = 103 then b1 + B1 * i else if r = 104 then b2 + B2 * i else r0 r
section
variable (r0 : ℕ → ℤ) (bd D b1 B1 b2 B2 : ℤ) (i j : ℕ)
@[simp] theorem mapR_100 : mapR r0 bd D b1 B1 b2 B2 i j 100 = i := by simp [mapR]
@[simp] theorem mapR_101 : mapR r0 bd D b1 B1 b2 B2 i j 101 = j := by simp [mapR]
@[simp] theorem mapR_102 : mapR r0 bd D b1 B1 b2 B2 i j 102 = bd + D * i := by simp [mapR]
@[simp] theorem mapR_103 : mapR r0 bd D b1 B1 b2 B2 i j 103 = b1 + B1 * i := by simp [mapR]
@[simp] theorem mapR_104 : mapR r0 bd D b1 B1 b2 B2 i j 104 = b2 + B2 * i := by simp [mapR]
@[simp] theorem mapR_105 : mapR r0 bd D b1 B1 b2 B2 i j 105 = r0 105 := by simp [mapR]
theorem mapR_out (x : ℕ) (h : x < 100 ∨ 105 ≤ x) : mapR r0 bd D b1 B1 b2 B2 i j x = r0 x := by
  simp only [mapR]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
end
noncomputable def mapS (st : AS F) (V : ℤ → F) (b : ℕ) (bd D b1 B1 b2 B2 : ℤ) (i j : ℕ) : AS F :=
  ⟨st.reg, mapR st.ireg bd D b1 B1 b2 B2 i j, memA st.mem V (mapW bd D b) (i * b + j)⟩
theorem mapProg_spec (I : InversionOracle F) (ra rb s1 s2 sd t1 t2 tD : ℕ) (op : Stmt F)
    (opF : AS F → ℕ → F) (φ : ℤ → ℤ → F → F → F)
    (hop : ∀ s, evalA I op s = PMF.pure { s with reg := opF s })
    (hop100 : ∀ s, opF s 100 = φ (s.ireg 100) (s.ireg 101) (s.reg 100) (s.reg 101))
    (hopo : ∀ s x, x ≠ 100 → x ≠ 101 → opF s x = s.reg x)
    (hra : ra < 100 ∨ 106 ≤ ra) (hrb : rb < 100 ∨ 106 ≤ rb) (hs1 : s1 < 100 ∨ 106 ≤ s1)
    (hs2 : s2 < 100 ∨ 106 ≤ s2) (hsd : sd < 100 ∨ 106 ≤ sd) (ht1 : t1 < 100 ∨ 106 ≤ t1)
    (ht2 : t2 < 100 ∨ 106 ≤ t2) (htD : tD < 100 ∨ 106 ≤ tD)
    (st : AS F) (a b : ℕ) (b1 b2 bd B1 B2 D : ℤ)
    (ha : st.ireg ra = a) (hb : st.ireg rb = b) (h1 : st.ireg s1 = b1) (h2 : st.ireg s2 = b2)
    (hd : st.ireg sd = bd) (hB1 : st.ireg t1 = B1) (hB2 : st.ireg t2 = B2) (hD : st.ireg tD = D)
    (hz : ∀ x, 100 ≤ x → x < 106 → st.ireg x = 0) (hz0 : st.reg 100 = 0) (hz1 : st.reg 101 = 0)
    (V : ℤ → F)
    (hV : ∀ i < a, ∀ j < b, V (bd + D * i + j) =
      φ i j (memA st.mem V (mapW bd D b) (i * b + j) (b1 + B1 * i + j))
        (memA st.mem V (mapW bd D b) (i * b + j) (b2 + B2 * i + j)))
    (hcov : ∀ x, V x ≠ st.mem x → ∃ i < a, ∃ j < b, x = bd + D * i + j) :
    evalA I (mapProg ra rb s1 s2 sd t1 t2 tD op) st = PMF.pure { st with mem := V } := by
  have hRo : ∀ i j x, x < 100 ∨ 106 ≤ x → mapR st.ireg bd D b1 B1 b2 B2 i j x = st.ireg x :=
    fun i j x hx => mapR_out _ _ _ _ _ _ _ _ _ x (by omega)
  have h105 : st.ireg 105 = 0 := hz 105 (by omega) (by omega)
  have hloop : ∀ s0 : AS F, s0.reg = st.reg → s0.mem = st.mem →
      s0.ireg = Function.update (Function.update (Function.update st.ireg 102 bd) 103 b1) 104 b2 →
      evalA I (.forUp 100 ra (.seq (.forUp 101 rb (mapBody op)) (mapRow tD t1 t2))) s0 =
        PMF.pure (mapS st V b bd D b1 B1 b2 B2 a 0) := by
    intro s0 hr hm hi
    apply nest_pure I 100 101 ra rb _ _ s0 a b (mapS st V b bd D b1 B1 b2 B2)
    · rw [hi, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), ha]
    · apply AS_ext
      · exact hr
      · rw [hi]
        apply regs_ext 100 106
        · intro x hx1 hx2
          interval_cases x <;> simp [mapS, Function.update_apply, hz]
        · intro x hx
          simp (disch := omega) only [mapS, Function.update_of_ne, hRo]
      · rw [hm]; simp only [mapS]; rw [Nat.zero_mul, Nat.add_zero, memA_zero]
    · intro i _; exact (hRo i 0 rb hrb).trans hb
    · intro i _; simp [mapS]
    · intro i hi j hj
      refine ⟨_, mapBody_eval I op opF φ hop hop100 hopo _ hz0 hz1 (by simp [mapS, h105]), ?_⟩
      apply AS_ext
      · rfl
      · simp only [incR, mapS]
        apply regs_ext 100 106
        · intro x hx1 hx2
          interval_cases x <;> simp [Function.update_apply]
        · intro x hx
          simp (disch := omega) only [Function.update_of_ne, hRo]
      · show Function.update _ _ _ = memA st.mem V (mapW bd D b) (i * b + (j + 1))
        rw [← Nat.add_assoc, memA_succ_single _ _ _ _ (bd + D * i + j) (mapW_iff bd D hj)]
        simp only [mapS, mapR_100, mapR_101, mapR_102, mapR_103, mapR_104]
        rw [hV i hi j hj]
    · intro i _
      refine ⟨⟨st.reg, Function.update (mapR st.ireg bd D b1 B1 b2 B2 (i + 1) 0) 100 i,
        memA st.mem V (mapW bd D b) (i * b + b)⟩, ?_, ?_⟩
      · simp only [mapRow, evalA_seq, evalA_ins, basicA, PMF.pure_bind]
        congr 1
        apply AS_ext
        · rfl
        · simp only [mapS]
          have e6 := hRo i b tD htD
          have e7 := hRo i b t1 ht1
          have e8 := hRo i b t2 ht2
          apply regs_ext 100 106
          · intro x hx1 hx2
            have n1 : tD ≠ 101 := by omega
            have n2 : t1 ≠ 101 := by omega
            have n3 : t1 ≠ 102 := by omega
            have n4 : t2 ≠ 101 := by omega
            have n5 : t2 ≠ 102 := by omega
            have n6 : t2 ≠ 103 := by omega
            interval_cases x <;> simp [Function.update_apply, n1, n2, n3, n4, n5, n6, e6, e7, e8,
              hD, hB1, hB2] <;> ring
          · intro x hx
            simp (disch := omega) only [Function.update_of_ne, hRo]
        · rfl
      · apply AS_ext
        · rfl
        · simp only [incR, mapS]
          apply regs_ext 100 106
          · intro x hx1 hx2
            interval_cases x <;> simp [Function.update_apply]
          · intro x hx
            simp (disch := omega) only [Function.update_of_ne, hRo]
        · show memA st.mem V (mapW bd D b) (i * b + b) = memA st.mem V (mapW bd D b) ((i + 1) * b + 0)
          congr 1; ring
  simp only [mapProg, evalA_seq, evalA_ins, basicA, PMF.pure_bind]
  rw [hloop _ ?_ ?_ ?_]
  rotate_left
  · rfl
  · rfl
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), h1, h2, hd]
  simp only [PMF.pure_bind, evalA_seq, evalA_ins, basicA]
  congr 1
  apply AS_ext
  · rfl
  · simp only [mapS]
    apply regs_ext 100 106
    · intro x hx1 hx2
      interval_cases x <;> simp [Function.update_apply, hz]
    · intro x hx
      simp (disch := omega) only [Function.update_of_ne, hRo]
  · show memA st.mem V (mapW bd D b) (a * b + 0) = V
    apply memA_full
    intro x hx
    obtain ⟨i, hi, j, hj, rfl⟩ := hcov x hx
    exact ⟨i * b + j, by have := lin_lt hi hj; omega, (mapW_iff bd D hj _).2 rfl⟩
theorem mapProg_wI (ra rb s1 s2 sd t1 t2 tD : ℕ) (op : Stmt F) :
    (mapProg ra rb s1 s2 sd t1 t2 tD op).wI = {102, 103, 104, 100, 101, 105} ∪ op.wI := by
  ext x
  simp only [mapProg, mapBody, mapRow, Stmt.wI, insWI, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.notMem_empty]
  tauto
theorem mapProg_wf (ra rb s1 s2 sd t1 t2 tD : ℕ) (op : Stmt F) (hwf : op.WF) (hwI : op.wI = ∅)
    (hra : ra < 100 ∨ 106 ≤ ra) (hrb : rb < 100 ∨ 106 ≤ rb) :
    (mapProg ra rb s1 s2 sd t1 t2 tD op).WF := by
  simp only [mapProg, mapBody, mapRow, Stmt.WF, Stmt.wI, insWI, insBasic, hwI, hwf,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
    true_and, and_true, or_false, false_or]
  omega
theorem mapProg_okC (ra rb s1 s2 sd t1 t2 tD : ℕ) (op : Stmt F) (C : Finset ℕ)
    (hC : ∀ x ∈ C, x < 100) (hra : ra ∈ C) (hrb : rb ∈ C) (hop : op.OkC C) :
    (mapProg ra rb s1 s2 sd t1 t2 tD op).OkC C := by
  have h : ∀ x, 100 ≤ x → x ∉ C := fun x hx hc => by have := hC x hc; omega
  simp only [mapProg, mapBody, mapRow, Stmt.OkC, insWI, hop, hra, hrb, Finset.mem_singleton,
    Finset.notMem_empty, forall_eq, IsEmpty.forall_iff, implies_true, reduceCtorEq, and_true,
    true_and, h 100 (by omega), h 101 (by omega), h 102 (by omega), h 103 (by omega),
    h 104 (by omega), h 105 (by omega), not_false_eq_true]
theorem mapProg_tub (ra rb s1 s2 sd t1 t2 tD : ℕ) (op : Stmt F) (T : ℕ → ℝ) (env : ℕ → ℕ) :
    (mapProg ra rb s1 s2 sd t1 t2 tD op).tub T env =
      9 + (env ra : ℝ) * (9 + (env rb : ℝ) * (12 + op.tub T env)) := by
  simp only [mapProg, mapBody, mapRow, Stmt.tub]
  ring
theorem mapProg_tub_le (ra rb s1 s2 sd t1 t2 tD : ℕ) (op : Stmt F) (T : ℕ → ℝ) (env : ℕ → ℕ)
    (hop : op.tub T env ≤ 7) :
    (mapProg ra rb s1 s2 sd t1 t2 tD op).tub T env ≤ 20 * ((env ra : ℝ) + 1) * ((env rb : ℝ) + 1) := by
  rw [mapProg_tub]
  have h1 : (0 : ℝ) ≤ env ra := by positivity
  have h2 : (0 : ℝ) ≤ env rb := by positivity
  have h3 : (env rb : ℝ) * (12 + op.tub T env) ≤ (env rb : ℝ) * 19 :=
    mul_le_mul_of_nonneg_left (by linarith) h2
  have h4 : (env ra : ℝ) * (9 + (env rb : ℝ) * (12 + op.tub T env)) ≤ (env ra : ℝ) * (9 + env rb * 19) :=
    mul_le_mul_of_nonneg_left (by linarith) h1
  nlinarith [mul_nonneg h1 h2]
theorem memA_disj (mem0 V : ℤ → F) (a b : ℕ) (bd : ℤ) (k : ℕ) (hk : k ≤ a * b) (x : ℤ)
    (hx : x < bd ∨ bd + (a : ℤ) * b ≤ x) : memA mem0 V (mapW bd b b) k x = mem0 x := by
  apply memA_out
  intro l hl hw
  obtain ⟨h1, h2⟩ := lin_div_lt (a := a) (b := b) (by omega : l < a * b)
  have := addr_range (a := a) (b := b) bd ⟨l / b, h1⟩ ⟨l % b, h2⟩
  simp only [mapW] at hw
  simp only at this
  omega
end ZamirInversion581.Mult.ZI
end


