-- Prove2me | Definitions.hex_b9.hex_df.Def_OPS716_Cross
-- name    : OPS716_Cross
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T06:21:17.834498+00:00
-- url     : https://prove2.me/theorems/b9dfb57f-4cfd-5f67-b519-29eb6a327fb7
-- title:
--   Crossed-sum program: level decomposition evaluated with rectangular products
-- statement:
--   Library unit for the proof of Theorem 1.1 of *Fast Odd Permutation Sums in Characteristic Two*. It defines an algebraic program that, given two $2^h\times 2^h$ matrices $A,B$ stored in memory, computes the level sum
--
--   $$\sum_{a<h}\sum_{x<2^a}\sum_{b<h}\sum_{y<2^b} \mathrm{tr}\bigl(A_{I,K}B_{K,J}A_{J,L}B_{L,I}\bigr),$$
--
--   where $I,J$ are the two halves of the $x$-th dyadic interval at level $a$ and $L,K$ the two halves of the $y$-th dyadic interval at level $b$. By Lemma 3.2 this level sum equals the crossed sum $T(A,B)$. Each term is evaluated by block copies and two rectangular products, so the total cost is $O(2^{h\omega})$ for the supplied matrix multiplication exponent $\omega>2$ (Lemma 3.3).
-- source:
--   Fast Odd Permutation Sums in Characteristic Two (mission 716 paper), Sections 3-4 and Theorem 1.1

import Definitions.hex_31.hex_c7.Def_OPS716_CoreR
import Definitions.hex_6f.hex_1b.Def_OPS716_Math

section
set_option autoImplicit false
open Finset
namespace OPS
open OddPermSum.Evaluation

namespace CT

def Dep (R : ℕ → Prop) (n : ℕ) (e : IndexExpr) : Prop :=
  ∀ r r' : ℕ → ℕ, (∀ κ i, R κ → r (iaddr κ i) = r' (iaddr κ i)) → e.eval n r = e.eval n r'

section Dep
variable {R : ℕ → Prop} {n : ℕ}
theorem Dep.lit (v : ℕ) : Dep R n (.literal v) := fun _ _ _ => rfl
theorem Dep.add {a b : IndexExpr} (ha : Dep R n a) (hb : Dep R n b) : Dep R n (.add a b) :=
  fun r r' h => by simp only [IndexExpr.eval]; rw [ha r r' h, hb r r' h]
theorem Dep.sub {a b : IndexExpr} (ha : Dep R n a) (hb : Dep R n b) : Dep R n (.sub a b) :=
  fun r r' h => by simp only [IndexExpr.eval]; rw [ha r r' h, hb r r' h]
theorem Dep.mul {a b : IndexExpr} (ha : Dep R n a) (hb : Dep R n b) : Dep R n (.mul a b) :=
  fun r r' h => by simp only [IndexExpr.eval]; rw [ha r r' h, hb r r' h]
theorem Dep.ri {κ : ℕ} {i : IndexExpr} (hκ : R κ) (hi : Dep R n i) : Dep R n (IE.ri (.literal κ) i) :=
  fun r r' h => by
    rw [IE.eval_ri, IE.eval_ri, hi r r' h]; exact h κ _ hκ
end Dep

section SL
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

def setList (κ : ℕ) : List IndexExpr → ℕ → AlgebraicProgram F
  | [], _ => .skip
  | e :: es, k => .sequence (.setIndex (IE.ia (.literal κ) (.literal k)) e) (setList κ es (k+1))

theorem setList_spec (κ : ℕ) : ∀ (es : List IndexExpr) (k : ℕ) (u : MachineState F),
    (∀ e ∈ es, Dep (· ≠ κ) n e) → ∃ v, Runs n inp (setList κ es k) u v ∧
      (∀ i < es.length, arr v κ (k + i) = (es.getD i (.literal 0)).eval n u.indices) ∧
      (∀ j, (j < k ∨ k + es.length ≤ j) → arr v κ j = arr u κ j) ∧
      AgreeI (· = κ) v.indices u.indices ∧ v.registers = u.registers ∧
      v.outputs = u.outputs ∧ v.cost = u.cost
  | [], k, u, _ => ⟨u, Runs.skip u, fun i hi => by simp at hi, fun _ _ => rfl,
      AgreeI.refl _ _, rfl, rfl, rfl⟩
  | e :: es, k, u, hd => by
    have h1 := runs_setI (n := n) (inp := inp) (.literal κ) (.literal k) e u
    simp only [IndexExpr.eval] at h1
    set u1 := setArr u κ k (e.eval n u.indices)
    have hagree : ∀ κ' i, κ' ≠ κ → u1.indices (iaddr κ' i) = u.indices (iaddr κ' i) := by
      intro κ' i hκ'
      show Function.update u.indices (iaddr κ k) _ (iaddr κ' i) = _
      rw [Function.update_of_ne]; intro h; rw [iaddr_inj] at h; exact hκ' h.1
    obtain ⟨v, hv, hval, hout, hag, hreg, hop, hc⟩ :=
      setList_spec κ es (k+1) u1 (fun e' he' => hd e' (List.mem_cons_of_mem _ he'))
    refine ⟨v, Runs.seq h1 hv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases i with _ | i
      · rw [Nat.add_zero, hout k (Or.inl (by omega))]; simp [u1, arr_setArr]
      · have hi' : i < es.length := by simp at hi; omega
        have := hval i hi'
        rw [show k + (i+1) = k + 1 + i by omega, this]
        simp only [List.getD_cons_succ]
        have hmem : es.getD i (.literal 0) ∈ es := by
          rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem _
        exact hd _ (List.mem_cons_of_mem _ hmem) _ _ (fun κ' i' h => hagree κ' i' h)
    · intro j hj
      rw [hout j (by simp at hj ⊢; omega)]
      simp only [u1, arr_setArr]; rw [if_neg (by simp at hj; omega)]
    · exact hag.trans (agreeI_setArr u κ k _ (· = κ) rfl) (fun _ h => h)
    · rw [hreg]; rfl
    · rw [hop]; rfl
    · rw [hc]; rfl
end SL

section Prog
variable {F : Type*} [Field F] [DecidableEq F]

def pp (w k : ℕ) : IndexExpr := IE.ri (.literal (w+6)) (.literal k)
def sk (sf j : ℕ) : IndexExpr := .literal (sf + j)

noncomputable def termProg (M : AlgebraicProgram F) (nₘ w sf kT : ℕ) : AlgebraicProgram F :=
  .sequence (mcopy (w+8) (sk sf 0) (pp w 2) (pp w 0) (pp w 1) lit0 lit0 (pp w 3) (pp w 4)) <|
  .sequence (mcopy (w+8) (sk sf 1) (pp w 5) (pp w 1) (pp w 0) lit0 lit0 (pp w 6) (pp w 7)) <|
  .sequence (mcopy (w+8) (sk sf 2) (pp w 8) (pp w 0) (pp w 1) lit0 lit0 (pp w 9) (pp w 10)) <|
  .sequence (mcopy (w+8) (sk sf 3) (pp w 11) (pp w 1) (pp w 0) lit0 lit0 (pp w 12) (pp w 13)) <|
  .sequence (rectMul M nₘ (w+8) (sf+10) (sk sf 4) (sk sf 0) (sk sf 1) (pp w 0) (pp w 1) (pp w 0)) <|
  .sequence (rectMul M nₘ (w+8) (sf+10) (sk sf 5) (sk sf 2) (sk sf 3) (pp w 0) (pp w 1) (pp w 0)) <|
  .sequence (mtrans (w+8) (sk sf 6) (sk sf 5) (pp w 0) (pp w 0)) <|
  .sequence (mzip .mul (w+8) (sk sf 7) (sk sf 4) (sk sf 6) (pp w 0) (pp w 0)) <|
  maccum (w+8) (.literal kT) (sk sf 7) (pp w 0) (pp w 0)

end Prog

section TermSpec
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

theorem pp_eval (w k : ℕ) (r : ℕ → ℕ) : (pp w k).eval n r = r (iaddr (w+6) k) := by
  simp [pp, IndexExpr.eval]

theorem stab_pp {K : ℕ → Prop} {r : ℕ → ℕ} (w k : ℕ) (h : ¬ K (w+6)) : Stab K n r (pp w k) :=
  Stab.ri h (Stab.lit _)

def KFt (sf kT : ℕ) : ℕ → Prop := fun κ => κ = kT ∨ sf ≤ κ ∨ κ = KBUF ∨ κ = KOBUF

def KIt (w : ℕ) : ℕ → Prop := fun κ => w + 8 ≤ κ ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT

theorem term_spec (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (w sf kT : ℕ) (u : MachineState F) (hw : 10 ≤ w) (hsf : 10 ≤ sf) (hkT : 10 ≤ kT ∧ kT < sf)
    (hS : ∀ j ∈ [2, 5, 8, 11], 10 ≤ arr u (w+6) j ∧ arr u (w+6) j < sf) (hfresh : Fresh u) :
    ∃ v, Runs n inp (termProg M nₘ w sf kT) u v ∧
      mat v kT 0 0 = mat u kT 0 0 +
        ∑ i ∈ range (arr u (w+6) 0), ∑ j ∈ range (arr u (w+6) 0),
          (∑ k ∈ range (arr u (w+6) 1),
            mat u (arr u (w+6) 2) (arr u (w+6) 3 + i) (arr u (w+6) 4 + k) *
            mat u (arr u (w+6) 5) (arr u (w+6) 6 + k) (arr u (w+6) 7 + j)) *
          (∑ l ∈ range (arr u (w+6) 1),
            mat u (arr u (w+6) 8) (arr u (w+6) 9 + j) (arr u (w+6) 10 + l) *
            mat u (arr u (w+6) 11) (arr u (w+6) 12 + l) (arr u (w+6) 13 + i)) ∧
      Eff (KFt sf kT) (KIt w) u v ∧
      (v.cost : ℝ) ≤ u.cost + 2 * (rmK Cₘ nₘ *
        ((arr u (w+6) 0 * arr u (w+6) 1 * arr u (w+6) 0 : ℕ) : ℝ) *
        ((min (min (arr u (w+6) 0) (arr u (w+6) 1)) (arr u (w+6) 0) : ℕ) : ℝ) ^ (ω - 3)) +
        2 * ((arr u (w+6) 0 * arr u (w+6) 0 : ℕ) : ℝ) := by
  unfold arr at hS ⊢
  have hS2 := hS 2 (by simp); have hS5 := hS 5 (by simp)
  have hS8 := hS 8 (by simp); have hS11 := hS 11 (by simp)
  have hKw : ¬ Kw (w+8) (w+6) := by simp [Kw]
  have hKr : ¬ (fun κ => w + 8 ≤ κ) (w+6) := by simp
  have stabw : ∀ (r : ℕ → ℕ) (e : IndexExpr), e ∈ [pp w 0, pp w 1, pp w 2, pp w 3, pp w 4, pp w 5,
      pp w 6, pp w 7, pp w 8, pp w 9, pp w 10, pp w 11, pp w 12, pp w 13] → Stab (Kw (w+8)) n r e := by
    intro r e he; fin_cases he <;> exact stab_pp _ _ hKw

  obtain ⟨u1, r1, d1, e1, c1⟩ := mcopy_spec (n := n) (inp := inp) (w+8) (sk sf 0) (pp w 2) (pp w 0)
    (pp w 1) lit0 lit0 (pp w 3) (pp w 4) u (by omega)
    (by intro e he; fin_cases he <;> first | exact Stab.lit _ | exact stab_pp _ _ hKw)
    (by simp only [sk, pp_eval, IndexExpr.eval]; omega)
  simp only [sk, pp_eval, IndexExpr.eval, lit0] at d1 e1
  have g1 : ∀ k, u1.indices (iaddr (w+6) k) = u.indices (iaddr (w+6) k) :=
    fun k => e1.frI _ (by simp [Kw]) k

  obtain ⟨u2, r2, d2, e2, c2⟩ := mcopy_spec (n := n) (inp := inp) (w+8) (sk sf 1) (pp w 5) (pp w 1)
    (pp w 0) lit0 lit0 (pp w 6) (pp w 7) u1 (by omega)
    (by intro e he; fin_cases he <;> first | exact Stab.lit _ | exact stab_pp _ _ hKw)
    (by simp only [sk, pp_eval, IndexExpr.eval, g1]; omega)
  simp only [sk, pp_eval, IndexExpr.eval, lit0, g1] at d2 e2
  have g2 : ∀ k, u2.indices (iaddr (w+6) k) = u.indices (iaddr (w+6) k) :=
    fun k => (e2.frI _ (by simp [Kw]) k).trans (g1 k)

  obtain ⟨u3, r3, d3, e3, c3⟩ := mcopy_spec (n := n) (inp := inp) (w+8) (sk sf 2) (pp w 8) (pp w 0)
    (pp w 1) lit0 lit0 (pp w 9) (pp w 10) u2 (by omega)
    (by intro e he; fin_cases he <;> first | exact Stab.lit _ | exact stab_pp _ _ hKw)
    (by simp only [sk, pp_eval, IndexExpr.eval, g2]; omega)
  simp only [sk, pp_eval, IndexExpr.eval, lit0, g2] at d3 e3
  have g3 : ∀ k, u3.indices (iaddr (w+6) k) = u.indices (iaddr (w+6) k) :=
    fun k => (e3.frI _ (by simp [Kw]) k).trans (g2 k)

  obtain ⟨u4, r4, d4, e4, c4⟩ := mcopy_spec (n := n) (inp := inp) (w+8) (sk sf 3) (pp w 11) (pp w 1)
    (pp w 0) lit0 lit0 (pp w 12) (pp w 13) u3 (by omega)
    (by intro e he; fin_cases he <;> first | exact Stab.lit _ | exact stab_pp _ _ hKw)
    (by simp only [sk, pp_eval, IndexExpr.eval, g3]; omega)
  simp only [sk, pp_eval, IndexExpr.eval, lit0, g3] at d4 e4
  have g4 : ∀ k, u4.indices (iaddr (w+6) k) = u.indices (iaddr (w+6) k) :=
    fun k => (e4.frI _ (by simp [Kw]) k).trans (g3 k)
  have fr4 : Fresh u4 := e4.fresh (e3.fresh (e2.fresh (e1.fresh hfresh)))

  obtain ⟨u5, r5, d5, e5, c5⟩ := rectMul_spec (n := n) (inp := inp) M hM hω hω3 (w+8) (sf+10)
    (sk sf 4) (sk sf 0) (sk sf 1) (pp w 0) (pp w 1) (pp w 0) u4 (by omega) (by omega)
    (by intro e he; fin_cases he <;> first | exact Stab.lit _ | exact stab_pp _ _ hKr)
    (by simp only [sk, IndexExpr.eval]; omega) (by simp only [sk, IndexExpr.eval]; omega)
    (by intro e he; fin_cases he <;> (simp only [sk, IndexExpr.eval, KBUF, KOBUF]; omega)) fr4
  simp only [sk, pp_eval, IndexExpr.eval, g4] at d5 e5 c5
  have g5 : ∀ k, u5.indices (iaddr (w+6) k) = u.indices (iaddr (w+6) k) :=
    fun k => (e5.frI _ (by simp only [KCTR, KDIM, KOCT]; omega) k).trans (g4 k)

  obtain ⟨u6, r6, d6, e6, c6⟩ := rectMul_spec (n := n) (inp := inp) M hM hω hω3 (w+8) (sf+10)
    (sk sf 5) (sk sf 2) (sk sf 3) (pp w 0) (pp w 1) (pp w 0) u5 (by omega) (by omega)
    (by intro e he; fin_cases he <;> first | exact Stab.lit _ | exact stab_pp _ _ hKr)
    (by simp only [sk, IndexExpr.eval]; omega) (by simp only [sk, IndexExpr.eval]; omega)
    (by intro e he; fin_cases he <;> (simp only [sk, IndexExpr.eval, KBUF, KOBUF]; omega)) (e5.fresh fr4)
  simp only [sk, pp_eval, IndexExpr.eval, g5] at d6 e6 c6
  have g6 : ∀ k, u6.indices (iaddr (w+6) k) = u.indices (iaddr (w+6) k) :=
    fun k => (e6.frI _ (by simp only [KCTR, KDIM, KOCT]; omega) k).trans (g5 k)

  obtain ⟨u7, r7, d7, e7, c7⟩ := mtrans_spec (n := n) (inp := inp) (w+8) (sk sf 6) (sk sf 5)
    (pp w 0) (pp w 0) u6 (by omega)
    (by intro e he; fin_cases he <;> first | exact Stab.lit _ | exact stab_pp _ _ hKw)
    (by simp only [sk, IndexExpr.eval]; omega)
  simp only [sk, pp_eval, IndexExpr.eval, g6] at d7 e7
  have g7 : ∀ k, u7.indices (iaddr (w+6) k) = u.indices (iaddr (w+6) k) :=
    fun k => (e7.frI _ (by simp [Kw]) k).trans (g6 k)

  obtain ⟨u8, r8, d8, e8, c8⟩ := mzip_spec (n := n) (inp := inp) .mul (w+8) (sk sf 7) (sk sf 4)
    (sk sf 6) (pp w 0) (pp w 0) u7 (by omega)
    (by intro e he; fin_cases he <;> first | exact Stab.lit _ | exact stab_pp _ _ hKw)
    (by simp only [sk, IndexExpr.eval]; omega)
  simp only [sk, pp_eval, IndexExpr.eval, g7] at d8 e8 c8
  have g8 : ∀ k, u8.indices (iaddr (w+6) k) = u.indices (iaddr (w+6) k) :=
    fun k => (e8.frI _ (by simp [Kw]) k).trans (g7 k)

  obtain ⟨u9, r9, d9, d9', e9, c9⟩ := maccum_spec (n := n) (inp := inp) (w+8) (.literal kT) (sk sf 7)
    (pp w 0) (pp w 0) u8 (by omega)
    (by intro e he; fin_cases he <;> first | exact Stab.lit _ | exact stab_pp _ _ hKw)
    (by simp only [sk, IndexExpr.eval]; omega)
  simp only [sk, pp_eval, IndexExpr.eval, g8] at d9 e9 c9
  refine ⟨u9, ?_, ?_, ?_, ?_⟩
  · exact Runs.seq r1 (Runs.seq r2 (Runs.seq r3 (Runs.seq r4 (Runs.seq r5 (Runs.seq r6
      (Runs.seq r7 (Runs.seq r8 r9)))))))
  · have nb : ∀ κ, 10 ≤ κ → κ ≠ KBUF ∧ κ ≠ KOBUF := fun κ h => by
      simp only [KBUF, KOBUF]; omega
    generalize u.indices (iaddr (w+6) 0) = P at *
    generalize u.indices (iaddr (w+6) 1) = Q at *
    generalize u.indices (iaddr (w+6) 2) = S1 at *
    generalize u.indices (iaddr (w+6) 5) = S2 at *
    generalize u.indices (iaddr (w+6) 8) = S3 at *
    generalize u.indices (iaddr (w+6) 11) = S4 at *

    have fk : ∀ i j, mat u8 kT i j = mat u kT i j := by
      intro i j
      rw [e8.frF _ (by omega), e7.frF _ (by omega),
        e6.frF _ (by have := nb kT hkT.1; omega), e5.frF _ (by have := nb kT hkT.1; omega),
        e4.frF _ (by omega), e3.frF _ (by omega), e2.frF _ (by omega), e1.frF _ (by omega)]
    have fS : ∀ S, 10 ≤ S → S < sf → ∀ i j, mat u1 S i j = mat u S i j := fun S h1 h2 i j =>
      e1.frF _ (by omega) i j
    have fS2 : ∀ S, 10 ≤ S → S < sf → ∀ i j, mat u2 S i j = mat u S i j := fun S h1 h2 i j =>
      (e2.frF _ (by omega) i j).trans (fS S h1 h2 i j)
    have fS3 : ∀ S, 10 ≤ S → S < sf → ∀ i j, mat u3 S i j = mat u S i j := fun S h1 h2 i j =>
      (e3.frF _ (by omega) i j).trans (fS2 S h1 h2 i j)
    generalize u.indices (iaddr (w+6) 3) = R1 at *
    generalize u.indices (iaddr (w+6) 4) = C1 at *
    generalize u.indices (iaddr (w+6) 6) = R2 at *
    generalize u.indices (iaddr (w+6) 7) = C2 at *
    generalize u.indices (iaddr (w+6) 9) = R3 at *
    generalize u.indices (iaddr (w+6) 10) = C3 at *
    generalize u.indices (iaddr (w+6) 12) = R4 at *
    generalize u.indices (iaddr (w+6) 13) = C4 at *
    have nb' : ∀ κ, 10 ≤ κ → ¬ (κ = KBUF ∨ κ = KOBUF) := fun κ h => by
      simp only [KBUF, KOBUF]; omega
    have hB1 : ∀ p < P, ∀ k < Q, mat u4 (sf+0) p k = mat u S1 (R1 + p) (C1 + k) := by
      intro p hp k hk
      rw [e4.frF _ (by omega), e3.frF _ (by omega), e2.frF _ (by omega), d1, if_pos (by omega),
        Nat.sub_zero, Nat.sub_zero, Nat.add_comm p, Nat.add_comm k]
    have hB2 : ∀ k < Q, ∀ q < P, mat u4 (sf+1) k q = mat u S2 (R2 + k) (C2 + q) := by
      intro k hk q hq
      rw [e4.frF _ (by omega), e3.frF _ (by omega), d2, if_pos (by omega),
        Nat.sub_zero, Nat.sub_zero, Nat.add_comm k, Nat.add_comm q, fS S2 hS5.1 hS5.2]
    have hB3 : ∀ q < P, ∀ l < Q, mat u5 (sf+2) q l = mat u S3 (R3 + q) (C3 + l) := by
      intro q hq l hl
      rw [e5.frF _ (by have := nb' (sf+2) (by omega); omega), e4.frF _ (by omega), d3,
        if_pos (by omega), Nat.sub_zero, Nat.sub_zero, Nat.add_comm q, Nat.add_comm l,
        fS2 S3 hS8.1 hS8.2]
    have hB4 : ∀ l < Q, ∀ p < P, mat u5 (sf+3) l p = mat u S4 (R4 + l) (C4 + p) := by
      intro l hl p hp
      rw [e5.frF _ (by have := nb' (sf+3) (by omega); omega), d4,
        if_pos (by omega), Nat.sub_zero, Nat.sub_zero, Nat.add_comm l, Nat.add_comm p,
        fS3 S4 hS11.1 hS11.2]
    have hU : ∀ p < P, ∀ q < P, mat u7 (sf+4) p q =
        ∑ k ∈ range Q, mat u S1 (R1 + p) (C1 + k) * mat u S2 (R2 + k) (C2 + q) := by
      intro p hp q hq
      rw [e7.frF _ (by omega), e6.frF _ (by have := nb' (sf+4) (by omega); omega), d5,
        if_pos ⟨hp, hq⟩]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [Finset.mem_range] at hk
      rw [hB1 p hp k hk, hB2 k hk q hq]
    have hV : ∀ p < P, ∀ q < P, mat u7 (sf+6) p q =
        ∑ l ∈ range Q, mat u S3 (R3 + q) (C3 + l) * mat u S4 (R4 + l) (C4 + p) := by
      intro p hp q hq
      rw [d7, if_pos ⟨hp, hq⟩, d6, if_pos ⟨hq, hp⟩]
      refine Finset.sum_congr rfl (fun l hl => ?_)
      rw [Finset.mem_range] at hl
      rw [hB3 q hq l hl, hB4 l hl p hp]
    rw [d9, fk]
    congr 1
    refine Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (fun q hq => ?_))
    rw [Finset.mem_range] at hp hq
    rw [d8, if_pos ⟨hp, hq⟩, hU p hp q hq, hV p hp q hq]
    rfl
  · refine (((((((((e1.trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans
      e9).mono ?_ ?_)
    · intro κ h; simp only [KFt, KBUF, KOBUF] at h ⊢; omega
    · intro κ h; simp only [KIt, Kw, KCTR, KDIM, KOCT] at h ⊢; omega
  · have h9 : (u9.cost : ℝ) = u7.cost + 2 * ((u.indices (iaddr (w+6) 0) * u.indices (iaddr (w+6) 0) : ℕ) : ℝ) := by
      rw [c9, c8]; push_cast; ring
    rw [c7] at h9
    rw [c4, c3, c2, c1] at c5
    linarith

end TermSpec

section Body
variable {F : Type*} [Field F] [DecidableEq F]

def ri' (κ : ℕ) (e : IndexExpr) : IndexExpr := IE.ri (.literal κ) e
def eH (w : ℕ) : IndexExpr := ri' (w+5) (.literal 2)
def eA (w : ℕ) : IndexExpr := ri' (w+5) (.literal 0)
def eB (w : ℕ) : IndexExpr := ri' (w+5) (.literal 1)
def cnt (w d : ℕ) : IndexExpr := ri' (w+d) (.literal 0)
def pw (w : ℕ) (e : IndexExpr) : IndexExpr := ri' (w+4) e
def eS (w : ℕ) : IndexExpr := pw w (.sub (.sub (eH w) (cnt w 0)) (.literal 1))
def eT (w : ℕ) : IndexExpr := pw w (.sub (.sub (eH w) (cnt w 2)) (.literal 1))
def eI (w : ℕ) : IndexExpr := .mul (.mul (.literal 2) (cnt w 1)) (eS w)
def eJ (w : ℕ) : IndexExpr := .mul (.add (.mul (.literal 2) (cnt w 1)) (.literal 1)) (eS w)
def eL (w : ℕ) : IndexExpr := .mul (.mul (.literal 2) (cnt w 3)) (eT w)
def eK (w : ℕ) : IndexExpr := .mul (.add (.mul (.literal 2) (cnt w 3)) (.literal 1)) (eT w)
def rowP (w : ℕ) : List IndexExpr :=
  [eS w, eT w, eA w, eI w, eK w, eB w, eK w, eJ w, eA w, eJ w, eL w, eB w, eL w, eI w]
def colP (w : ℕ) : List IndexExpr :=
  [eT w, eS w, eB w, eK w, eJ w, eA w, eJ w, eL w, eB w, eL w, eI w, eA w, eI w, eK w]

noncomputable def bodyP (M : AlgebraicProgram F) (nₘ w sf kT : ℕ) : AlgebraicProgram F :=
  .branch (.less (eT w) (eS w))
    (.sequence (setList (w+6) (colP w) 0) (termProg M nₘ w sf kT))
    (.sequence (setList (w+6) (rowP w) 0) (termProg M nₘ w sf kT))

variable {n : ℕ}

theorem dep_ri' {κ : ℕ} {e : IndexExpr} (w : ℕ) (hκ : κ ≠ w + 6) (he : Dep (· ≠ w+6) n e) :
    Dep (· ≠ w+6) n (ri' κ e) := Dep.ri hκ he

theorem dep_eS (w : ℕ) : Dep (· ≠ w+6) n (eS w) :=
  dep_ri' w (by omega) (Dep.sub (Dep.sub (dep_ri' w (by omega) (Dep.lit _))
    (dep_ri' w (by omega) (Dep.lit _))) (Dep.lit _))
theorem dep_eT (w : ℕ) : Dep (· ≠ w+6) n (eT w) :=
  dep_ri' w (by omega) (Dep.sub (Dep.sub (dep_ri' w (by omega) (Dep.lit _))
    (dep_ri' w (by omega) (Dep.lit _))) (Dep.lit _))
theorem dep_eA (w : ℕ) : Dep (· ≠ w+6) n (eA w) := dep_ri' w (by omega) (Dep.lit _)
theorem dep_eB (w : ℕ) : Dep (· ≠ w+6) n (eB w) := dep_ri' w (by omega) (Dep.lit _)
theorem dep_eI (w : ℕ) : Dep (· ≠ w+6) n (eI w) :=
  Dep.mul (Dep.mul (Dep.lit _) (dep_ri' w (by omega) (Dep.lit _))) (dep_eS w)
theorem dep_eJ (w : ℕ) : Dep (· ≠ w+6) n (eJ w) :=
  Dep.mul (Dep.add (Dep.mul (Dep.lit _) (dep_ri' w (by omega) (Dep.lit _))) (Dep.lit _)) (dep_eS w)
theorem dep_eL (w : ℕ) : Dep (· ≠ w+6) n (eL w) :=
  Dep.mul (Dep.mul (Dep.lit _) (dep_ri' w (by omega) (Dep.lit _))) (dep_eT w)
theorem dep_eK (w : ℕ) : Dep (· ≠ w+6) n (eK w) :=
  Dep.mul (Dep.add (Dep.mul (Dep.lit _) (dep_ri' w (by omega) (Dep.lit _))) (Dep.lit _)) (dep_eT w)

theorem dep_rowP (w : ℕ) : ∀ e ∈ rowP w, Dep (· ≠ w+6) n e := by
  intro e he; simp only [rowP, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;>
    first | exact dep_eS w | exact dep_eT w | exact dep_eA w | exact dep_eB w | exact dep_eI w | exact dep_eJ w | exact dep_eL w | exact dep_eK w
theorem dep_colP (w : ℕ) : ∀ e ∈ colP w, Dep (· ≠ w+6) n e := by
  intro e he; simp only [colP, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;>
    first | exact dep_eS w | exact dep_eT w | exact dep_eA w | exact dep_eB w | exact dep_eI w | exact dep_eJ w | exact dep_eL w | exact dep_eK w

structure Ctx (u : MachineState F) (w vA vB H a x b y : ℕ) : Prop where
  hA : arr u (w+5) 0 = vA
  hB : arr u (w+5) 1 = vB
  hH : arr u (w+5) 2 = H
  hP : ∀ k ≤ H, arr u (w+4) k = 2 ^ k
  ha : arr u w 0 = a
  hx : arr u (w+1) 0 = x
  hb : arr u (w+2) 0 = b
  hy : arr u (w+3) 0 = y
  haH : a < H
  hbH : b < H

section Ev
variable {u : MachineState F} {w vA vB H a x b y : ℕ} (c : Ctx u w vA vB H a x b y)
include c
theorem ev_S : (eS w).eval n u.indices = 2 ^ (H - a - 1) := by
  have := c.hP (H - a - 1) (by omega)
  have h1 := c.hH; have h2 := c.ha
  unfold arr at this h1 h2
  simp only [eS, pw, ri', eH, cnt, IE.eval_ri, IndexExpr.eval, Nat.add_zero, h1, h2, this]
theorem ev_T : (eT w).eval n u.indices = 2 ^ (H - b - 1) := by
  have := c.hP (H - b - 1) (by omega)
  have h1 := c.hH; have h2 := c.hb
  unfold arr at this h1 h2
  simp only [eT, pw, ri', eH, cnt, IE.eval_ri, IndexExpr.eval, h1, h2, this, Nat.add_zero]
theorem ev_A : (eA w).eval n u.indices = vA := by
  have h1 := c.hA; unfold arr at h1; simp only [eA, ri', IE.eval_ri, IndexExpr.eval, h1]
theorem ev_B : (eB w).eval n u.indices = vB := by
  have h1 := c.hB; unfold arr at h1; simp only [eB, ri', IE.eval_ri, IndexExpr.eval, h1]
theorem ev_I : (eI w).eval n u.indices = 2 * x * 2 ^ (H - a - 1) := by
  have h1 := c.hx; unfold arr at h1
  simp only [eI, IndexExpr.eval, ev_S c]; simp only [cnt, ri', IE.eval_ri, IndexExpr.eval, h1]
theorem ev_J : (eJ w).eval n u.indices = (2 * x + 1) * 2 ^ (H - a - 1) := by
  have h1 := c.hx; unfold arr at h1
  simp only [eJ, IndexExpr.eval, ev_S c]; simp only [cnt, ri', IE.eval_ri, IndexExpr.eval, h1]
theorem ev_L : (eL w).eval n u.indices = 2 * y * 2 ^ (H - b - 1) := by
  have h1 := c.hy; unfold arr at h1
  simp only [eL, IndexExpr.eval, ev_T c]; simp only [cnt, ri', IE.eval_ri, IndexExpr.eval, h1]
theorem ev_K : (eK w).eval n u.indices = (2 * y + 1) * 2 ^ (H - b - 1) := by
  have h1 := c.hy; unfold arr at h1
  simp only [eK, IndexExpr.eval, ev_T c]; simp only [cnt, ri', IE.eval_ri, IndexExpr.eval, h1]
end Ev

end Body

section BodySpec
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

noncomputable def cbd (Cₘ : ℝ) (nₘ : ℕ) (ω : ℝ) (s t : ℕ) : ℝ :=
  2 * (rmK Cₘ nₘ * ((min s t * max s t * min s t : ℕ) : ℝ) * ((min s t : ℕ) : ℝ) ^ (ω - 3)) +
  2 * ((min s t * min s t : ℕ) : ℝ)

theorem setList_eff {κ : ℕ} {u v : MachineState F} (hκ : κ ≠ KCTR)
    (hag : AgreeI (· = κ) v.indices u.indices) (hreg : v.registers = u.registers)
    (hout : v.outputs = u.outputs) : Eff (fun _ => False) (· = κ) u v :=
  Eff.of_agree (fun a _ => by rw [hreg]) hag hout (Ne.symm hκ)

theorem body_spec (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (w sf kT : ℕ) (u : MachineState F) (hw : 10 ≤ w) (hsf : 10 ≤ sf) (hkT : 10 ≤ kT ∧ kT < sf)
    {vA vB H a x b y : ℕ} (hvA : 10 ≤ vA ∧ vA < sf) (hvB : 10 ≤ vB ∧ vB < sf)
    (c : Ctx u w vA vB H a x b y) (hfresh : Fresh u) :
    ∃ v, Runs n inp (bodyP M nₘ w sf kT) u v ∧
      mat v kT 0 0 = mat u kT 0 0 + trTerm (mat u vA) (mat u vB) H a x b y ∧
      Eff (KFt sf kT) (fun κ => κ = w+6 ∨ KIt w κ) u v ∧
      (v.cost : ℝ) ≤ u.cost + cbd Cₘ nₘ ω (2 ^ (H - a - 1)) (2 ^ (H - b - 1)) := by
  have hcond : (IndexExpr.less (eT w) (eS w)).eval n u.indices =
      if 2 ^ (H - b - 1) < 2 ^ (H - a - 1) then 1 else 0 := by
    simp only [IndexExpr.eval, ev_S c, ev_T c]
  have hKC : w + 6 ≠ KCTR := by simp only [KCTR]; omega
  by_cases hTS : 2 ^ (H - b - 1) < 2 ^ (H - a - 1)
  · obtain ⟨v, hv, hval, -, hag, hreg, hout, hcost⟩ :=
      setList_spec (n := n) (inp := inp) (w+6) (colP w) 0 u (dep_colP w)
    have hp : ∀ i < 14, arr v (w+6) i = ((colP w).getD i (.literal 0)).eval n u.indices := by
      intro i hi; have := hval i (by simpa [colP] using hi); rw [Nat.zero_add] at this; exact this
    have p0 := hp 0 (by norm_num); have p1 := hp 1 (by norm_num); have p2 := hp 2 (by norm_num)
    have p3 := hp 3 (by norm_num); have p4 := hp 4 (by norm_num); have p5 := hp 5 (by norm_num)
    have p6 := hp 6 (by norm_num); have p7 := hp 7 (by norm_num); have p8 := hp 8 (by norm_num)
    have p9 := hp 9 (by norm_num); have p10 := hp 10 (by norm_num); have p11 := hp 11 (by norm_num)
    have p12 := hp 12 (by norm_num); have p13 := hp 13 (by norm_num)
    simp only [colP, List.getD_cons_succ, List.getD_cons_zero, ev_S c, ev_T c, ev_A c, ev_B c,
      ev_I c, ev_J c, ev_K c, ev_L c] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
    have eL := setList_eff hKC hag hreg hout
    obtain ⟨v', hv', hd, he, hc'⟩ := term_spec (n := n) (inp := inp) M hM hω hω3 w sf kT v hw hsf hkT
      (by intro j hj; fin_cases hj
          · rw [p2]; exact hvB
          · rw [p5]; exact hvA
          · rw [p8]; exact hvB
          · rw [p11]; exact hvA) (eL.fresh hfresh)
    have hm : ∀ κ i j, mat v κ i j = mat u κ i j := fun κ i j => by unfold mat; rw [hreg]
    simp only [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, hm] at hd hc'
    refine ⟨v', Runs.branch_pos (by rw [hcond, if_pos hTS]; norm_num) (Runs.seq hv hv'), ?_, ?_, ?_⟩
    · rw [hd, trTerm_eq_colForm]
    · exact (eL.trans he).mono (fun κ h => by rcases h with h | h; exact h.elim; exact h)
        (fun _ h => h)
    · have e1 : min (2 ^ (H - a - 1)) (2 ^ (H - b - 1)) = 2 ^ (H - b - 1) := by omega
      have e2 : max (2 ^ (H - a - 1)) (2 ^ (H - b - 1)) = 2 ^ (H - a - 1) := by omega
      have e3 : min (min (2 ^ (H - b - 1)) (2 ^ (H - a - 1))) (2 ^ (H - b - 1)) = 2 ^ (H - b - 1) := by
        omega
      rw [e3, hcost] at hc'
      unfold cbd; rw [e1, e2]; linarith
  · obtain ⟨v, hv, hval, -, hag, hreg, hout, hcost⟩ :=
      setList_spec (n := n) (inp := inp) (w+6) (rowP w) 0 u (dep_rowP w)
    have hp : ∀ i < 14, arr v (w+6) i = ((rowP w).getD i (.literal 0)).eval n u.indices := by
      intro i hi; have := hval i (by simpa [rowP] using hi); rw [Nat.zero_add] at this; exact this
    have p0 := hp 0 (by norm_num); have p1 := hp 1 (by norm_num); have p2 := hp 2 (by norm_num)
    have p3 := hp 3 (by norm_num); have p4 := hp 4 (by norm_num); have p5 := hp 5 (by norm_num)
    have p6 := hp 6 (by norm_num); have p7 := hp 7 (by norm_num); have p8 := hp 8 (by norm_num)
    have p9 := hp 9 (by norm_num); have p10 := hp 10 (by norm_num); have p11 := hp 11 (by norm_num)
    have p12 := hp 12 (by norm_num); have p13 := hp 13 (by norm_num)
    simp only [rowP, List.getD_cons_succ, List.getD_cons_zero, ev_S c, ev_T c, ev_A c, ev_B c,
      ev_I c, ev_J c, ev_K c, ev_L c] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
    have eL := setList_eff hKC hag hreg hout
    obtain ⟨v', hv', hd, he, hc'⟩ := term_spec (n := n) (inp := inp) M hM hω hω3 w sf kT v hw hsf hkT
      (by intro j hj; fin_cases hj
          · rw [p2]; exact hvA
          · rw [p5]; exact hvB
          · rw [p8]; exact hvA
          · rw [p11]; exact hvB) (eL.fresh hfresh)
    have hm : ∀ κ i j, mat v κ i j = mat u κ i j := fun κ i j => by unfold mat; rw [hreg]
    simp only [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, hm] at hd hc'
    refine ⟨v', Runs.branch_neg (by rw [hcond, if_neg hTS]) (Runs.seq hv hv'), ?_, ?_, ?_⟩
    · rw [hd, trTerm_eq_rowForm]
    · exact (eL.trans he).mono (fun κ h => by rcases h with h | h; exact h.elim; exact h)
        (fun _ h => h)
    · have e1 : min (2 ^ (H - a - 1)) (2 ^ (H - b - 1)) = 2 ^ (H - a - 1) := by omega
      have e2 : max (2 ^ (H - a - 1)) (2 ^ (H - b - 1)) = 2 ^ (H - b - 1) := by omega
      have e3 : min (min (2 ^ (H - a - 1)) (2 ^ (H - b - 1))) (2 ^ (H - a - 1)) = 2 ^ (H - a - 1) := by
        omega
      rw [e3, hcost] at hc'
      unfold cbd; rw [e1, e2]; linarith

end BodySpec

section Level
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

theorem level (w' kT : ℕ) (len : IndexExpr) (B : AlgebraicProgram F) (u0 : MachineState F)
    (Q : MachineState F → Prop) (f : ℕ → F) (c : ℕ → ℝ)
    (hQs : ∀ u x v, Q u → Q (setArr u w' x v)) (hQ0 : Q u0)
    (hB : ∀ k < len.eval n u0.indices, ∀ u, Q u → arr u w' 0 = k →
      arr u w' 1 = len.eval n u0.indices →
      ∃ v, Runs n inp B u v ∧ Q v ∧ arr v w' 0 = arr u w' 0 ∧ arr v w' 1 = arr u w' 1 ∧
        mat v kT 0 0 = mat u kT 0 0 + f k ∧ (v.cost : ℝ) ≤ u.cost + c k) :
    ∃ t, Runs n inp (forLoop w' len B) u0 t ∧ Q t ∧
      mat t kT 0 0 = mat u0 kT 0 0 + ∑ k ∈ range (len.eval n u0.indices), f k ∧
      (t.cost : ℝ) ≤ u0.cost + ∑ k ∈ range (len.eval n u0.indices), c k := by
  obtain ⟨t, ht, h1, h2, h3⟩ := for1_gen (n := n) (inp := inp) w' len B u0
    (fun k u => Q u ∧ mat u kT 0 0 = mat u0 kT 0 0 + ∑ j ∈ range k, f j ∧
      (u.cost : ℝ) ≤ u0.cost + ∑ j ∈ range k, c j)
    (fun k u x v ⟨h1, h2, h3⟩ => ⟨hQs u x v h1, by rw [mat_setArr]; exact h2,
      by rw [setArr_cost]; exact h3⟩)
    ⟨hQ0, by simp, by simp⟩
    (by
      intro k hk u ⟨h1, h2, h3⟩ hk0 hk1
      obtain ⟨v, hv, q, a0, a1, hm, hc⟩ := hB k hk u h1 hk0 hk1
      refine ⟨v, hv, ⟨q, ?_, ?_⟩, by rw [a0, hk0], by rw [a1, hk1]⟩
      · rw [hm, h2, Finset.sum_range_succ]; ring
      · rw [Finset.sum_range_succ]; linarith)
  exact ⟨t, ht, h1, h2, h3⟩

def KIall (w : ℕ) : ℕ → Prop := fun κ => w ≤ κ ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT

structure Core (s u : MachineState F) (w sf kT vA vB H : ℕ) : Prop where
  eff : Eff (KFt sf kT) (KIall w) s u
  hA : arr u (w+5) 0 = vA
  hB : arr u (w+5) 1 = vB
  hH : arr u (w+5) 2 = H
  hP : ∀ k ≤ H, arr u (w+4) k = 2 ^ k

section CoreL
variable {s u v : MachineState F} {w sf kT vA vB H : ℕ}

theorem Core.of_eff (c : Core s u w sf kT vA vB H) {KF' KI' : ℕ → Prop} (e : Eff KF' KI' u v)
    (hF : ∀ κ, KF' κ → KFt sf kT κ) (hI : ∀ κ, KI' κ → KIall w κ) (h4 : ¬ KI' (w+4))
    (h5 : ¬ KI' (w+5)) : Core s v w sf kT vA vB H where
  eff := (c.eff.trans e).mono (fun κ h => by rcases h with h | h; exact h; exact hF κ h)
    (fun κ h => by rcases h with h | h; exact h; exact hI κ h)
  hA := by rw [e.frI _ h5]; exact c.hA
  hB := by rw [e.frI _ h5]; exact c.hB
  hH := by rw [e.frI _ h5]; exact c.hH
  hP k hk := by rw [e.frI _ h4]; exact c.hP k hk

theorem Core.setArr' (c : Core s u w sf kT vA vB H) (hw : 10 ≤ w) (κ : ℕ) (h1 : w ≤ κ)
    (h2 : κ < w + 4) (i x : ℕ) : Core s (setArr u κ i x) w sf kT vA vB H :=
  c.of_eff (Eff.setArr u κ i x (by simp only [KCTR]; omega)) (fun _ h => h.elim)
    (fun κ' h => Or.inl (by rw [h]; exact h1)) (by omega) (by omega)

theorem Core.mat_eq (c : Core s u w sf kT vA vB H) {κ : ℕ} (h : ¬ KFt sf kT κ) :
    mat u κ = mat s κ := funext fun i => funext fun j => c.eff.frF κ h i j

end CoreL

end Level

section Nest
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

noncomputable def loopY (M : AlgebraicProgram F) (nₘ w sf kT : ℕ) : AlgebraicProgram F :=
  forLoop (w+3) (pw w (cnt w 2)) (bodyP M nₘ w sf kT)
noncomputable def loopB (M : AlgebraicProgram F) (nₘ w sf kT : ℕ) : AlgebraicProgram F :=
  forLoop (w+2) (eH w) (loopY M nₘ w sf kT)
noncomputable def loopX (M : AlgebraicProgram F) (nₘ w sf kT : ℕ) : AlgebraicProgram F :=
  forLoop (w+1) (pw w (cnt w 0)) (loopB M nₘ w sf kT)
noncomputable def loopA (M : AlgebraicProgram F) (nₘ w sf kT : ℕ) : AlgebraicProgram F :=
  forLoop w (eH w) (loopX M nₘ w sf kT)

variable (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ} (hM : MultipliesWithin M ω Cₘ nₘ)
  (hω : 2 < ω) (hω3 : ω ≤ 3) (w sf kT : ℕ) (s : MachineState F) (hw : 10 ≤ w) (hsf : 10 ≤ sf)
  (hkT : 10 ≤ kT ∧ kT < sf) {vA vB H : ℕ} (hvA : 10 ≤ vA ∧ vA < sf) (hvB : 10 ≤ vB ∧ vB < sf)
  (hkd : kT ≠ vA ∧ kT ≠ vB) (hfresh : Fresh s)
include hM hω hω3 hw hsf hkT hvA hvB hkd hfresh

theorem ev_pw (u : MachineState F) (c : Core s u w sf kT vA vB H) (d : ℕ) {b : ℕ}
    (hb : arr u (w+d) 0 = b) (hbH : b ≤ H) : (pw w (cnt w d)).eval n u.indices = 2 ^ b := by
  have h1 := c.hP b hbH; unfold arr at h1 hb
  simp only [pw, cnt, ri', IE.eval_ri, IndexExpr.eval, hb, h1]

theorem ev_eH (u : MachineState F) (c : Core s u w sf kT vA vB H) :
    (eH w).eval n u.indices = H := by
  have h1 := c.hH; unfold arr at h1
  simp only [eH, ri', IE.eval_ri, IndexExpr.eval, h1]

theorem lvY (u0 : MachineState F) {a x b : ℕ} (c : Core s u0 w sf kT vA vB H)
    (ha : arr u0 w 0 = a) (hx : arr u0 (w+1) 0 = x) (hb : arr u0 (w+2) 0 = b) (haH : a < H)
    (hbH : b < H) :
    ∃ t, Runs n inp (loopY M nₘ w sf kT) u0 t ∧ Core s t w sf kT vA vB H ∧
      (∀ κ i, w ≤ κ → κ < w + 3 → arr t κ i = arr u0 κ i) ∧
      mat t kT 0 0 = mat u0 kT 0 0 +
        ∑ y ∈ range (2 ^ b), trTerm (mat s vA) (mat s vB) H a x b y ∧
      (t.cost : ℝ) ≤ u0.cost + ∑ y ∈ range (2 ^ b), cbd Cₘ nₘ ω (2 ^ (H - a - 1)) (2 ^ (H - b - 1)) := by
  have hlen := ev_pw M hM hω hω3 w sf kT s hw hsf hkT hvA hvB hkd hfresh (n := n) u0 c 2 hb (by omega)
  obtain ⟨t, ht, ⟨hc, hk⟩, hm, hcost⟩ := level (n := n) (inp := inp) (w+3) kT (pw w (cnt w 2))
    (bodyP M nₘ w sf kT) u0
    (fun u => Core s u w sf kT vA vB H ∧ ∀ κ i, w ≤ κ → κ < w + 3 → arr u κ i = arr u0 κ i)
    (fun y => trTerm (mat s vA) (mat s vB) H a x b y)
    (fun _ => cbd Cₘ nₘ ω (2 ^ (H - a - 1)) (2 ^ (H - b - 1)))
    (fun u i v ⟨cu, hku⟩ => ⟨cu.setArr' hw (w+3) (by omega) (by omega) i v,
      fun κ j h1 h2 => by rw [arr_setArr, if_neg (by omega)]; exact hku κ j h1 h2⟩)
    ⟨c, fun _ _ _ _ => rfl⟩
    (by
      intro k hk u ⟨cu, hku⟩ hk0 _
      rw [hlen] at hk
      have ctx : Ctx u w vA vB H a x b k := ⟨cu.hA, cu.hB, cu.hH, cu.hP,
        by rw [hku w 0 le_rfl (by omega), ha], by rw [hku (w+1) 0 (by omega) (by omega), hx],
        by rw [hku (w+2) 0 (by omega) (by omega), hb], hk0, haH, hbH⟩
      obtain ⟨v, hv, hd, he, hc⟩ := body_spec (n := n) (inp := inp) M hM hω hω3 w sf kT u hw hsf hkT
        hvA hvB ctx (cu.eff.fresh hfresh)
      have keep : ∀ κ i, w ≤ κ → κ < w + 6 → arr v κ i = arr u κ i := fun κ i h1 h2 =>
        he.frI κ (by simp only [KIt, KCTR, KDIM, KOCT]; omega) i
      have cv := cu.of_eff he (fun _ h => h)
        (fun κ h => by simp only [KIt, KIall] at h ⊢; omega)
        (by simp only [KIt, KCTR, KDIM, KOCT]; omega) (by simp only [KIt, KCTR, KDIM, KOCT]; omega)
      refine ⟨v, hv, ⟨cv, fun κ i h1 h2 => (keep κ i h1 (by omega)).trans (hku κ i h1 h2)⟩,
        keep _ _ (by omega) (by omega), keep _ _ (by omega) (by omega), ?_, hc⟩
      rw [hd, cu.mat_eq (κ := vA) (by simp only [KFt, KBUF, KOBUF]; omega),
        cu.mat_eq (κ := vB) (by simp only [KFt, KBUF, KOBUF]; omega)])
  rw [hlen] at hm hcost
  exact ⟨t, ht, hc, hk, hm, hcost⟩

theorem lvB (u0 : MachineState F) {a x : ℕ} (c : Core s u0 w sf kT vA vB H)
    (ha : arr u0 w 0 = a) (hx : arr u0 (w+1) 0 = x) (haH : a < H) :
    ∃ t, Runs n inp (loopB M nₘ w sf kT) u0 t ∧ Core s t w sf kT vA vB H ∧
      (∀ κ i, w ≤ κ → κ < w + 2 → arr t κ i = arr u0 κ i) ∧
      mat t kT 0 0 = mat u0 kT 0 0 + ∑ b ∈ range H,
        ∑ y ∈ range (2 ^ b), trTerm (mat s vA) (mat s vB) H a x b y ∧
      (t.cost : ℝ) ≤ u0.cost + ∑ b ∈ range H,
        ∑ y ∈ range (2 ^ b), cbd Cₘ nₘ ω (2 ^ (H - a - 1)) (2 ^ (H - b - 1)) := by
  have hlen := ev_eH M hM hω hω3 w sf kT s hw hsf hkT hvA hvB hkd hfresh (n := n) u0 c
  obtain ⟨t, ht, ⟨hc, hk⟩, hm, hcost⟩ := level (n := n) (inp := inp) (w+2) kT (eH w)
    (loopY M nₘ w sf kT) u0
    (fun u => Core s u w sf kT vA vB H ∧ ∀ κ i, w ≤ κ → κ < w + 2 → arr u κ i = arr u0 κ i)
    (fun b => ∑ y ∈ range (2 ^ b), trTerm (mat s vA) (mat s vB) H a x b y)
    (fun b => ∑ y ∈ range (2 ^ b), cbd Cₘ nₘ ω (2 ^ (H - a - 1)) (2 ^ (H - b - 1)))
    (fun u i v ⟨cu, hku⟩ => ⟨cu.setArr' hw (w+2) (by omega) (by omega) i v,
      fun κ j h1 h2 => by rw [arr_setArr, if_neg (by omega)]; exact hku κ j h1 h2⟩)
    ⟨c, fun _ _ _ _ => rfl⟩
    (by
      intro k hk u ⟨cu, hku⟩ hk0 _
      rw [hlen] at hk
      obtain ⟨t, ht, ct, hkt, hm, hc⟩ := lvY M hM hω hω3 w sf kT s hw hsf hkT hvA hvB hkd hfresh
        (n := n) (inp := inp) u cu (by rw [hku w 0 le_rfl (by omega), ha])
        (by rw [hku (w+1) 0 (by omega) (by omega), hx]) hk0 haH hk
      exact ⟨t, ht, ⟨ct, fun κ i h1 h2 => (hkt κ i h1 (by omega)).trans (hku κ i h1 h2)⟩,
        hkt _ _ (by omega) (by omega), hkt _ _ (by omega) (by omega), hm, hc⟩)
  rw [hlen] at hm hcost
  exact ⟨t, ht, hc, hk, hm, hcost⟩

theorem lvX (u0 : MachineState F) {a : ℕ} (c : Core s u0 w sf kT vA vB H)
    (ha : arr u0 w 0 = a) (haH : a < H) :
    ∃ t, Runs n inp (loopX M nₘ w sf kT) u0 t ∧ Core s t w sf kT vA vB H ∧
      (∀ κ i, w ≤ κ → κ < w + 1 → arr t κ i = arr u0 κ i) ∧
      mat t kT 0 0 = mat u0 kT 0 0 + ∑ x ∈ range (2 ^ a), ∑ b ∈ range H,
        ∑ y ∈ range (2 ^ b), trTerm (mat s vA) (mat s vB) H a x b y ∧
      (t.cost : ℝ) ≤ u0.cost + ∑ x ∈ range (2 ^ a), ∑ b ∈ range H,
        ∑ y ∈ range (2 ^ b), cbd Cₘ nₘ ω (2 ^ (H - a - 1)) (2 ^ (H - b - 1)) := by
  have hlen := ev_pw M hM hω hω3 w sf kT s hw hsf hkT hvA hvB hkd hfresh (n := n) u0 c 0 ha
    (by omega)
  obtain ⟨t, ht, ⟨hc, hk⟩, hm, hcost⟩ := level (n := n) (inp := inp) (w+1) kT (pw w (cnt w 0))
    (loopB M nₘ w sf kT) u0
    (fun u => Core s u w sf kT vA vB H ∧ ∀ κ i, w ≤ κ → κ < w + 1 → arr u κ i = arr u0 κ i)
    (fun x => ∑ b ∈ range H, ∑ y ∈ range (2 ^ b), trTerm (mat s vA) (mat s vB) H a x b y)
    (fun _ => ∑ b ∈ range H, ∑ y ∈ range (2 ^ b), cbd Cₘ nₘ ω (2 ^ (H - a - 1)) (2 ^ (H - b - 1)))
    (fun u i v ⟨cu, hku⟩ => ⟨cu.setArr' hw (w+1) (by omega) (by omega) i v,
      fun κ j h1 h2 => by rw [arr_setArr, if_neg (by omega)]; exact hku κ j h1 h2⟩)
    ⟨c, fun _ _ _ _ => rfl⟩
    (by
      intro k hk u ⟨cu, hku⟩ hk0 _
      obtain ⟨t, ht, ct, hkt, hm, hc⟩ := lvB M hM hω hω3 w sf kT s hw hsf hkT hvA hvB hkd hfresh
        (n := n) (inp := inp) u cu (by rw [hku w 0 le_rfl (by omega), ha]) hk0 haH
      exact ⟨t, ht, ⟨ct, fun κ i h1 h2 => (hkt κ i h1 (by omega)).trans (hku κ i h1 h2)⟩,
        hkt _ _ (by omega) (by omega), hkt _ _ (by omega) (by omega), hm, hc⟩)
  rw [hlen] at hm hcost
  exact ⟨t, ht, hc, hk, hm, hcost⟩

theorem lvA (u0 : MachineState F) (c : Core s u0 w sf kT vA vB H) :
    ∃ t, Runs n inp (loopA M nₘ w sf kT) u0 t ∧ Core s t w sf kT vA vB H ∧
      mat t kT 0 0 = mat u0 kT 0 0 + ∑ a ∈ range H, ∑ x ∈ range (2 ^ a), ∑ b ∈ range H,
        ∑ y ∈ range (2 ^ b), trTerm (mat s vA) (mat s vB) H a x b y ∧
      (t.cost : ℝ) ≤ u0.cost + ∑ a ∈ range H, ∑ x ∈ range (2 ^ a), ∑ b ∈ range H,
        ∑ y ∈ range (2 ^ b), cbd Cₘ nₘ ω (2 ^ (H - a - 1)) (2 ^ (H - b - 1)) := by
  have hlen := ev_eH M hM hω hω3 w sf kT s hw hsf hkT hvA hvB hkd hfresh (n := n) u0 c
  obtain ⟨t, ht, hc, hm, hcost⟩ := level (n := n) (inp := inp) w kT (eH w)
    (loopX M nₘ w sf kT) u0 (fun u => Core s u w sf kT vA vB H)
    (fun a => ∑ x ∈ range (2 ^ a), ∑ b ∈ range H, ∑ y ∈ range (2 ^ b),
      trTerm (mat s vA) (mat s vB) H a x b y)
    (fun a => ∑ x ∈ range (2 ^ a), ∑ b ∈ range H, ∑ y ∈ range (2 ^ b),
      cbd Cₘ nₘ ω (2 ^ (H - a - 1)) (2 ^ (H - b - 1)))
    (fun u i v cu => cu.setArr' hw w le_rfl (by omega) i v) c
    (by
      intro k hk u cu hk0 _
      rw [hlen] at hk
      obtain ⟨t, ht, ct, hkt, hm, hc⟩ := lvX M hM hω hω3 w sf kT s hw hsf hkT hvA hvB hkd hfresh
        (n := n) (inp := inp) u cu hk0 hk
      exact ⟨t, ht, ct, hkt _ _ le_rfl (by omega), hkt _ _ le_rfl (by omega), hm, hc⟩)
  rw [hlen] at hm hcost
  exact ⟨t, ht, hc, hm, hcost⟩

end Nest

section Pow
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

def powProg (w : ℕ) : AlgebraicProgram F :=
  .sequence (.setIndex (IE.ia (.literal (w+4)) (.literal 0)) (.literal 1))
    (forLoop (w+7) (eH w) (.setIndex (IE.ia (.literal (w+4)) (.add (cnt w 7) (.literal 1)))
      (.mul (.literal 2) (pw w (cnt w 7)))))

theorem pow_spec (w H : ℕ) (u : MachineState F) (hw : 10 ≤ w) (hH : arr u (w+5) 2 = H) :
    ∃ v, Runs n inp (powProg w) u v ∧ (∀ k ≤ H, arr v (w+4) k = 2 ^ k) ∧
      Eff (fun _ => False) (fun κ => κ = w+4 ∨ κ = w+7) u v ∧ v.cost = u.cost := by
  have r1 := runs_setI (n := n) (inp := inp) (.literal (w+4)) (.literal 0) (.literal 1) u
  simp only [IndexExpr.eval] at r1
  set u1 := setArr u (w+4) 0 1
  have hKC : ∀ d, w + d ≠ KCTR := fun d => by simp only [KCTR]; omega
  have hlen : (eH w).eval n u1.indices = H := by
    have : arr u1 (w+5) 2 = H := by simp only [u1, arr_setArr]; rw [if_neg (by omega)]; exact hH
    unfold arr at this; simp only [eH, ri', IE.eval_ri, IndexExpr.eval, this]
  obtain ⟨v, hv, h1, h2, h3⟩ := for1_gen (n := n) (inp := inp) (w+7) (eH w) _ u1
    (fun k v => (∀ j ≤ k, arr v (w+4) j = 2 ^ j) ∧
      Eff (fun _ => False) (fun κ => κ = w+4 ∨ κ = w+7) u v ∧ v.cost = u.cost)
    (fun k v i x ⟨h1, h2, h3⟩ => ⟨fun j hj => by rw [arr_setArr, if_neg (by omega)]; exact h1 j hj,
      (h2.trans (Eff.setArr v (w+7) i x (hKC 7))).mono (fun _ h => by rcases h with h | h <;> exact h)
        (fun κ h => by rcases h with h | h; exact h; exact Or.inr h), by rw [setArr_cost]; exact h3⟩)
    ⟨fun j hj => by
      obtain rfl : j = 0 := by omega
      simp [u1], (Eff.setArr u (w+4) 0 1 (hKC 4)).mono (fun _ h => h) (fun κ h => Or.inl h), rfl⟩
    (by
      intro k hk v ⟨h1, h2, h3⟩ hk0 hk1
      rw [hlen] at hk
      have r := runs_setI (n := n) (inp := inp) (.literal (w+4)) (.add (cnt w 7) (.literal 1))
        (.mul (.literal 2) (pw w (cnt w 7))) v
      have hk0' := hk0; unfold arr at hk0'
      simp only [IndexExpr.eval, cnt, pw, ri', IE.eval_ri, hk0'] at r
      refine ⟨_, r, ⟨fun j hj => ?_, ?_, by rw [setArr_cost]; exact h3⟩, ?_, ?_⟩
      · rw [arr_setArr]
        by_cases hj' : j = k + 1
        · rw [if_pos ⟨rfl, hj'⟩, hj']
          have := h1 k le_rfl; unfold arr at this; rw [this, pow_succ]; ring
        · rw [if_neg (by omega)]; exact h1 j (by omega)
      · exact (h2.trans (Eff.setArr v (w+4) _ _ (hKC 4))).mono (fun _ h => by rcases h with h | h <;> exact h)
          (fun κ h => by rcases h with h | h; exact h; exact Or.inl h)
      · rw [arr_setArr, if_neg (by omega)]; exact hk0
      · rw [arr_setArr, if_neg (by omega)]; exact hk1)
  rw [hlen] at h1
  exact ⟨v, Runs.seq r1 hv, h1, h2, by rw [h3]⟩

end Pow

section Real

theorem aux_term (m M r ω : ℝ) (hm : 1 ≤ m) (hmM : m ≤ M) (hω : 2 < ω) :
    2 * (r * (m * M * m) * m ^ (ω - 3)) + 2 * (m * m) ≤ (2 * |r| + 2) * (m * M * m ^ (ω - 2)) := by
  have hm0 : 0 < m := by linarith
  have e : m * M * m * m ^ (ω - 3) = m * M * m ^ (ω - 2) := by
    rw [show ω - 2 = (ω - 3) + 1 by ring, Real.rpow_add_one hm0.ne']; ring
  have h1 : 1 ≤ m ^ (ω - 2) := Real.one_le_rpow hm (by linarith)
  have hY : 0 ≤ m * M * m ^ (ω - 2) := by have : 0 ≤ M := by linarith
                                          positivity
  have h2 : r * (m * M * m ^ (ω - 2)) ≤ |r| * (m * M * m ^ (ω - 2)) :=
    mul_le_mul_of_nonneg_right (le_abs_self r) hY
  have h3 : m * m ≤ m * M * m ^ (ω - 2) := by
    calc m * m ≤ m * M := by nlinarith
      _ = m * M * 1 := by ring
      _ ≤ m * M * m ^ (ω - 2) := by apply mul_le_mul_of_nonneg_left h1; nlinarith
  calc 2 * (r * (m * M * m) * m ^ (ω - 3)) + 2 * (m * m)
      = 2 * (r * (m * M * m ^ (ω - 2))) + 2 * (m * m) := by rw [← e]; ring
    _ ≤ 2 * (|r| * (m * M * m ^ (ω - 2))) + 2 * (m * M * m ^ (ω - 2)) := by linarith
    _ = (2 * |r| + 2) * (m * M * m ^ (ω - 2)) := by ring

theorem cbd_le (Cₘ : ℝ) (nₘ : ℕ) {ω : ℝ} (hω : 2 < ω) (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    cbd Cₘ nₘ ω s t ≤ (2 * |rmK Cₘ nₘ| + 2) * ((s : ℝ) * t * ((min s t : ℕ) : ℝ) ^ (ω - 2)) := by
  unfold cbd
  rcases le_total s t with h | h
  · rw [min_eq_left h, max_eq_right h]; push_cast
    exact aux_term _ _ _ _ (by exact_mod_cast hs) (by exact_mod_cast h) hω
  · rw [min_eq_right h, max_eq_left h]; push_cast
    have := aux_term (t : ℝ) s (rmK Cₘ nₘ) ω (by exact_mod_cast ht) (by exact_mod_cast h) hω
    calc _ ≤ _ := this
      _ = _ := by ring

noncomputable def rho (ω : ℝ) : ℝ := (2 : ℝ) ^ ((ω - 2) / 2)

theorem one_lt_rho {ω : ℝ} (hω : 2 < ω) : 1 < rho ω :=
  Real.one_lt_rpow (by norm_num) (by linarith)

theorem two_pow_rpow (k : ℕ) (c : ℝ) : ((2 : ℝ) ^ k) ^ c = ((2 : ℝ) ^ c) ^ k := by
  rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num), mul_comm]

theorem min_rpow_le {ω : ℝ} (hω : 2 < ω) (p q : ℕ) :
    (((min (2 ^ p) (2 ^ q) : ℕ)) : ℝ) ^ (ω - 2) ≤ rho ω ^ (p + q) := by
  set m : ℝ := ((min (2 ^ p) (2 ^ q) : ℕ) : ℝ)
  have hm0 : 0 ≤ m := by positivity
  have hmp : m ≤ 2 ^ p := by simp only [m]; exact_mod_cast min_le_left _ _
  have hmq : m ≤ 2 ^ q := by simp only [m]; exact_mod_cast min_le_right _ _
  have hsq : m ^ 2 ≤ (2:ℝ) ^ (p + q) := by
    rw [pow_add, sq]; exact mul_le_mul hmp hmq hm0 (by positivity)
  have hc : 0 ≤ (ω - 2) / 2 := by linarith
  calc m ^ (ω - 2) = (m ^ 2) ^ ((ω - 2) / 2) := by
        rw [← Real.rpow_natCast_mul hm0]; congr 1; push_cast; ring
    _ ≤ ((2:ℝ) ^ (p + q)) ^ ((ω - 2) / 2) := Real.rpow_le_rpow (by positivity) hsq hc
    _ = rho ω ^ (p + q) := by rw [two_pow_rpow]; rfl

theorem term_le (Cₘ : ℝ) (nₘ : ℕ) {ω : ℝ} (hω : 2 < ω) (p q : ℕ) :
    cbd Cₘ nₘ ω (2 ^ p) (2 ^ q) ≤
      (2 * |rmK Cₘ nₘ| + 2) * ((2:ℝ) ^ p * 2 ^ q * rho ω ^ (p + q)) := by
  refine (cbd_le Cₘ nₘ hω _ _ (Nat.one_le_two_pow) (Nat.one_le_two_pow)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (min_rpow_le hω p q) (by positivity)

theorem geom_le {ρ : ℝ} (hρ : 1 < ρ) (H : ℕ) :
    ∑ a ∈ range H, ρ ^ (H - a - 1) ≤ ρ ^ H / (ρ - 1) := by
  have e : ∑ a ∈ range H, ρ ^ (H - a - 1) = ∑ j ∈ range H, ρ ^ j := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj; congr 1; omega
  rw [e, geom_sum_eq hρ.ne', div_le_div_iff_of_pos_right (by linarith)]
  linarith

theorem total_le (Cₘ : ℝ) (nₘ : ℕ) {ω : ℝ} (hω : 2 < ω) (H : ℕ) :
    ∑ a ∈ range H, ∑ x ∈ range (2 ^ a), ∑ b ∈ range H, ∑ y ∈ range (2 ^ b),
      cbd Cₘ nₘ ω (2 ^ (H - a - 1)) (2 ^ (H - b - 1)) ≤
    (2 * |rmK Cₘ nₘ| + 2) / (rho ω - 1) ^ 2 * (((2 ^ H : ℕ) : ℝ)) ^ ω := by
  set K := 2 * |rmK Cₘ nₘ| + 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hρ := one_lt_rho hω
  have step : ∀ a ∈ range H, ∑ x ∈ range (2 ^ a), ∑ b ∈ range H, ∑ y ∈ range (2 ^ b),
      cbd Cₘ nₘ ω (2 ^ (H - a - 1)) (2 ^ (H - b - 1)) ≤
      ∑ b ∈ range H, K * (4 : ℝ) ^ (H - 1) * ((rho ω) ^ (H - a - 1) * (rho ω) ^ (H - b - 1)) := by
    intro a ha
    rw [Finset.mem_range] at ha
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    rw [Finset.mem_range] at hb
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have ht := term_le Cₘ nₘ hω (H - a - 1) (H - b - 1)
    have e1 : (2:ℝ) ^ a * 2 ^ (H - a - 1) = 2 ^ (H - 1) := by rw [← pow_add]; congr 1; omega
    have e2 : (2:ℝ) ^ b * 2 ^ (H - b - 1) = 2 ^ (H - 1) := by rw [← pow_add]; congr 1; omega
    have e4 : (4:ℝ) ^ (H - 1) = 2 ^ (H - 1) * 2 ^ (H - 1) := by
      rw [← mul_pow]; norm_num
    calc ((2 ^ a : ℕ) : ℝ) * (((2 ^ b : ℕ) : ℝ) * cbd Cₘ nₘ ω (2 ^ (H - a - 1)) (2 ^ (H - b - 1)))
        ≤ (2:ℝ) ^ a * ((2:ℝ) ^ b * (K * ((2:ℝ) ^ (H - a - 1) * 2 ^ (H - b - 1) *
            (rho ω) ^ (H - a - 1 + (H - b - 1))))) := by
          push_cast
          gcongr
      _ = K * ((2:ℝ) ^ a * 2 ^ (H - a - 1)) * ((2:ℝ) ^ b * 2 ^ (H - b - 1)) *
            ((rho ω) ^ (H - a - 1) * (rho ω) ^ (H - b - 1)) := by rw [pow_add]; ring
      _ = K * (4 : ℝ) ^ (H - 1) * ((rho ω) ^ (H - a - 1) * (rho ω) ^ (H - b - 1)) := by
          rw [e1, e2, e4]; ring
  refine (Finset.sum_le_sum step).trans ?_
  have hG := geom_le hρ H
  have hG0 : 0 ≤ ∑ a ∈ range H, (rho ω) ^ (H - a - 1) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have e : ∑ a ∈ range H, ∑ b ∈ range H, K * (4 : ℝ) ^ (H - 1) * ((rho ω) ^ (H - a - 1) * (rho ω) ^ (H - b - 1)) =
      K * (4 : ℝ) ^ (H - 1) * ((∑ a ∈ range H, (rho ω) ^ (H - a - 1)) * (∑ b ∈ range H, (rho ω) ^ (H - b - 1))) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  rw [e]
  have hρ2 : (rho ω) ^ 2 = (2:ℝ) ^ (ω - 2) := by
    simp only [rho]; rw [← Real.rpow_mul_natCast (by norm_num)]; congr 1; push_cast; ring
  have h4' : (4:ℝ) * 2 ^ (ω - 2) = 2 ^ ω := by
    rw [show (4:ℝ) = 2 ^ (2:ℝ) by rw [Real.rpow_two]; norm_num, ← Real.rpow_add (by norm_num)]
    congr 1; ring
  have hN : (((2 ^ H : ℕ) : ℝ)) ^ ω = (4:ℝ) ^ H * (rho ω) ^ (2 * H) := by
    push_cast
    rw [pow_mul, hρ2, ← mul_pow, h4', ← Real.rpow_mul_natCast (by norm_num),
      ← Real.rpow_natCast_mul (by norm_num), mul_comm]
  rw [hN]
  have hρ1 : 0 < (rho ω) - 1 := by linarith
  have h4 : (4:ℝ) ^ (H - 1) ≤ 4 ^ H := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsq : (∑ a ∈ range H, (rho ω) ^ (H - a - 1)) * (∑ b ∈ range H, (rho ω) ^ (H - b - 1)) ≤
      ((rho ω) ^ H / ((rho ω) - 1)) ^ 2 := by rw [sq]; exact mul_le_mul hG hG hG0 (by positivity)
  calc K * (4 : ℝ) ^ (H - 1) * ((∑ a ∈ range H, (rho ω) ^ (H - a - 1)) * (∑ b ∈ range H, (rho ω) ^ (H - b - 1)))
      ≤ K * (4 : ℝ) ^ H * ((rho ω) ^ H / ((rho ω) - 1)) ^ 2 := by gcongr
    _ = K / ((rho ω) - 1) ^ 2 * ((4:ℝ) ^ H * (rho ω) ^ (2 * H)) := by
        rw [div_pow, pow_mul, ← pow_mul, ← pow_mul, mul_comm H 2]; field_simp

end Real

end CT

noncomputable def ctK (ω Cₘ : ℝ) (nₘ : ℕ) : ℝ := (2 * |rmK Cₘ nₘ| + 2) / (CT.rho ω - 1) ^ 2

section
variable {F : Type*} [Field F] [DecidableEq F]

noncomputable def crossT (M : AlgebraicProgram F) (nₘ : ℕ) (w sf : ℕ) (κA κB h : IndexExpr)
    (kT : ℕ) : AlgebraicProgram F :=
  .sequence (.setIndex (IE.ia (.literal (w+5)) (.literal 0)) κA) <|
  .sequence (.setIndex (IE.ia (.literal (w+5)) (.literal 1)) κB) <|
  .sequence (.setIndex (IE.ia (.literal (w+5)) (.literal 2)) h) <|
  .sequence (.constant (IE.fa (.literal kT) (.literal 0) (.literal 0)) 0) <|
  .sequence (CT.powProg w) (CT.loopA M nₘ w sf kT)

theorem crossT_spec (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (w sf : ℕ) (κA κB h : IndexExpr) (kT : ℕ) {n : ℕ} {inp : List F}
    (s : MachineState F) (hw : 10 ≤ w) (hsf : 10 ≤ sf)
    (hs : ∀ e ∈ [κA, κB, h], Stab (fun κ => w ≤ κ) n s.indices e)
    (hkF : ∀ k ∈ [kT, κA.eval n s.indices, κB.eval n s.indices], 10 ≤ k ∧ k < sf)
    (hkd : kT ≠ κA.eval n s.indices ∧ kT ≠ κB.eval n s.indices)
    (hfresh : Fresh s) :
    ∃ t, Runs n inp (crossT M nₘ w sf κA κB h kT) s t ∧
      mat t kT 0 0 = ∑ a ∈ range (h.eval n s.indices), ∑ x ∈ range (2^a),
        ∑ b ∈ range (h.eval n s.indices), ∑ y ∈ range (2^b),
          trTerm (mat s (κA.eval n s.indices)) (mat s (κB.eval n s.indices)) (h.eval n s.indices) a x b y ∧
      Eff (fun κ => κ = kT ∨ sf ≤ κ ∨ κ = KBUF ∨ κ = KOBUF)
        (fun κ => w ≤ κ ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT) s t ∧
      (t.cost : ℝ) ≤ s.cost + ctK ω Cₘ nₘ * ((2 ^ h.eval n s.indices : ℕ) : ℝ) ^ ω := by
  obtain ⟨hkT, hvA, hvB⟩ : (10 ≤ kT ∧ kT < sf) ∧ (10 ≤ κA.eval n s.indices ∧ κA.eval n s.indices < sf) ∧
      (10 ≤ κB.eval n s.indices ∧ κB.eval n s.indices < sf) :=
    ⟨hkF _ (by simp), hkF _ (by simp), hkF _ (by simp)⟩
  set vA := κA.eval n s.indices with hvAdef
  set vB := κB.eval n s.indices with hvBdef
  set H := h.eval n s.indices with hHdef
  have hKC : w + 5 ≠ KCTR := by simp only [KCTR]; omega
  have r1 := runs_setI (n := n) (inp := inp) (.literal (w+5)) (.literal 0) κA s
  simp only [IndexExpr.eval] at r1
  set s1 := setArr s (w+5) 0 vA with hs1
  have ag1 : AgreeI (fun κ => w ≤ κ) s1.indices s.indices :=
    agreeI_setArr s (w+5) 0 vA _ (by omega)
  have r2 := runs_setI (n := n) (inp := inp) (.literal (w+5)) (.literal 1) κB s1
  simp only [IndexExpr.eval] at r2
  rw [hs κB (by simp) _ ag1] at r2
  set s2 := setArr s1 (w+5) 1 vB with hs2
  have ag2 : AgreeI (fun κ => w ≤ κ) s2.indices s.indices :=
    (agreeI_setArr s1 (w+5) 1 vB _ (by omega)).trans ag1 (fun _ h => h)
  have r3 := runs_setI (n := n) (inp := inp) (.literal (w+5)) (.literal 2) h s2
  simp only [IndexExpr.eval] at r3
  rw [hs h (by simp) _ ag2] at r3
  set s3 := setArr s2 (w+5) 2 H with hs3
  have r4 := runs_const (n := n) (inp := inp) (.literal kT) (.literal 0) (.literal 0) (0 : F) s3
  simp only [IndexExpr.eval] at r4
  set s4 := setMat s3 kT 0 0 0 with hs4
  have hH4 : arr s4 (w+5) 2 = H := by simp [s4, s3]
  obtain ⟨s5, r5, hP5, e5, c5⟩ := CT.pow_spec (n := n) (inp := inp) w H s4 hw hH4
  have e4 : Eff (CT.KFt sf kT) (CT.KIall w) s s4 :=
    ((((Eff.setArr s (w+5) 0 vA hKC).trans (Eff.setArr s1 (w+5) 1 vB hKC)).trans
      (Eff.setArr s2 (w+5) 2 H hKC)).trans (Eff.setMat s3 kT 0 0 (0 : F))).mono
      (fun κ h => by simp only [or_false, false_or] at h; exact Or.inl h)
      (fun κ h => by simp only [CT.KIall]; simp only [or_false, or_self] at h; omega)
  have h5 : ¬ (w + 5 = w + 4 ∨ w + 5 = w + 7) := by omega
  have core5 : CT.Core s s5 w sf kT vA vB H :=
    ⟨(e4.trans e5).mono (fun κ h => by rcases h with h | h; exact h; exact h.elim)
      (fun κ h => by rcases h with h | h; exact h; simp only [CT.KIall]; omega),
     by rw [e5.frI _ h5]; simp [s4, s3, s2, s1],
     by rw [e5.frI _ h5]; simp [s4, s3, s2, s1],
     by rw [e5.frI _ h5]; simp [s4, s3, s2, s1], hP5⟩
  obtain ⟨t, rt, ct, hm, hc⟩ := CT.lvA M hM hω hω3 w sf kT s hw hsf hkT hvA hvB hkd hfresh
    (n := n) (inp := inp) s5 core5
  have hm5 : mat s5 kT 0 0 = 0 := by rw [e5.frF _ id]; simp [s4]
  have hc5 : (s5.cost : ℝ) = s.cost := by rw [c5]; simp [s4, s3, s2, s1]
  refine ⟨t, Runs.seq r1 (Runs.seq r2 (Runs.seq r3 (Runs.seq r4 (Runs.seq r5 rt)))), ?_, ct.eff, ?_⟩
  · rw [hm, hm5, zero_add]
  · have := CT.total_le Cₘ nₘ hω H
    unfold ctK
    linarith

theorem ctK_pos {ω Cₘ : ℝ} {nₘ : ℕ} (hω : 2 < ω) (hC : 0 < Cₘ) : 0 < ctK ω Cₘ nₘ := by
  unfold ctK
  exact div_pos (by positivity) (pow_pos (sub_pos.2 (CT.one_lt_rho hω)) 2)

end
end OPS
end


