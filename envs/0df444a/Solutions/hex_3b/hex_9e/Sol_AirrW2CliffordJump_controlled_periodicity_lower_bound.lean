-- Prove2me | solution 1 for AirrW2CliffordJump.controlled_periodicity_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T09:04:30.201654+00:00
-- url     : https://prove2.me/submissions/51fd384a-c918-41a7-b9aa-41b17e0d3b04

import Mathlib
import Definitions.hex_29.hex_9c.Def_AirrW2CliffordJump
set_option autoImplicit false
open Matrix
open AirrW2CliffordJump

namespace CJ2

def eqv (n : ℕ) : Fin (2 ^ (n + 1)) ≃ Fin (2 ^ n) ⊕ Fin (2 ^ n) :=
  (finCongr (by ring)).trans finSumFinEquiv.symm

abbrev M1 (n : ℕ) := Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ
abbrev MB (n : ℕ) := Matrix (Fin (2 ^ n) ⊕ Fin (2 ^ n)) (Fin (2 ^ n) ⊕ Fin (2 ^ n)) ℂ

def blk {n : ℕ} (M : M1 n) : MB n := M.submatrix (eqv n).symm (eqv n).symm
def unblk {n : ℕ} (N : MB n) : M1 n := N.submatrix (eqv n) (eqv n)

lemma blk_mul {n : ℕ} (M N : M1 n) : blk (M * N) = blk M * blk N := by
  unfold blk
  exact (Matrix.submatrix_mul_equiv M N (eqv n).symm (eqv n).symm (eqv n).symm).symm

lemma blk_ct {n : ℕ} (M : M1 n) : blk Mᴴ = (blk M)ᴴ := by
  unfold blk
  exact Matrix.conjTranspose_submatrix M _ _ |>.symm

lemma unblk_blk {n : ℕ} (M : M1 n) : unblk (blk M) = M := by
  unfold unblk blk
  ext i j; simp

lemma blk_unblk {n : ℕ} (N : MB n) : blk (unblk N) = N := by
  unfold unblk blk
  ext i j; simp

lemma blk_inj {n : ℕ} {M N : M1 n} (h : blk M = blk N) : M = N := by
  rw [← unblk_blk M, h, unblk_blk]

lemma eqv_symm_inl {n : ℕ} (i : Fin (2 ^ n)) : ((eqv n).symm (Sum.inl i)).val = i.val := by
  simp [eqv, finSumFinEquiv]

lemma eqv_symm_inr {n : ℕ} (i : Fin (2 ^ n)) : ((eqv n).symm (Sum.inr i)).val = 2 ^ n + i.val := by
  simp [eqv, finSumFinEquiv]; omega

lemma blk_ctrl {n : ℕ} (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    blk (ctrlGate U) = fromBlocks 1 0 0 U := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
  simp [blk, ctrlGate, eqv_symm_inl, eqv_symm_inr, Matrix.one_apply, Fin.ext_iff]


def Xm (n : ℕ) : M1 n := unblk (fromBlocks 0 1 1 0)

def Wk {n : ℕ} (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (k : ℕ) : M1 n :=
  unblk (fromBlocks 0 ((Uᴴ) ^ k) (U ^ k) 0)

lemma Wk_step {n : ℕ} (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (k : ℕ) :
    Wk U k * Xm n * (Wk U k)ᴴ = Wk U (k + k) := by
  apply blk_inj
  rw [blk_mul, blk_mul, blk_ct]
  simp only [Wk, Xm, blk_unblk]
  rw [fromBlocks_conjTranspose]
  simp [fromBlocks_multiply, Matrix.conjTranspose_pow, pow_add]

lemma ctrl_step {n : ℕ} (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ctrlGate U * Xm n * (ctrlGate U)ᴴ = Wk U 1 := by
  apply blk_inj
  rw [blk_mul, blk_mul, blk_ct]
  simp only [Wk, Xm, blk_unblk, blk_ctrl]
  rw [fromBlocks_conjTranspose]
  simp [fromBlocks_multiply]

lemma Wk_pow {n : ℕ} (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hX : IsPauli (n + 1) (Xm n)) (j : ℕ) :
    ∀ t, InClifford (n + 1) (t + j + 1) (Wk U 1) → InClifford (n + 1) (t + 1) (Wk U (2 ^ j)) := by
  induction j with
  | zero => intro t h; simpa using h
  | succ j ih =>
    intro t h
    have h1 := ih (t + 1) (by
      have : t + 1 + j + 1 = t + (j + 1) + 1 := by ring
      rw [this]; exact h)
    have h2 := h1
    rw [show t + 1 + 1 = t + 2 by ring] at h2
    have := h2.2 _ hX
    rw [Wk_step] at this
    rw [pow_succ, mul_two]
    exact this



lemma bit_inr (j n i : ℕ) (hj : j < n) : (2 ^ n + i) / 2 ^ j % 2 = i / 2 ^ j % 2 := by
  have h : 2 ^ n = 2 ^ j * 2 ^ (n - j) := by rw [← pow_add]; congr 1; omega
  rw [h, Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ j)]
  have h2 : 2 ^ (n - j) % 2 = 0 := by
    obtain ⟨d, hd⟩ : ∃ d, n - j = d + 1 := ⟨n - j - 1, by omega⟩
    rw [hd, pow_succ]; simp
  rw [Nat.add_mod, h2]; simp

lemma pt_split {n : ℕ} (spec : Fin (n + 1) → Fin 4) (r c : Fin (2 ^ (n + 1))) :
    pauliTensor spec r c =
      (∏ j : Fin n, pauli1 (spec j.castSucc) ⟨(r.val / 2 ^ j.val) % 2, Nat.mod_lt _ (by decide)⟩
          ⟨(c.val / 2 ^ j.val) % 2, Nat.mod_lt _ (by decide)⟩) *
      pauli1 (spec (Fin.last n)) ⟨(r.val / 2 ^ n) % 2, Nat.mod_lt _ (by decide)⟩
          ⟨(c.val / 2 ^ n) % 2, Nat.mod_lt _ (by decide)⟩ := by
  unfold pauliTensor
  rw [Matrix.of_apply, Fin.prod_univ_castSucc]
  simp

lemma top_inl (n i : ℕ) (hi : i < 2 ^ n) : i / 2 ^ n % 2 = 0 := by
  rw [Nat.div_eq_of_lt hi]

lemma top_inr (n i : ℕ) (hi : i < 2 ^ n) : (2 ^ n + i) / 2 ^ n % 2 = 1 := by
  have : (2 ^ n + i) / 2 ^ n = 1 := by
    rw [Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt hi]
  rw [this]



noncomputable def Tp {n : ℕ} (spec : Fin (n + 1) → Fin 4) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  pauliTensor (fun j : Fin n => spec j.castSucc)

lemma pt_ent {n : ℕ} (spec : Fin (n + 1) → Fin 4) (r c : Fin (2 ^ (n + 1))) (i j : Fin (2 ^ n))
    (a b : Fin 2) (hr : ∀ l : ℕ, l < n → r.val / 2 ^ l % 2 = i.val / 2 ^ l % 2)
    (hc : ∀ l : ℕ, l < n → c.val / 2 ^ l % 2 = j.val / 2 ^ l % 2)
    (hra : r.val / 2 ^ n % 2 = a.val) (hcb : c.val / 2 ^ n % 2 = b.val) :
    pauliTensor spec r c = Tp spec i j * pauli1 (spec (Fin.last n)) a b := by
  rw [pt_split]
  congr 1
  · unfold Tp pauliTensor
    rw [Matrix.of_apply]
    apply Finset.prod_congr rfl
    intro l _
    exact congrArg₂ (fun a b => pauli1 (spec l.castSucc) a b) (Fin.ext (hr _ l.isLt)) (Fin.ext (hc _ l.isLt))
  · exact congrArg₂ (fun a b => pauli1 (spec (Fin.last n)) a b) (Fin.ext hra) (Fin.ext hcb)


lemma lowL {n : ℕ} (i : Fin (2 ^ n)) : ∀ l : ℕ, l < n →
    ((eqv n).symm (Sum.inl i)).val / 2 ^ l % 2 = i.val / 2 ^ l % 2 := fun l _ => by
  rw [eqv_symm_inl]
lemma lowR {n : ℕ} (i : Fin (2 ^ n)) : ∀ l : ℕ, l < n →
    ((eqv n).symm (Sum.inr i)).val / 2 ^ l % 2 = i.val / 2 ^ l % 2 := fun l hl => by
  rw [eqv_symm_inr]; exact bit_inr l n _ hl
lemma topL {n : ℕ} (i : Fin (2 ^ n)) :
    ((eqv n).symm (Sum.inl i)).val / 2 ^ n % 2 = (0 : Fin 2).val := by
  rw [eqv_symm_inl, top_inl _ _ i.isLt]; rfl
lemma topR {n : ℕ} (i : Fin (2 ^ n)) :
    ((eqv n).symm (Sum.inr i)).val / 2 ^ n % 2 = (1 : Fin 2).val := by
  rw [eqv_symm_inr, top_inr _ _ i.isLt]; rfl

lemma blk_pt_ll {n : ℕ} (spec : Fin (n + 1) → Fin 4) (i j : Fin (2 ^ n)) :
    blk (pauliTensor spec) (Sum.inl i) (Sum.inl j) = Tp spec i j * pauli1 (spec (Fin.last n)) 0 0 :=
  pt_ent spec _ _ i j 0 0 (lowL i) (lowL j) (topL i) (topL j)
lemma blk_pt_lr {n : ℕ} (spec : Fin (n + 1) → Fin 4) (i j : Fin (2 ^ n)) :
    blk (pauliTensor spec) (Sum.inl i) (Sum.inr j) = Tp spec i j * pauli1 (spec (Fin.last n)) 0 1 :=
  pt_ent spec _ _ i j 0 1 (lowL i) (lowR j) (topL i) (topR j)
lemma blk_pt_rl {n : ℕ} (spec : Fin (n + 1) → Fin 4) (i j : Fin (2 ^ n)) :
    blk (pauliTensor spec) (Sum.inr i) (Sum.inl j) = Tp spec i j * pauli1 (spec (Fin.last n)) 1 0 :=
  pt_ent spec _ _ i j 1 0 (lowR i) (lowL j) (topR i) (topL j)
lemma blk_pt_rr {n : ℕ} (spec : Fin (n + 1) → Fin 4) (i j : Fin (2 ^ n)) :
    blk (pauliTensor spec) (Sum.inr i) (Sum.inr j) = Tp spec i j * pauli1 (spec (Fin.last n)) 1 1 :=
  pt_ent spec _ _ i j 1 1 (lowR i) (lowR j) (topR i) (topR j)



lemma pt_zero (n : ℕ) : pauliTensor (fun _ : Fin n => (0 : Fin 4)) = 1 := by
  ext r c
  unfold pauliTensor
  rw [Matrix.of_apply, Matrix.one_apply]
  have h1 : ∀ j : Fin n, pauli1 0 ⟨(r.val / 2 ^ j.val) % 2, Nat.mod_lt _ (by decide)⟩
      ⟨(c.val / 2 ^ j.val) % 2, Nat.mod_lt _ (by decide)⟩ =
      if (r.val / 2 ^ j.val) % 2 = (c.val / 2 ^ j.val) % 2 then 1 else 0 := by
    intro j
    have h2 : ∀ a b : Fin 2, pauli1 0 a b = if a = b then 1 else 0 := by
      intro a b; fin_cases a <;> fin_cases b <;> simp [pauli1]
    rw [h2]; simp [Fin.ext_iff]
  simp only [h1]
  rw [Finset.prod_boole]
  have : (∀ j : Fin n, (r.val / 2 ^ j.val) % 2 = (c.val / 2 ^ j.val) % 2) ↔ r = c := by
    constructor
    · intro h
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < n
      · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, h ⟨i, hi⟩]
      · have a1 : r.val < 2 ^ i := lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
        have a2 : c.val < 2 ^ i := lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [Nat.testBit_lt_two_pow a1, Nat.testBit_lt_two_pow a2]
    · rintro rfl _; rfl
  simp only [Finset.mem_univ, true_implies, this]

def specX (n : ℕ) : Fin (n + 1) → Fin 4 := fun j => if j = Fin.last n then 1 else 0

lemma Tp_specX (n : ℕ) : Tp (specX n) = 1 := by
  have : (fun j : Fin n => specX n j.castSucc) = fun _ => 0 := by
    funext j; simp [specX, Fin.castSucc_ne_last]
  unfold Tp; rw [this]; exact pt_zero n

lemma Xm_eq (n : ℕ) : Xm n = pauliTensor (specX n) := by
  apply blk_inj
  unfold Xm
  rw [blk_unblk]
  ext a b
  rcases a with i | i <;> rcases b with j | j
  · rw [blk_pt_ll, Tp_specX]; simp [specX, pauli1]
  · rw [blk_pt_lr, Tp_specX]; simp [specX, pauli1, Matrix.one_apply]
  · rw [blk_pt_rl, Tp_specX]; simp [specX, pauli1, Matrix.one_apply]
  · rw [blk_pt_rr, Tp_specX]; simp [specX, pauli1]

lemma Xm_pauli (n : ℕ) : IsPauli (n + 1) (Xm n) :=
  ⟨1, specX n, Or.inl rfl, by rw [Xm_eq, one_smul]⟩



lemma ct_pow_mul {n : ℕ} (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hU : Uᴴ * U = 1) (k : ℕ) :
    (Uᴴ) ^ k * U ^ k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (Uᴴ) ^ (k + 1) * U ^ (k + 1) = (Uᴴ) ^ k * (Uᴴ * U) * U ^ k := by
          rw [pow_succ, pow_succ']; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one, ih]

lemma phase_mul_I (ph : ℂ) (h : IsPauliPhase ph) : IsPauliPhase (ph * Complex.I) := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [IsPauliPhase]

lemma pauli_extract {n : ℕ} (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hU : Uᴴ * U = 1) (k : ℕ)
    (h : IsPauli (n + 1) (Wk U k)) : IsPauli n (U ^ k) := by
  obtain ⟨ph, spec, hph, hP⟩ := h
  have key : ∀ i j, (U ^ k) i j = ph * (Tp spec i j * pauli1 (spec (Fin.last n)) 1 0) := by
    intro i j
    have := congrFun (congrFun (congrArg blk hP) (Sum.inr i)) (Sum.inl j)
    simp only [Wk, blk_unblk] at this
    have e : blk (ph • pauliTensor spec) (Sum.inr i) (Sum.inl j) = ph * blk (pauliTensor spec) (Sum.inr i) (Sum.inl j) := rfl
    rw [e, blk_pt_rl] at this
    simpa [Matrix.fromBlocks] using this
  have hne : U ^ k ≠ 0 := by
    intro h0
    have := ct_pow_mul U hU k
    rw [h0, Matrix.mul_zero] at this
    have h00 := congrFun (congrFun this ⟨0, by positivity⟩) ⟨0, by positivity⟩
    simp at h00
  generalize hs : spec (Fin.last n) = s at key
  fin_cases s
  · exfalso; apply hne; ext i j; rw [key]; simp [pauli1]
  · refine ⟨ph, fun j => spec j.castSucc, hph, ?_⟩
    ext i j; rw [key]; simp [pauli1, Tp]
  · refine ⟨ph * Complex.I, fun j => spec j.castSucc, phase_mul_I ph hph, ?_⟩
    ext i j; rw [key]; simp [pauli1, Tp]; ring
  · exfalso; apply hne; ext i j; rw [key]; simp [pauli1]



theorem main (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hU : IsUnitary U) (hpow : ¬ IsPauli n (U ^ (2 ^ (m - 1)))) :
    ¬ InClifford (n + 1) (m + 1) (ctrlGate U) := by
  intro hC
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  have h1 := hC.2 _ (Xm_pauli n)
  rw [ctrl_step] at h1
  have h2 := Wk_pow U (Xm_pauli n) t 0 (by simpa [Nat.add_comm] using h1)
  exact hpow (pauli_extract U hU _ h2)

end CJ2

theorem solution (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hU : AirrW2CliffordJump.IsUnitary U)
    (hpow : ¬ AirrW2CliffordJump.IsPauli n (U ^ (2 ^ (m - 1)))) :
    ¬ AirrW2CliffordJump.InClifford (n + 1) (m + 1) (AirrW2CliffordJump.ctrlGate U) :=
  CJ2.main n m hn hm U hU hpow
