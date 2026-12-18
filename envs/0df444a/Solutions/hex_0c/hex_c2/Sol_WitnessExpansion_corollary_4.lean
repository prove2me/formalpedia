-- Prove2me | solution 1 for WitnessExpansion.corollary_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:04:10.084722+00:00
-- url     : https://prove2.me/submissions/29e6b2d0-500c-427f-9051-028ed25e942a

import Mathlib
import Definitions.hex_1d.hex_33.Def_WitnessExpansion_Fermion
import Theorems.hex_c2.hex_e3.Thm_WitnessExpansion_lemma_12
import Theorems.hex_8b.hex_9d.Thm_WitnessExpansion_lemma_13
import Theorems.hex_a1.hex_4d.Thm_WitnessExpansion_lemma_14
import Theorems.hex_58.hex_00.Thm_WitnessExpansion_lemma_15
import Theorems.hex_3c.hex_cb.Thm_WitnessExpansion_lemma_16

set_option autoImplicit false

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section
namespace WitnessExpansion
open FermiCap.Gaussian

theorem ps_mul {n : ℕ} (σ τ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    pauliString σ * pauliString τ = pauliString (fun k => σ k * τ k) := by
  ext x y
  simp only [Matrix.mul_apply, pauliString]
  rw [Finset.prod_congr rfl (fun k _ => (Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ => rfl) : _ = _)),
    Finset.prod_univ_sum]
  rw [show Fintype.piFinset (fun (_ : Fin n) => (Finset.univ : Finset (Fin 2))) = Finset.univ by
      ext z; simp]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

theorem ps_one (n : ℕ) : pauliString (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [pauliString, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

theorem ps_transpose {n : ℕ} (σ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliString σ)ᵀ = pauliString (fun k => (σ k)ᵀ) := by
  ext x y; simp [pauliString, Matrix.transpose_apply]

theorem ps_conjTranspose {n : ℕ} (σ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliString σ)ᴴ = pauliString (fun k => (σ k)ᴴ) := by
  ext x y
  simp only [pauliString, Matrix.conjTranspose_apply, star_prod]

theorem ps_smul {n : ℕ} (c : Fin n → ℂ) (σ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    pauliString (fun k => c k • σ k) = (∏ k, c k) • pauliString σ := by
  ext x y
  simp [pauliString, Finset.prod_mul_distrib]



def mjSite (n : ℕ) (p : Fin (2 * n)) (k : Fin n) : Matrix (Fin 2) (Fin 2) ℂ :=
  if k.val < p.val / 2 then pauliZ
  else if k.val = p.val / 2 then (if p.val % 2 = 0 then pauliX else pauliY) else 1

theorem majorana_eq (n : ℕ) (p : Fin (2 * n)) : majorana n p = pauliString (mjSite n p) := rfl

theorem mjSite_sq (n : ℕ) (p : Fin (2 * n)) (k : Fin n) : mjSite n p k * mjSite n p k = 1 := by
  unfold mjSite; split_ifs <;>
  (ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two])

theorem mjSite_herm (n : ℕ) (p : Fin (2 * n)) (k : Fin n) : (mjSite n p k)ᴴ = mjSite n p k := by
  unfold mjSite; split_ifs <;>
  (ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply])

theorem mjSite_T (n : ℕ) (p : Fin (2 * n)) (k : Fin n) :
    (mjSite n p k)ᵀ = (if k.val = p.val / 2 ∧ p.val % 2 = 1 then (-1 : ℂ) else 1) • mjSite n p k := by
  unfold mjSite; split_ifs <;> first | omega |
  (ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.transpose_apply])

theorem mjSite_anti (n : ℕ) (p q : Fin (2 * n)) (hpq : p.val ≠ q.val) (k : Fin n) :
    mjSite n p k * mjSite n q k =
      (if k.val = min (p.val / 2) (q.val / 2) then (-1 : ℂ) else 1) • (mjSite n q k * mjSite n p k) := by
  unfold mjSite; split_ifs <;> first | (exfalso; omega) |
  (ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two])

theorem maj_sq (n : ℕ) (p : Fin (2 * n)) : majorana n p * majorana n p = 1 := by
  rw [majorana_eq, ps_mul, ← ps_one]; congr 1; funext k; exact mjSite_sq n p k

theorem maj_herm (n : ℕ) (p : Fin (2 * n)) : (majorana n p)ᴴ = majorana n p := by
  rw [majorana_eq, ps_conjTranspose]; congr 1; funext k; exact mjSite_herm n p k

theorem maj_T (n : ℕ) (p : Fin (2 * n)) :
    (majorana n p)ᵀ = (if p.val % 2 = 1 then (-1 : ℂ) else 1) • majorana n p := by
  have hk : p.val / 2 < n := by omega
  rw [majorana_eq, ps_transpose]
  rw [show (fun k => (mjSite n p k)ᵀ) = fun k => (if k.val = p.val / 2 ∧ p.val % 2 = 1 then (-1 : ℂ) else 1) • mjSite n p k from
    funext fun k => mjSite_T n p k, ps_smul]
  congr 1
  have : (∏ k : Fin n, (if k.val = p.val / 2 ∧ p.val % 2 = 1 then (-1 : ℂ) else 1)) =
      ∏ k : Fin n, (if k = ⟨p.val / 2, hk⟩ then (if p.val % 2 = 1 then (-1 : ℂ) else 1) else 1) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases h : k = ⟨p.val / 2, hk⟩
    · subst h; simp
    · have : k.val ≠ p.val / 2 := fun h' => h (Fin.ext h')
      simp [h, this]
  rw [this, Finset.prod_ite_eq']; simp

theorem maj_anti (n : ℕ) (p q : Fin (2 * n)) (hpq : p ≠ q) :
    majorana n p * majorana n q = -(majorana n q * majorana n p) := by
  have hv : p.val ≠ q.val := fun h => hpq (Fin.ext h)
  have hk : min (p.val / 2) (q.val / 2) < n := by have := p.2; omega
  rw [majorana_eq, majorana_eq, ps_mul, ps_mul]
  rw [show (fun k => mjSite n p k * mjSite n q k) = fun k =>
    (if k.val = min (p.val / 2) (q.val / 2) then (-1 : ℂ) else 1) • (mjSite n q k * mjSite n p k) from
    funext fun k => mjSite_anti n p q hv k, ps_smul]
  have : (∏ k : Fin n, (if k.val = min (p.val / 2) (q.val / 2) then (-1 : ℂ) else 1)) = -1 := by
    rw [show (∏ k : Fin n, (if k.val = min (p.val / 2) (q.val / 2) then (-1 : ℂ) else 1)) =
      ∏ k : Fin n, (if k = ⟨min (p.val / 2) (q.val / 2), hk⟩ then (-1 : ℂ) else 1) from
      Finset.prod_congr rfl fun k _ => by simp [Fin.ext_iff]]
    rw [Finset.prod_ite_eq']; simp
  rw [this, neg_smul, one_smul]


/-! ### list-product lemmas -/

theorem tri_nat (m : ℕ) : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
  rcases m with _ | k
  · simp
  · have : (k + 1 + 1) * (k + 1) = (k + 1) * (k + 1 - 1) + 2 * (k + 1) := by
      simp only [Nat.add_sub_cancel]; ring
    rw [this, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

theorem list_comm_prod (n : ℕ) (a : Fin (2 * n)) (l : List (Fin (2 * n)))
    (h : ∀ b ∈ l, b ≠ a) :
    (l.map (majorana n)).prod * majorana n a =
      (-1 : ℂ) ^ l.length • (majorana n a * (l.map (majorana n)).prod) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb : b ≠ a := h b (by simp)
    have hl : ∀ c ∈ l, c ≠ a := fun c hc => h c (by simp [hc])
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [mul_assoc, ih hl, mul_smul_comm, ← mul_assoc, ← mul_assoc,
      show majorana n b * majorana n a = -(majorana n a * majorana n b) from maj_anti n b a hb]
    simp [pow_succ, mul_assoc, smul_smul]

theorem list_rev_prod (n : ℕ) (l : List (Fin (2 * n))) (hl : l.Nodup) :
    ((l.map (majorana n)).reverse).prod =
      (-1 : ℂ) ^ (l.length * (l.length - 1) / 2) • (l.map (majorana n)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hn := List.nodup_cons.mp hl
    have h1 := ih hn.2
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one, List.length_cons]
    rw [← List.map_reverse] at *
    rw [h1, smul_mul_assoc, list_comm_prod n a l (fun b hb h => hn.1 (h ▸ hb)), smul_smul,
      ← pow_add, tri_nat]
    simp

theorem list_T_prod (n : ℕ) (l : List (Fin (2 * n))) :
    ((l.map (majorana n)).prod)ᵀ =
      (-1 : ℂ) ^ (l.filter (fun p => p.val % 2 = 1)).length • ((l.map (majorana n)).reverse).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.transpose_mul, ih, maj_T,
      List.reverse_cons, List.prod_append, List.prod_nil, mul_one, List.filter_cons]
    by_cases h : a.val % 2 = 1
    · simp [h, pow_succ, smul_smul, mul_comm]
    · simp [h]


theorem sort_nodup' {n : ℕ} (S : Finset (Fin (2 * n))) : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
theorem sort_len {n : ℕ} (S : Finset (Fin (2 * n))) : (S.sort (· ≤ ·)).length = S.card :=
  Finset.length_sort _

theorem sort_filter_len {n : ℕ} (S : Finset (Fin (2 * n))) (P : Fin (2 * n) → Prop) [DecidablePred P] :
    ((S.sort (· ≤ ·)).filter (fun p => decide (P p))).length = (S.filter P).card := by
  have h1 : ((S.sort (· ≤ ·)).filter (fun p => decide (P p))).Nodup := (sort_nodup' S).filter _
  rw [← List.toFinset_card_of_nodup h1]
  congr 1
  ext x
  simp

/-- (F1) transpose sign of `γ_S`. -/
theorem majProd_T (n : ℕ) (S : Finset (Fin (2 * n))) :
    (majProd n S)ᵀ = (-1 : ℂ) ^ ((S.filter (fun p => p.val % 2 = 1)).card + S.card * (S.card - 1) / 2) •
      majProd n S := by
  unfold majProd
  rw [list_T_prod, list_rev_prod n _ (sort_nodup' S), smul_smul, ← pow_add, sort_len,
    sort_filter_len S (fun p => p.val % 2 = 1)]

/-- (F1) adjoint sign of `γ_S`. -/
theorem majProd_H (n : ℕ) (S : Finset (Fin (2 * n))) :
    (majProd n S)ᴴ = (-1 : ℂ) ^ (S.card * (S.card - 1) / 2) • majProd n S := by
  unfold majProd
  rw [Matrix.conjTranspose_list_prod]
  simp only [List.map_map, Function.comp_def, maj_herm]
  rw [list_rev_prod n _ (sort_nodup' S), sort_len]


/-! ### F2: trace orthogonality -/

theorem list_prod_rev_one (n : ℕ) (l : List (Fin (2 * n))) :
    (l.map (majorana n)).prod * ((l.map (majorana n)).reverse).prod = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.prod_append, List.prod_nil, mul_one]
    calc majorana n a * (l.map (majorana n)).prod * ((l.map (majorana n)).reverse.prod * majorana n a)
        = majorana n a * ((l.map (majorana n)).prod * (l.map (majorana n)).reverse.prod) * majorana n a := by
          simp only [mul_assoc]
      _ = 1 := by rw [ih, mul_one, maj_sq]

theorem list_rev_prod_one (n : ℕ) (l : List (Fin (2 * n))) :
    ((l.map (majorana n)).reverse).prod * (l.map (majorana n)).prod = 1 := by
  have := list_prod_rev_one n l.reverse
  simpa [List.map_reverse] using this

theorem majProd_H_mul (n : ℕ) (S : Finset (Fin (2 * n))) : (majProd n S)ᴴ * majProd n S = 1 := by
  unfold majProd
  rw [Matrix.conjTranspose_list_prod]
  simp only [List.map_map, Function.comp_def, maj_herm]
  exact list_rev_prod_one n _

theorem list_conj_prod (n : ℕ) (a : Fin (2 * n)) (l : List (Fin (2 * n))) (hl : l.Nodup) :
    (l.map (majorana n)).prod * majorana n a =
      (-1 : ℂ) ^ (l.length + (if a ∈ l then 1 else 0)) • (majorana n a * (l.map (majorana n)).prod) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hn := List.nodup_cons.mp hl
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    by_cases hba : b = a
    · subst hba
      have hnb : b ∉ l := hn.1
      rw [mul_assoc, list_comm_prod n b l (fun c hc h => hnb (h ▸ hc)), mul_smul_comm, ← mul_assoc,
        maj_sq]
      simp [hnb, pow_succ]
    · rw [mul_assoc, ih hn.2, mul_smul_comm, ← mul_assoc, ← mul_assoc,
        show majorana n b * majorana n a = -(majorana n a * majorana n b) from maj_anti n b a hba]
      have : (if a ∈ b :: l then 1 else 0) = (if a ∈ l then 1 else 0) := by
        simp [Ne.symm hba]
      rw [this, neg_mul, mul_assoc, smul_neg]
      rw [show l.length + 1 + (if a ∈ l then 1 else 0) = (l.length + (if a ∈ l then 1 else 0)) + 1 by omega,
        pow_succ, mul_smul]
      simp

theorem majProd_conj (n : ℕ) (S : Finset (Fin (2 * n))) (a : Fin (2 * n)) :
    majProd n S * majorana n a =
      (-1 : ℂ) ^ (S.card + (if a ∈ S then 1 else 0)) • (majorana n a * majProd n S) := by
  unfold majProd
  rw [list_conj_prod n a _ (sort_nodup' S), sort_len]
  simp

theorem trace_zero_of_anti {n : ℕ} (M : Op n) (a : Fin (2 * n))
    (h : M * majorana n a = -(majorana n a * M)) : M.trace = 0 := by
  have h1 : M.trace = -M.trace := by
    calc M.trace = (M * majorana n a * majorana n a).trace := by rw [mul_assoc, maj_sq, mul_one]
      _ = (-(majorana n a * M) * majorana n a).trace := by rw [h]
      _ = -(majorana n a * M * majorana n a).trace := by rw [neg_mul, Matrix.trace_neg]
      _ = -M.trace := by rw [Matrix.trace_mul_cycle, maj_sq, one_mul]
  have : (2 : ℂ) * M.trace = 0 := by linear_combination h1
  simpa using this

theorem ite_sum_card (n : ℕ) (S : Finset (Fin (2 * n))) :
    S.card = ∑ q : Fin (2 * n), (if q ∈ S then 1 else 0) := by
  simp [Finset.sum_boole]

theorem exists_anti_index (n : ℕ) (S T : Finset (Fin (2 * n))) (h : S ≠ T) :
    ∃ a : Fin (2 * n), Odd ((S.card + (if a ∈ S then 1 else 0)) + (T.card + (if a ∈ T then 1 else 0))) := by
  obtain ⟨p, hp⟩ : ∃ p, ¬ (p ∈ S ↔ p ∈ T) := by
    by_contra hc; push Not at hc; exact h (Finset.ext hc)
  by_cases hpar : Even (S.card + T.card)
  · refine ⟨p, ?_⟩
    by_cases hS : p ∈ S
    · have hT : p ∉ T := fun x => hp ⟨fun _ => x, fun _ => hS⟩
      simp only [hS, hT, if_true, if_false]
      rcases hpar with ⟨k, hk⟩; exact ⟨k, by omega⟩
    · have hT : p ∈ T := by by_contra hT; exact hp ⟨fun x => absurd x hS, fun x => absurd x hT⟩
      simp only [hS, hT, if_true, if_false]
      rcases hpar with ⟨k, hk⟩; exact ⟨k, by omega⟩
  · have hodd : Odd (S.card + T.card) := Nat.not_even_iff_odd.mp hpar
    by_contra hc
    push Not at hc
    have key : ∀ q : Fin (2 * n), (if q ∈ S then 1 else 0) + (if q ∈ T then 1 else 0) = 1 := by
      intro q
      have := hc q
      rw [Nat.not_odd_iff_even] at this
      rcases this with ⟨k, hk⟩
      rcases hodd with ⟨m, hm⟩
      by_cases hS : q ∈ S <;> by_cases hT : q ∈ T <;> simp [hS, hT] at hk ⊢ <;> omega
    have hsum : S.card + T.card = 2 * n := by
      rw [ite_sum_card n S, ite_sum_card n T, ← Finset.sum_add_distrib]
      simp [key]
    rcases hodd with ⟨m, hm⟩
    omega

theorem trace_majProd_mul_ne (n : ℕ) (S T : Finset (Fin (2 * n))) (h : S ≠ T) :
    (majProd n S * majProd n T).trace = 0 := by
  obtain ⟨a, ha⟩ := exists_anti_index n S T h
  refine trace_zero_of_anti _ a ?_
  rw [mul_assoc, majProd_conj, mul_smul_comm, ← mul_assoc, majProd_conj, smul_mul_assoc, smul_smul,
    mul_assoc, ← pow_add]
  have : (-1 : ℂ) ^ ((T.card + (if a ∈ T then 1 else 0)) + (S.card + (if a ∈ S then 1 else 0))) = -1 := by
    rw [add_comm]; exact Odd.neg_one_pow ha
  rw [this]; simp

/-- (F2) trace orthogonality of the Majorana products. -/
theorem trace_majProd_H_mul (n : ℕ) (S T : Finset (Fin (2 * n))) :
    ((majProd n S)ᴴ * majProd n T).trace = if S = T then (2 : ℂ) ^ n else 0 := by
  by_cases h : S = T
  · subst h; rw [majProd_H_mul]; simp [Matrix.trace_one]
  · rw [if_neg h, majProd_H, smul_mul_assoc, Matrix.trace_smul, trace_majProd_mul_ne n S T h, smul_zero]


theorem majProd_linInd (n : ℕ) : LinearIndependent ℂ (fun S : Finset (Fin (2 * n)) => majProd n S) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg T
  have h := congrArg (fun M => ((majProd n T)ᴴ * M).trace) hg
  simp only [Finset.mul_sum, mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, trace_majProd_H_mul,
    mul_zero, Matrix.trace_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_eq_mul] at h
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : g T * (2 : ℂ) ^ n = 0 := by
    simpa [Matrix.trace_zero, Finset.sum_ite_eq', smul_eq_mul, mul_zero] using h
  exact (mul_eq_zero.mp h3).resolve_right h2

theorem majProd_span (n : ℕ) :
    Submodule.span ℂ (Set.range (fun S : Finset (Fin (2 * n)) => majProd n S)) = ⊤ := by
  haveI : Nonempty (Finset (Fin (2 * n))) := ⟨∅⟩
  apply (majProd_linInd n).span_eq_top_of_card_eq_finrank
  rw [Module.finrank_matrix]
  simp [Fintype.card_finset, Fintype.card_fun, pow_mul, ← pow_add, two_mul]

/-- (F2) completeness of the Majorana products. -/
theorem majProd_complete (n : ℕ) (X : Op n) :
    X = ((2 : ℂ) ^ n)⁻¹ • ∑ S : Finset (Fin (2 * n)), ((majProd n S)ᴴ * X).trace • majProd n S := by
  have hX : X ∈ Submodule.span ℂ (Set.range (fun S : Finset (Fin (2 * n)) => majProd n S)) := by
    rw [majProd_span]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hX
  have htr : ∀ T, ((majProd n T)ᴴ * X).trace = c T * (2 : ℂ) ^ n := by
    intro T
    rw [← hc]
    simp only [Finset.mul_sum, mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul,
      trace_majProd_H_mul, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  conv_lhs => rw [← hc]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [htr, smul_smul]
  congr 1
  field_simp


/-! ### F3: SWAP -/

/-- The swap operator on two copies of `n` qubits. -/
def swapOp (n : ℕ) : Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ :=
  fun ab cd => if ab.1 = cd.2 ∧ ab.2 = cd.1 then 1 else 0

theorem majProd_entry_sum (n : ℕ) (a b c d : Qubits n) :
    ∑ S : Finset (Fin (2 * n)), majProd n S a c * (majProd n S)ᴴ b d =
      (2 : ℂ) ^ n * (if a = d ∧ c = b then 1 else 0) := by
  set X : Op n := Matrix.of fun i j => if i = d ∧ j = b then 1 else 0 with hXdef
  have h := congrFun (congrFun (majProd_complete n X) a) c
  have htr : ∀ S : Finset (Fin (2 * n)), ((majProd n S)ᴴ * X).trace = (majProd n S)ᴴ b d := by
    intro S
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hXdef, Matrix.of_apply]
    rw [Finset.sum_comm]
    simp only [Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose]
    rw [Finset.sum_eq_single d, Finset.sum_eq_single b]
    · simp
    · intro y _ hy; simp [hy]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  simp only [htr, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at h
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : (if a = d ∧ c = b then (1 : ℂ) else 0) = ((2 : ℂ) ^ n)⁻¹ *
      ∑ x, (majProd n x)ᴴ b d * majProd n x a c := by simpa [hXdef] using h
  rw [h3, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)


/-- (F3) `SWAP = 2^{-n} Σ_S γ_S ⊗ γ_S†`. -/
theorem swap_eq (n : ℕ) :
    swapOp n = ((2 : ℂ) ^ n)⁻¹ • ∑ S : Finset (Fin (2 * n)), (majProd n S ⊗ₖ (majProd n S)ᴴ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  have h := majProd_entry_sum n a b c d
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, smul_eq_mul, swapOp]
  rw [h, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  by_cases h1 : a = d <;> by_cases h3 : b = c <;> simp [h1, h3, eq_comm]


/-! ### F4 groundwork -/

/-- general commutation: `γ_a γ_S = ± γ_S γ_a`. -/
theorem maj_majProd_comm (n : ℕ) (S : Finset (Fin (2 * n))) (a : Fin (2 * n)) :
    majorana n a * majProd n S =
      (-1 : ℂ) ^ (S.card + (if a ∈ S then 1 else 0)) • (majProd n S * majorana n a) := by
  rw [majProd_conj, smul_smul, ← pow_add]
  have : (-1 : ℂ) ^ ((S.card + (if a ∈ S then 1 else 0)) + (S.card + (if a ∈ S then 1 else 0))) = 1 := by
    rw [← two_mul, pow_mul]; simp
  rw [this, one_smul]

theorem list_majProd_comm (n : ℕ) (S : Finset (Fin (2 * n))) (l : List (Fin (2 * n))) :
    (l.map (majorana n)).prod * majProd n S =
      (-1 : ℂ) ^ (l.length * S.card + (l.filter (fun a => decide (a ∈ S))).length) •
        (majProd n S * (l.map (majorana n)).prod) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.filter_cons]
    rw [mul_assoc, ih, mul_smul_comm, ← mul_assoc, maj_majProd_comm, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_add]
    by_cases ha : a ∈ S
    · simp only [ha, decide_true, if_true, List.length_cons]
      congr 2; ring
    · simp only [ha, decide_false]
      simp only [Bool.false_eq_true, if_false]
      congr 2; ring

theorem majProd_majProd_comm (n : ℕ) (T S : Finset (Fin (2 * n))) :
    majProd n T * majProd n S =
      (-1 : ℂ) ^ (T.card * S.card + (T ∩ S).card) • (majProd n S * majProd n T) := by
  have h0 : majProd n T = ((T.sort (· ≤ ·)).map (majorana n)).prod := rfl
  have h1 : majProd n T = ((T.sort (· ≤ ·)).map (majorana n)).prod := rfl
  have := sort_filter_len T (fun a => a ∈ S)
  rw [h0, list_majProd_comm, sort_len, this, ← h1,
    show T.filter (fun a => a ∈ S) = T ∩ S from Finset.filter_mem_eq_inter]


theorem majProd_mul_H (n : ℕ) (S : Finset (Fin (2 * n))) : majProd n S * (majProd n S)ᴴ = 1 := by
  unfold majProd
  rw [Matrix.conjTranspose_list_prod]
  simp only [List.map_map, Function.comp_def, maj_herm]
  exact list_prod_rev_one n _

/-! parity -/

theorem parity_eq (n : ℕ) : parity n = pauliString (fun _ : Fin n => pauliZ) := rfl

theorem parity_sq (n : ℕ) : parity n * parity n = 1 := by
  rw [parity_eq, ps_mul, ← ps_one]; congr 1; funext k
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem parity_herm (n : ℕ) : (parity n)ᴴ = parity n := by
  rw [parity_eq, ps_conjTranspose]; congr 1; funext k
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]

theorem parity_T (n : ℕ) : (parity n)ᵀ = parity n := by
  rw [parity_eq, ps_transpose]; congr 1; funext k
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.transpose_apply]

theorem parity_maj (n : ℕ) (p : Fin (2 * n)) : parity n * majorana n p = -(majorana n p * parity n) := by
  have hk : p.val / 2 < n := by omega
  rw [parity_eq, majorana_eq, ps_mul, ps_mul]
  rw [show (fun k => pauliZ * mjSite n p k) = fun k =>
    (if k = ⟨p.val / 2, hk⟩ then (-1 : ℂ) else 1) • (mjSite n p k * pauliZ) from ?_, ps_smul]
  · rw [Finset.prod_ite_eq']; simp
  · funext k
    unfold mjSite
    by_cases h1 : k = ⟨p.val / 2, hk⟩
    · have h2 : k.val = p.val / 2 := by rw [h1]
      have h3 : ¬ k.val < p.val / 2 := by omega
      simp only [h1, if_true, h3, if_false]
      split_ifs <;> first | (exfalso; omega) |
      (ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two])
    · have h2 : k.val ≠ p.val / 2 := fun h => h1 (Fin.ext h)
      simp only [h1, if_false, one_smul]
      split_ifs <;> first | omega |
      (ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two])

theorem list_parity_prod (n : ℕ) (l : List (Fin (2 * n))) :
    parity n * (l.map (majorana n)).prod = (-1 : ℂ) ^ l.length • ((l.map (majorana n)).prod * parity n) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [← mul_assoc, parity_maj, neg_mul, mul_assoc, ih, mul_smul_comm, pow_succ, mul_smul]
    simp [mul_assoc]

theorem parity_majProd (n : ℕ) (S : Finset (Fin (2 * n))) :
    parity n * majProd n S = (-1 : ℂ) ^ S.card • (majProd n S * parity n) := by
  unfold majProd; rw [list_parity_prod, sort_len]

theorem star_ev {n : ℕ} (A : Op n) (v : Qubits n → ℂ) :
    star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (Aᴴ *ᵥ v) := by
  rw [star_dotProduct, star_star, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]

theorem tr_proj {n : ℕ} (A : Op n) (v : Qubits n → ℂ) :
    (A * proj v).trace = star v ⬝ᵥ (A *ᵥ v) := by
  unfold proj
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

theorem majHerm_eq (n : ℕ) (S : Finset (Fin (2 * n))) :
    majHerm n S = ((-Complex.I) ^ (S.card * (S.card - 1) / 2)) • majProd n S := rfl

theorem majHerm_herm (n : ℕ) (S : Finset (Fin (2 * n))) : (majHerm n S)ᴴ = majHerm n S := by
  rw [majHerm_eq, Matrix.conjTranspose_smul, majProd_H, smul_smul, star_pow]
  congr 1
  rw [← mul_pow]
  congr 1
  simp

section Newton
open Finset MvPolynomial
/-- elementary symmetric sum of a family in a ring (sorted products). -/
def Esym {A : Type} [Ring A] {m : ℕ} (g : Fin m → A) (k : ℕ) : A :=
  ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ((S.sort (· ≤ ·)).map g).prod

def Psum {A : Type} [Ring A] {m : ℕ} (g : Fin m → A) (k : ℕ) : A := ∑ i, g i ^ k

theorem esym_newton {A : Type} [Ring A] [Algebra ℚ A] {m : ℕ} (g : Fin m → A)
    (hc : ∀ i j, g i * g j = g j * g i) (k : ℕ) :
    (k : A) * Esym g k = (-1) ^ (k + 1) *
      ∑ a ∈ antidiagonal k with a.1 < k, (-1) ^ a.1 * Esym g a.1 * Psum g a.2 := by
  classical
  let s : Set A := Set.range g
  have hcomm : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hc i j
  letI : CommRing (Algebra.adjoin ℚ s) := Algebra.adjoinCommRingOfComm ℚ hcomm
  let gt : Fin m → Algebra.adjoin ℚ s := fun i => ⟨g i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hE : ∀ j, ((Algebra.adjoin ℚ s).val (aeval gt (esymm (Fin m) ℚ j)) : A) = Esym g j := by
    intro j
    simp only [esymm, map_sum, map_prod, aeval_X]
    unfold Esym
    refine sum_congr rfl (fun S _ => ?_)
    have hn : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
    have h2 := List.prod_toFinset gt hn
    rw [Finset.sort_toFinset] at h2
    rw [h2, map_list_prod, List.map_map]
    rfl
  have hP : ∀ j, ((Algebra.adjoin ℚ s).val (aeval gt (psum (Fin m) ℚ j)) : A) = Psum g j := by
    intro j
    simp [psum, Psum, map_sum, map_pow]
    rfl
  have key := congrArg (fun p => (Algebra.adjoin ℚ s).val (aeval gt p)) (mul_esymm_eq_sum (Fin m) ℚ k)
  simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast] at key
  simp only [hE, hP] at key
  exact key

theorem esym_zero {A : Type} [Ring A] {m : ℕ} (g : Fin m → A) : Esym g 0 = 1 := by
  simp [Esym]

theorem esym_eq_of_psum {A : Type} [Ring A] [Algebra ℚ A] {m : ℕ} (g g' : Fin m → A)
    (hc : ∀ i j, g i * g j = g j * g i) (hc' : ∀ i j, g' i * g' j = g' j * g' i)
    (hp : ∀ j, 1 ≤ j → Psum g j = Psum g' j) (k : ℕ) : Esym g k = Esym g' k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [esym_zero, esym_zero]
    · have h1 := esym_newton g hc k
      have h2 := esym_newton g' hc' k
      have h3 : (k : A) * Esym g k = (k : A) * Esym g' k := by
        rw [h1, h2]
        congr 1
        refine Finset.sum_congr rfl (fun a ha => ?_)
        have ha' := Finset.mem_filter.mp ha
        have hs : a.1 + a.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp ha'.1
        rw [ih a.1 ha'.2, hp a.2 (by omega)]
      have hsm : ∀ E : A, (k : A) * E = (k : ℚ) • E := by
        intro E; rw [Algebra.smul_def, map_natCast]
      rw [hsm, hsm] at h3
      have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
      have := congrArg (fun x => ((k : ℚ)⁻¹) • x) h3
      simpa [smul_smul, hk0] using this


end Newton

/-! ### doubled-space generators -/
abbrev Op2 (n : ℕ) := Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ

def gD (n : ℕ) (j : Fin (2 * n)) : Op2 n := majorana n j ⊗ₖ majorana n j

theorem gD_comm (n : ℕ) (i j : Fin (2 * n)) : gD n i * gD n j = gD n j * gD n i := by
  unfold gD
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  by_cases h : i = j
  · subst h; rfl
  · rw [maj_anti n i j h, maj_anti n j i (Ne.symm h)]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.kroneckerMap_apply]

theorem list_kron_prod (n : ℕ) (l : List (Fin (2 * n))) :
    (l.map (gD n)).prod = (l.map (majorana n)).prod ⊗ₖ (l.map (majorana n)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih, gD]
    rw [Matrix.mul_kronecker_mul]

theorem Esym_gD (n k : ℕ) :
    Esym (gD n) k = ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k, majProd n S ⊗ₖ majProd n S := by
  unfold Esym majProd
  exact Finset.sum_congr rfl (fun S _ => list_kron_prod n _)

theorem trace_kron_sq (n : ℕ) (ρ X : Op n) :
    ((ρ ⊗ₖ ρ) * (X ⊗ₖ X)).trace = (ρ * X).trace ^ 2 := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, sq]

theorem sum_kronecker' {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {ι : Type} (s : Finset ι)
    (f : ι → Matrix α α ℂ) (B : Matrix β β ℂ) : (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, f i ⊗ₖ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_kronecker, ih]

theorem kronecker_sum' {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {ι : Type} (s : Finset ι)
    (f : ι → Matrix α α ℂ) (B : Matrix β β ℂ) : B ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, B ⊗ₖ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.kronecker_add, ih]

def cjR {D : Type} [Fintype D] [DecidableEq D] (V : Matrix D D ℂ) (h1 : star V * V = 1) (h2 : V * star V = 1) :
    Matrix D D ℂ →+* Matrix D D ℂ where
  toFun X := star V * X * V
  map_one' := by simp [h1]
  map_mul' X Y := by
    calc star V * (X * Y) * V = star V * X * (V * star V) * Y * V := by rw [h2]; simp [mul_assoc]
      _ = _ := by simp [mul_assoc]
  map_zero' := by simp
  map_add' X Y := by simp [mul_add, add_mul]

theorem Esym_cj {D : Type} [Fintype D] [DecidableEq D] (V : Matrix D D ℂ) (h1 : star V * V = 1)
    (h2 : V * star V = 1) {m : ℕ} (g : Fin m → Matrix D D ℂ) (k : ℕ) :
    Esym (fun j => cjR V h1 h2 (g j)) k = cjR V h1 h2 (Esym g k) := by
  unfold Esym
  rw [map_sum]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [map_list_prod, List.map_map]
  rfl

theorem sq_pow_eq {A : Type} [Ring A] (X : A) (hX : X * X = 1) (m : ℕ) :
    X ^ m = if Even m then 1 else X := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    by_cases h : Even m
    · have : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using h
      simp [h, this]
    · have : Even (m + 1) := by simpa [Nat.even_add_one] using h
      simp [h, this, hX]

theorem gD_sq (n : ℕ) (j : Fin (2 * n)) : gD n j * gD n j = 1 := by
  unfold gD
  rw [← Matrix.mul_kronecker_mul, maj_sq, Matrix.one_kronecker_one]

theorem cj_kron {n : ℕ} (U : Op n) (h1 : star U * U = 1) (h2 : U * star U = 1)
    (hk1 : star (U ⊗ₖ U) * (U ⊗ₖ U) = 1) (hk2 : (U ⊗ₖ U) * star (U ⊗ₖ U) = 1) (X : Op n) :
    cjR (U ⊗ₖ U) hk1 hk2 (X ⊗ₖ X) = (star U * X * U) ⊗ₖ (star U * X * U) := by
  show star (U ⊗ₖ U) * (X ⊗ₖ X) * (U ⊗ₖ U) = _
  rw [show star (U ⊗ₖ U) = star U ⊗ₖ star U from (Matrix.conjTranspose_kronecker U U)]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

theorem kron_unit {n : ℕ} (U : Op n) (h1 : star U * U = 1) (h2 : U * star U = 1) :
    star (U ⊗ₖ U) * (U ⊗ₖ U) = 1 ∧ (U ⊗ₖ U) * star (U ⊗ₖ U) = 1 := by
  rw [show star (U ⊗ₖ U) = star U ⊗ₖ star U from (Matrix.conjTranspose_kronecker U U)]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h1, h2]
  simp

theorem Psum_cj {D : Type} [Fintype D] [DecidableEq D] (V : Matrix D D ℂ) (h1 : star V * V = 1)
    (h2 : V * star V = 1) {m : ℕ} (g : Fin m → Matrix D D ℂ) (k : ℕ) :
    Psum (fun j => cjR V h1 h2 (g j)) k = cjR V h1 h2 (Psum g k) := by
  unfold Psum
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_pow]

theorem sum_gD_conj (n : ℕ) (U : Op n) (R : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hR : Rᵀ * R = 1)
    (hU : ∀ j : Fin (2 * n), star U * majorana n j * U = ∑ k, ((R j k : ℝ) : ℂ) • majorana n k)
    (hk1 : star (U ⊗ₖ U) * (U ⊗ₖ U) = 1) (hk2 : (U ⊗ₖ U) * star (U ⊗ₖ U) = 1) (h1 : star U * U = 1) (h2 : U * star U = 1) :
    ∑ j, cjR (U ⊗ₖ U) hk1 hk2 (gD n j) = ∑ j, gD n j := by
  have hc : ∀ j, cjR (U ⊗ₖ U) hk1 hk2 (gD n j) =
      ∑ k, ∑ l, (((R j k * R j l : ℝ)) : ℂ) • (majorana n k ⊗ₖ majorana n l) := by
    intro j
    unfold gD
    rw [cj_kron U h1 h2 hk1 hk2, hU j]
    simp only [sum_kronecker', kronecker_sum', Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
    push_cast; ring_nf
  simp only [hc]
  rw [Finset.sum_comm]
  have : ∀ k, ∑ j, ∑ l, (((R j k * R j l : ℝ)) : ℂ) • (majorana n k ⊗ₖ majorana n l) =
      ∑ l, (if k = l then (1 : ℂ) else 0) • (majorana n k ⊗ₖ majorana n l) := by
    intro k
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← Finset.sum_smul]
    congr 1
    have := congrFun (congrFun hR k) l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this
    by_cases hkl : k = l
    · simp only [hkl, if_true] at this ⊢
      exact_mod_cast this
    · simp only [hkl, if_false] at this ⊢
      exact_mod_cast this
  simp only [this]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp [gD]

theorem sumsq_conj_gen (n : ℕ) (U : Op n) (h1 : star U * U = 1) (h2 : U * star U = 1)
    (R : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (hR : Rᵀ * R = 1)
    (hU : ∀ j : Fin (2 * n), star U * majorana n j * U = ∑ k, ((R j k : ℝ) : ℂ) • majorana n k)
    (ρ : Op n) (k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k, ((majProd n S * (U * ρ * star U)).trace) ^ 2 =
    ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k, ((majProd n S * ρ).trace) ^ 2 := by
  obtain ⟨hk1, hk2⟩ := kron_unit U h1 h2
  set V : Op2 n := U ⊗ₖ U with hV
  let g' : Fin (2 * n) → Op2 n := fun j => cjR V hk1 hk2 (gD n j)
  have hcomm' : ∀ i j, g' i * g' j = g' j * g' i := by
    intro i j
    show cjR V hk1 hk2 (gD n i) * cjR V hk1 hk2 (gD n j) = cjR V hk1 hk2 (gD n j) * cjR V hk1 hk2 (gD n i)
    rw [← map_mul, ← map_mul, gD_comm]
  have hps : ∀ j, 1 ≤ j → Psum g' j = Psum (gD n) j := by
    intro j _
    have e1 : Psum g' j = cjR V hk1 hk2 (Psum (gD n) j) := Psum_cj V hk1 hk2 (gD n) j
    rw [e1]
    unfold Psum
    simp only [sq_pow_eq _ (gD_sq n _) j]
    by_cases hj : Even j
    · simp only [hj, if_true, Finset.sum_const, map_nsmul, map_one]
    · simp only [hj, if_false]
      rw [map_sum]
      exact sum_gD_conj n U R hR hU hk1 hk2 h1 h2
  have hE : Esym (gD n) k = Esym g' k :=
    (esym_eq_of_psum g' (gD n) hcomm' (gD_comm n) hps k).symm
  have hE2 : Esym g' k = cjR V hk1 hk2 (Esym (gD n) k) := Esym_cj V hk1 hk2 (gD n) k
  have hfix : star V * Esym (gD n) k * V = Esym (gD n) k := by
    have : cjR V hk1 hk2 (Esym (gD n) k) = Esym (gD n) k := by rw [← hE2, hE]
    exact this
  have hmain : ((U * ρ * star U) ⊗ₖ (U * ρ * star U) * Esym (gD n) k).trace =
      ((ρ ⊗ₖ ρ) * Esym (gD n) k).trace := by
    have : (U * ρ * star U) ⊗ₖ (U * ρ * star U) = V * (ρ ⊗ₖ ρ) * star V := by
      rw [hV, show star (U ⊗ₖ U) = star U ⊗ₖ star U from (Matrix.conjTranspose_kronecker U U),
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    rw [this]
    calc (V * (ρ ⊗ₖ ρ) * star V * Esym (gD n) k).trace
        = ((ρ ⊗ₖ ρ) * (star V * Esym (gD n) k * V)).trace := by
          rw [show V * (ρ ⊗ₖ ρ) * star V * Esym (gD n) k = V * ((ρ ⊗ₖ ρ) * star V * Esym (gD n) k) by
            simp only [mul_assoc], Matrix.trace_mul_comm]
          simp only [mul_assoc]
      _ = _ := by rw [hfix]
  have hexp : ∀ σ : Op n, (σ ⊗ₖ σ * Esym (gD n) k).trace =
      ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k, ((majProd n S * σ).trace) ^ 2 := by
    intro σ
    rw [Esym_gD, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [trace_kron_sq, Matrix.trace_mul_comm]
  rw [← hexp, ← hexp]
  exact hmain

theorem sumsq_conj_G (n : ℕ) (U : unitaryGroup (Qubits n) ℂ) (hU : U ∈ gaussUnitaries n) :
    ∀ (ρ : Op n) (k : ℕ),
    ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k,
        ((majProd n S * ((U : Op n) * ρ * star (U : Op n))).trace) ^ 2 =
    ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k, ((majProd n S * ρ).trace) ^ 2 := by
  unfold gaussUnitaries at hU
  induction hU using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨R, hR, hx⟩ := hx
    intro ρ k
    have h1 : star (x : Op n) * (x : Op n) = 1 := Matrix.mem_unitaryGroup_iff'.mp x.2
    have h2 : (x : Op n) * star (x : Op n) = 1 := Matrix.mem_unitaryGroup_iff.mp x.2
    have hRR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (2 * n)) ℝ).mp hR
    exact sumsq_conj_gen n (x : Op n) h1 h2 R hRR hx ρ k
  | one =>
    intro ρ k
    simp
  | mul x y hx hy ihx ihy =>
    intro ρ k
    have := ihx ((y : Op n) * ρ * star (y : Op n)) k
    rw [← ihy ρ k, ← this]
    simp only [Subgroup.coe_mul, Submonoid.coe_mul, star_mul, mul_assoc]
  | inv x hx ih =>
    intro ρ k
    have h2 : (x : Op n) * star (x : Op n) = 1 := Matrix.mem_unitaryGroup_iff.mp x.2
    have h1 : star (x : Op n) * (x : Op n) = 1 := Matrix.mem_unitaryGroup_iff'.mp x.2
    have := ih (star (x : Op n) * ρ * (x : Op n)) k
    have e : (x : Op n) * (star (x : Op n) * ρ * (x : Op n)) * star (x : Op n) = ρ := by
      calc (x : Op n) * (star (x : Op n) * ρ * (x : Op n)) * star (x : Op n)
          = ((x : Op n) * star (x : Op n)) * ρ * ((x : Op n) * star (x : Op n)) := by simp only [mul_assoc]
        _ = ρ := by rw [h2]; simp
    rw [e] at this
    rw [this]
    have e2 : ((x⁻¹ : unitaryGroup (Qubits n) ℂ) : Op n) = star (x : Op n) := rfl
    rw [e2]
    simp only [star_star]

theorem herm_tr_real (n : ℕ) (S : Finset (Fin (2 * n))) (ρ : Op n) (hρ : ρᴴ = ρ) :
    (((majHerm n S * ρ).trace.re ^ 2 : ℝ) : ℂ) = ((majHerm n S * ρ).trace) ^ 2 := by
  set x := (majHerm n S * ρ).trace with hx
  have h : star x = x := by
    rw [hx, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ, majHerm_herm,
      Matrix.trace_mul_comm]
  have : x = (x.re : ℂ) := by
    apply Complex.ext
    · simp
    · have := congrArg Complex.im h
      simp at this ⊢
      linarith
  push_cast
  rw [← this]

theorem herm_sq_phase (n : ℕ) (S : Finset (Fin (2 * n))) (ρ : Op n) :
    ((majHerm n S * ρ).trace) ^ 2 =
      (-1 : ℂ) ^ (S.card * (S.card - 1) / 2) * ((majProd n S * ρ).trace) ^ 2 := by
  rw [majHerm_eq, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, mul_pow]
  congr 1
  rw [← pow_mul, mul_comm, pow_mul]
  congr 1
  simp

theorem A_inv (n : ℕ) (U : unitaryGroup (Qubits n) ℂ) (hU : U ∈ gaussUnitaries n) (ρ : Op n)
    (hρ : ρᴴ = ρ) (k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k,
        ((majHerm n S * ((U : Op n) * ρ * star (U : Op n))).trace.re) ^ 2 =
    ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k, ((majHerm n S * ρ).trace.re) ^ 2 := by
  have hρ' : ((U : Op n) * ρ * star (U : Op n))ᴴ = (U : Op n) * ρ * star (U : Op n) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hρ]
    simp [Matrix.star_eq_conjTranspose, mul_assoc]
  apply Complex.ofReal_injective
  push_cast
  have e : ∀ σ : Op n, σᴴ = σ →
      (∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k, (((majHerm n S * σ).trace.re ^ 2 : ℝ) : ℂ)) =
      (-1 : ℂ) ^ (k * (k - 1) / 2) * ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k,
        ((majProd n S * σ).trace) ^ 2 := by
    intro σ hσ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    have hc : S.card = k := (Finset.mem_powersetCard.mp hS).2
    rw [herm_tr_real n S σ hσ, herm_sq_phase, hc]
  have := e _ hρ'
  have h2 := e ρ hρ
  push_cast at this h2
  rw [this, h2, sumsq_conj_G n U hU ρ k]

/-! ### L3: reflection unitaries lie in the Gaussian group -/

theorem parity_conj_maj (n : ℕ) (k : Fin (2 * n)) :
    parity n * majorana n k * parity n = -majorana n k := by
  rw [parity_maj, neg_mul, mul_assoc, parity_sq, mul_one]

theorem G_mem (n : ℕ) (h : unitaryGroup (Qubits n) ℂ) (σ : Equiv.Perm (Fin (2 * n)))
    (s : Fin (2 * n) → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hh : ∀ j, star (h : Op n) * majorana n j * (h : Op n) = ((s j : ℝ) : ℂ) • majorana n (σ j)) :
    h ∈ gaussUnitaries n := by
  apply Subgroup.subset_closure
  refine ⟨Matrix.of fun j k => if σ j = k then s j else 0, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff' (Fin (2 * n)) ℝ]
    ext k l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hkl : k = l
    · subst hkl
      have : ∀ j, ((if σ j = k then s j else 0) * (if σ j = k then s j else 0) : ℝ) =
          if σ j = k then 1 else 0 := by
        intro j
        by_cases hj : σ j = k
        · rcases hs j with h1 | h1 <;> simp [hj, h1]
        · simp [hj]
      simp only [this]
      have e : ∀ x, (σ x = k) ↔ (x = σ.symm k) := fun x => σ.apply_eq_iff_eq_symm_apply
      simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · rw [if_neg hkl]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      by_cases h1 : σ j = k
      · have h2 : ¬ σ j = l := fun h2 => hkl (h1.symm.trans h2)
        simp [h2]
      · simp [h1]
  · intro j
    rw [hh j]
    simp only [Matrix.of_apply]
    simp [ite_smul]

theorem star_gp (n : ℕ) (a : Fin (2 * n)) :
    star (majorana n a * parity n) = parity n * majorana n a := by
  rw [star_mul, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, maj_herm, parity_herm]

theorem gp_unit (n : ℕ) (a : Fin (2 * n)) :
    majorana n a * parity n ∈ unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_gp]
  calc majorana n a * parity n * (parity n * majorana n a)
      = majorana n a * (parity n * parity n) * majorana n a := by simp only [mul_assoc]
    _ = 1 := by rw [parity_sq, mul_one, maj_sq]

def flipU (n : ℕ) (a : Fin (2 * n)) : unitaryGroup (Qubits n) ℂ := ⟨_, gp_unit n a⟩

theorem flipU_coe (n : ℕ) (a : Fin (2 * n)) : (flipU n a : Op n) = majorana n a * parity n := rfl

theorem flip_conj_maj (n : ℕ) (a j : Fin (2 * n)) :
    star (flipU n a : Op n) * majorana n j * (flipU n a : Op n) =
      (((if j = a then -1 else 1 : ℝ)) : ℂ) • majorana n j := by
  rw [flipU_coe, star_gp]
  by_cases hj : j = a
  · subst hj
    have : parity n * majorana n j * majorana n j * majorana n j * parity n = parity n * majorana n j * parity n := by
      rw [mul_assoc (parity n * majorana n j), maj_sq, mul_one]
    calc parity n * majorana n j * majorana n j * (majorana n j * parity n)
        = parity n * majorana n j * majorana n j * majorana n j * parity n := by simp only [mul_assoc]
      _ = _ := this
      _ = _ := by rw [mul_assoc, ← mul_assoc (parity n) , parity_conj_maj] ; simp
  · have h1 : majorana n a * majorana n j = -(majorana n j * majorana n a) := maj_anti n a j (Ne.symm hj)
    calc parity n * majorana n a * majorana n j * (majorana n a * parity n)
        = parity n * (majorana n a * majorana n j * majorana n a) * parity n := by simp only [mul_assoc]
      _ = parity n * (-majorana n j) * parity n := by
          rw [h1, neg_mul, mul_assoc (majorana n j), maj_sq, mul_one]
      _ = _ := by
          rw [mul_neg, neg_mul, parity_conj_maj]; simp [hj]

theorem flipU_mem (n : ℕ) (a : Fin (2 * n)) : flipU n a ∈ gaussUnitaries n := by
  refine G_mem n _ (Equiv.refl _) (fun j => if j = a then -1 else 1) ?_ ?_
  · intro j; by_cases h : j = a <;> simp [h]
  · intro j; rw [flip_conj_maj]; rfl

theorem flip_conj_majProd (n : ℕ) (a : Fin (2 * n)) (S : Finset (Fin (2 * n))) :
    parity n * majorana n a * majProd n S * (majorana n a * parity n) =
      (if a ∈ S then (-1 : ℂ) else 1) • majProd n S := by
  have h1 := majProd_conj n S a
  have h2 := parity_majProd n S
  have e : parity n * majorana n a * majProd n S * (majorana n a * parity n) =
      parity n * (majorana n a * (majProd n S * majorana n a)) * parity n := by simp only [mul_assoc]
  rw [e, h1, mul_smul_comm, ← mul_assoc, maj_sq, one_mul, mul_smul_comm,
    smul_mul_assoc, h2, smul_mul_assoc, smul_smul, mul_assoc, parity_sq, mul_one]
  have : (-1 : ℂ) ^ (S.card + (if a ∈ S then 1 else 0)) * (-1) ^ S.card =
      (if a ∈ S then (-1 : ℂ) else 1) := by
    rw [mul_comm, ← pow_add, show S.card + (S.card + (if a ∈ S then 1 else 0)) =
      2 * S.card + (if a ∈ S then 1 else 0) by ring, pow_add, pow_mul]
    by_cases h : a ∈ S <;> simp [h]
  rw [this]

theorem flip_conj_majHerm (n : ℕ) (a : Fin (2 * n)) (S : Finset (Fin (2 * n))) :
    star (flipU n a : Op n) * majHerm n S * (flipU n a : Op n) =
      (if a ∈ S then (-1 : ℂ) else 1) • majHerm n S := by
  rw [flipU_coe, star_gp, majHerm_eq]
  simp only [mul_smul_comm, smul_mul_assoc]
  rw [flip_conj_majProd, smul_comm]

/-! ### swap reflections -/
def cv : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

theorem cv_sq : cv * cv = 1 / 2 := by
  unfold cv
  rw [← Complex.ofReal_mul]
  have : ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [this]; push_cast; rfl

theorem cv_star : star cv = cv := by
  unfold cv; exact Complex.conj_ofReal _

def gv (n : ℕ) (a b : Fin (2 * n)) : Op n := cv • (majorana n a + majorana n b)

theorem gv_herm (n : ℕ) (a b : Fin (2 * n)) : star (gv n a b) = gv n a b := by
  unfold gv
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, maj_herm, maj_herm, cv_star]

theorem gv_sq (n : ℕ) (a b : Fin (2 * n)) (hab : a ≠ b) : gv n a b * gv n a b = 1 := by
  unfold gv
  have h1 : majorana n a * majorana n b = -(majorana n b * majorana n a) := maj_anti n a b hab
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, cv_sq]
  have : (majorana n a + majorana n b) * (majorana n a + majorana n b) = 2 • (1 : Op n) := by
    rw [add_mul, mul_add, mul_add, maj_sq, maj_sq, h1]; abel
  rw [this, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

theorem gv_anti (n : ℕ) (a b j : Fin (2 * n)) (ha : j ≠ a) (hb : j ≠ b) :
    gv n a b * majorana n j = -(majorana n j * gv n a b) := by
  unfold gv
  rw [smul_mul_assoc, mul_smul_comm, ← smul_neg, add_mul, mul_add,
    maj_anti n a j (Ne.symm ha), maj_anti n b j (Ne.symm hb)]
  congr 1; abel

theorem gv_conj_gen (n : ℕ) (a b : Fin (2 * n)) (hab : a ≠ b) :
    gv n a b * majorana n a * gv n a b = majorana n b ∧
    gv n a b * majorana n b * gv n a b = majorana n a := by
  unfold gv
  have h1 : majorana n b * majorana n a = -(majorana n a * majorana n b) := maj_anti n b a (Ne.symm hab)
  have h2 : majorana n a * majorana n b = -(majorana n b * majorana n a) := maj_anti n a b hab
  have sa : majorana n a * majorana n a = 1 := maj_sq n a
  have sb : majorana n b * majorana n b = 1 := maj_sq n b
  have key : ∀ x y : Fin (2 * n), ∀ z : Op n, cv • (majorana n a + majorana n b) * z *
      (cv • (majorana n a + majorana n b)) = (1 / 2 : ℂ) • ((majorana n a + majorana n b) * z *
      (majorana n a + majorana n b)) := by
    intro x y z
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, cv_sq]
  constructor
  · rw [key a a]
    simp only [add_mul, mul_add]
    have t1 : majorana n a * majorana n a * majorana n a = majorana n a := by rw [sa, one_mul]
    have t2 : majorana n a * majorana n a * majorana n b = majorana n b := by rw [sa, one_mul]
    have t3 : majorana n b * majorana n a * majorana n a = majorana n b := by rw [mul_assoc, sa, mul_one]
    have t4 : majorana n b * majorana n a * majorana n b = -majorana n a := by
      rw [h1, neg_mul, mul_assoc, sb, mul_one]
    rw [t1, t2, t3, t4]
    have : majorana n a + majorana n b + (majorana n b + -majorana n a) = (2 : ℂ) • majorana n b := by
      rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  · rw [key a a]
    simp only [add_mul, mul_add]
    have t1 : majorana n a * majorana n b * majorana n a = -majorana n b := by
      rw [h2, neg_mul, mul_assoc, sa, mul_one]
    have t2 : majorana n a * majorana n b * majorana n b = majorana n a := by rw [mul_assoc, sb, mul_one]
    have t3 : majorana n b * majorana n b * majorana n a = majorana n a := by rw [sb, one_mul]
    have t4 : majorana n b * majorana n b * majorana n b = majorana n b := by rw [sb, one_mul]
    rw [t1, t2, t3, t4]
    have : -majorana n b + majorana n a + (majorana n a + majorana n b) = (2 : ℂ) • majorana n a := by
      rw [two_smul]; abel
    rw [this, smul_smul]; norm_num

theorem perm_prod_sign (n : ℕ) {l1 l2 : List (Fin (2 * n))} (hp : l1.Perm l2) (hn : l1.Nodup) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ (l1.map (majorana n)).prod = ε • (l2.map (majorana n)).prod := by
  induction hp with
  | nil => exact ⟨1, Or.inl rfl, by simp⟩
  | cons x _ ih =>
    obtain ⟨ε, hε, h⟩ := ih (List.nodup_cons.mp hn).2
    exact ⟨ε, hε, by simp only [List.map_cons, List.prod_cons, h, mul_smul_comm]⟩
  | swap x y l =>
    have hxy : y ≠ x := by
      intro h; subst h; simp at hn
    refine ⟨-1, Or.inr rfl, ?_⟩
    simp only [List.map_cons, List.prod_cons, ← mul_assoc, maj_anti n y x hxy]
    simp
  | trans h1 h2 ih1 ih2 =>
    obtain ⟨ε1, hε1, e1⟩ := ih1 hn
    obtain ⟨ε2, hε2, e2⟩ := ih2 (h1.nodup_iff.mp hn)
    refine ⟨ε1 * ε2, ?_, by rw [e1, e2, smul_smul]⟩
    rcases hε1 with rfl | rfl <;> rcases hε2 with rfl | rfl <;> simp

theorem list_prod_sign (n : ℕ) (l : List (Fin (2 * n))) (hn : l.Nodup) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ (l.map (majorana n)).prod = ε • majProd n l.toFinset := by
  unfold majProd
  have hp : l.Perm (l.toFinset.sort (· ≤ ·)) := by
    apply List.perm_of_nodup_nodup_toFinset_eq hn (Finset.sort_nodup _ _)
    rw [Finset.sort_toFinset]
  exact perm_prod_sign n hp hn

theorem conj_list (n : ℕ) (h : Op n) (h1 : star h * h = 1) (h2 : h * star h = 1) (σ : Equiv.Perm (Fin (2 * n)))
    (s : Fin (2 * n) → ℝ)
    (hh : ∀ j, star h * majorana n j * h = ((s j : ℝ) : ℂ) • majorana n (σ j)) (l : List (Fin (2 * n))) :
    star h * (l.map (majorana n)).prod * h =
      (((l.map s).prod : ℝ) : ℂ) • ((l.map (fun j => majorana n (σ j))).prod) := by
  induction l with
  | nil => simp [h1]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    calc star h * (majorana n a * (l.map (majorana n)).prod) * h
        = (star h * majorana n a * h) * (star h * (l.map (majorana n)).prod * h) := by
          calc star h * (majorana n a * (l.map (majorana n)).prod) * h
              = star h * majorana n a * (h * star h) * (l.map (majorana n)).prod * h := by
                rw [h2]; simp only [mul_assoc, mul_one]
            _ = _ := by simp only [mul_assoc]
      _ = _ := by
          rw [hh a, ih, smul_mul_smul_comm]
          push_cast; rfl

theorem conj_majProd (n : ℕ) (h : Op n) (h1 : star h * h = 1) (h2 : h * star h = 1) (σ : Equiv.Perm (Fin (2 * n)))
    (s : Fin (2 * n) → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hh : ∀ j, star h * majorana n j * h = ((s j : ℝ) : ℂ) • majorana n (σ j)) (S : Finset (Fin (2 * n))) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ star h * majProd n S * h = ε • majProd n (S.image σ) := by
  unfold majProd
  rw [conj_list n h h1 h2 σ s hh]
  have hnd : ((S.sort (· ≤ ·)).map σ).Nodup :=
    (List.nodup_map_iff_inj_on (Finset.sort_nodup _ _)).mpr (fun x _ y _ hxy => σ.injective hxy)
  obtain ⟨ε, hε, e⟩ := list_prod_sign n _ hnd
  have e2 : ((S.sort (· ≤ ·)).map (fun j => majorana n (σ j))).prod =
      (((S.sort (· ≤ ·)).map σ).map (majorana n)).prod := by simp [List.map_map, Function.comp_def]
  have hts : ((S.sort (· ≤ ·)).map σ).toFinset = S.image σ := by
    ext x; simp [Finset.mem_sort]
  rw [e2, e, hts, smul_smul]
  have hsp : ((((S.sort (· ≤ ·)).map s).prod : ℝ) : ℂ) = 1 ∨ ((((S.sort (· ≤ ·)).map s).prod : ℝ) : ℂ) = -1 := by
    have : ∀ l : List (Fin (2 * n)), (l.map s).prod = 1 ∨ (l.map s).prod = -1 := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.prod_cons]
        rcases hs a with h | h <;> rcases ih with h' | h' <;> simp [h, h']
    rcases this (S.sort (· ≤ ·)) with h | h <;> simp [h]
  refine ⟨_, ?_, rfl⟩
  rcases hsp with h | h <;> rcases hε with h' | h' <;> simp [h, h']

theorem star_gvp (n : ℕ) (a b : Fin (2 * n)) :
    star (gv n a b * parity n) = parity n * gv n a b := by
  rw [star_mul, gv_herm, Matrix.star_eq_conjTranspose (parity n), parity_herm]

theorem gvp_unit (n : ℕ) (a b : Fin (2 * n)) (hab : a ≠ b) :
    gv n a b * parity n ∈ unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_gvp]
  calc gv n a b * parity n * (parity n * gv n a b)
      = gv n a b * (parity n * parity n) * gv n a b := by simp only [mul_assoc]
    _ = 1 := by rw [parity_sq, mul_one, gv_sq n a b hab]

def swapU (n : ℕ) (a b : Fin (2 * n)) (hab : a ≠ b) : unitaryGroup (Qubits n) ℂ := ⟨_, gvp_unit n a b hab⟩

theorem swapU_coe (n : ℕ) (a b : Fin (2 * n)) (hab : a ≠ b) :
    (swapU n a b hab : Op n) = gv n a b * parity n := rfl

theorem swap_conj_maj (n : ℕ) (a b : Fin (2 * n)) (hab : a ≠ b) (j : Fin (2 * n)) :
    star (swapU n a b hab : Op n) * majorana n j * (swapU n a b hab : Op n) =
      (((if j = a ∨ j = b then -1 else 1 : ℝ)) : ℂ) • majorana n (Equiv.swap a b j) := by
  rw [swapU_coe, star_gvp]
  have e : parity n * gv n a b * majorana n j * (gv n a b * parity n) =
      parity n * (gv n a b * majorana n j * gv n a b) * parity n := by simp only [mul_assoc]
  rw [e]
  by_cases ja : j = a
  · subst ja
    rw [(gv_conj_gen n j b hab).1, parity_conj_maj]
    simp [Equiv.swap_apply_left]
  · by_cases jb : j = b
    · subst jb
      rw [(gv_conj_gen n a j hab).2, parity_conj_maj]
      simp [Equiv.swap_apply_right]
    · rw [gv_anti n a b j ja jb, neg_mul, mul_assoc (majorana n j), gv_sq n a b hab, mul_one,
        mul_neg, neg_mul, parity_conj_maj]
      simp [ja, jb, Equiv.swap_apply_of_ne_of_ne ja jb]

theorem swapU_mem (n : ℕ) (a b : Fin (2 * n)) (hab : a ≠ b) : swapU n a b hab ∈ gaussUnitaries n := by
  refine G_mem n _ (Equiv.swap a b) (fun j => if j = a ∨ j = b then -1 else 1) ?_ ?_
  · intro j; by_cases h : j = a ∨ j = b <;> simp [h]
  · intro j; rw [swap_conj_maj]

theorem swap_conj_majHerm (n : ℕ) (a b : Fin (2 * n)) (hab : a ≠ b) (S : Finset (Fin (2 * n))) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      star (swapU n a b hab : Op n) * majHerm n S * (swapU n a b hab : Op n) =
        ε • majHerm n (S.image (Equiv.swap a b)) := by
  have h1 : star (swapU n a b hab : Op n) * (swapU n a b hab : Op n) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (swapU n a b hab).2
  have h2 : (swapU n a b hab : Op n) * star (swapU n a b hab : Op n) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (swapU n a b hab).2
  obtain ⟨ε, hε, e⟩ := conj_majProd n _ h1 h2 (Equiv.swap a b)
    (fun j => if j = a ∨ j = b then -1 else 1)
    (by intro j; by_cases h : j = a ∨ j = b <;> simp [h]) (fun j => swap_conj_maj n a b hab j) S
  refine ⟨ε, hε, ?_⟩
  have hc : (S.image (Equiv.swap a b)).card = S.card :=
    Finset.card_image_of_injective _ (Equiv.swap a b).injective
  rw [majHerm_eq, majHerm_eq, hc, mul_smul_comm, smul_mul_assoc, e, smul_comm]

theorem haarProb_isProb {D : Type} [Fintype D] [DecidableEq D] (G : Subgroup (unitaryGroup D ℂ)) :
    IsProbabilityMeasure (haarProb G) := by
  unfold haarProb
  have h : (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure)) Set.univ = 1 := by
    have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure))
    simpa using this
  haveI : IsProbabilityMeasure (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure)) :=
    ⟨h⟩
  exact Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable

theorem haarProb_integral_mul_left {D : Type} [Fintype D] [DecidableEq D]
    (G : Subgroup (unitaryGroup D ℂ)) (h : unitaryGroup D ℂ) (hh : h ∈ G)
    (f : unitaryGroup D ℂ → ℝ) (hf : Continuous f) :
    ∫ U, f (h * U) ∂(haarProb G) = ∫ U, f U ∂(haarProb G) := by
  unfold haarProb
  have hm : Measurable (Subtype.val : G.topologicalClosure → unitaryGroup D ℂ) := measurable_subtype_coe
  have hm2 : Measurable (fun U : unitaryGroup D ℂ => f (h * U)) :=
    (hf.comp (continuous_const.mul continuous_id)).measurable
  rw [integral_map hm.aemeasurable hm2.aestronglyMeasurable,
    integral_map hm.aemeasurable hf.aestronglyMeasurable]
  let g : G.topologicalClosure := ⟨h, G.le_topologicalClosure hh⟩
  have := MeasureTheory.integral_mul_left_eq_self (μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure)) (fun U : G.topologicalClosure => f (U : unitaryGroup D ℂ)) g
  simpa [g] using this


/-! ### the witness expectation as a function on the unitary group -/
def xs (n : ℕ) (S : Finset (Fin (2 * n))) (ρ : Op n) (U : unitaryGroup (Qubits n) ℂ) : ℝ :=
  (star (U : Op n) * majHerm n S * (U : Op n) * ρ).trace.re

theorem xs_cont (n : ℕ) (S : Finset (Fin (2 * n))) (ρ : Op n) : Continuous (xs n S ρ) := by
  unfold xs
  have hU : Continuous (fun U : unitaryGroup (Qubits n) ℂ => (U : Op n)) := continuous_subtype_val
  have : Continuous (fun U : unitaryGroup (Qubits n) ℂ => star (U : Op n) * majHerm n S * (U : Op n) * ρ) :=
    ((hU.star.matrix_mul continuous_const).matrix_mul hU).matrix_mul continuous_const
  exact Complex.continuous_re.comp (this.matrix_trace)

theorem xs_eq (n : ℕ) (S : Finset (Fin (2 * n))) (ρ : Op n) (U : unitaryGroup (Qubits n) ℂ) :
    xs n S ρ U = (majHerm n S * ((U : Op n) * ρ * star (U : Op n))).trace.re := by
  unfold xs
  congr 1
  rw [show star (U : Op n) * majHerm n S * (U : Op n) * ρ = star (U : Op n) * (majHerm n S * (U : Op n) * ρ) by
    simp only [mul_assoc], Matrix.trace_mul_comm]
  simp only [mul_assoc]

theorem xs_mul_unit (n : ℕ) (S : Finset (Fin (2 * n))) (ρ : Op n) (h U : unitaryGroup (Qubits n) ℂ)
    (T : Finset (Fin (2 * n))) (ε : ℂ)
    (e : star (h : Op n) * majHerm n S * (h : Op n) = ε • majHerm n T) (hε : ε = 1 ∨ ε = -1) :
    (xs n S ρ (h * U)) ^ 2 = (xs n T ρ U) ^ 2 := by
  unfold xs
  have : star ((h * U : unitaryGroup (Qubits n) ℂ) : Op n) * majHerm n S * ((h * U : unitaryGroup (Qubits n) ℂ) : Op n) * ρ =
      ε • (star (U : Op n) * majHerm n T * (U : Op n) * ρ) := by
    simp only [Subgroup.coe_mul, Submonoid.coe_mul, star_mul]
    calc star (U : Op n) * star (h : Op n) * majHerm n S * ((h : Op n) * (U : Op n)) * ρ
        = star (U : Op n) * (star (h : Op n) * majHerm n S * (h : Op n)) * (U : Op n) * ρ := by
          simp only [mul_assoc]
      _ = _ := by rw [e]; simp only [mul_smul_comm, smul_mul_assoc]
  rw [this, Matrix.trace_smul]
  rcases hε with rfl | rfl <;> simp

theorem xs_flip (n : ℕ) (S : Finset (Fin (2 * n))) (ρ : Op n) (a : Fin (2 * n)) (U : unitaryGroup (Qubits n) ℂ) :
    xs n S ρ (flipU n a * U) = (if a ∈ S then -1 else 1) * xs n S ρ U := by
  unfold xs
  have : star ((flipU n a * U : unitaryGroup (Qubits n) ℂ) : Op n) * majHerm n S * ((flipU n a * U : unitaryGroup (Qubits n) ℂ) : Op n) * ρ =
      (if a ∈ S then (-1 : ℂ) else 1) • (star (U : Op n) * majHerm n S * (U : Op n) * ρ) := by
    simp only [Subgroup.coe_mul, Submonoid.coe_mul, star_mul]
    calc star (U : Op n) * star (flipU n a : Op n) * majHerm n S * ((flipU n a : Op n) * (U : Op n)) * ρ
        = star (U : Op n) * (star (flipU n a : Op n) * majHerm n S * (flipU n a : Op n)) * (U : Op n) * ρ := by
          simp only [mul_assoc]
      _ = _ := by rw [flip_conj_majHerm]; simp only [mul_smul_comm, smul_mul_assoc]
  rw [this, Matrix.trace_smul]
  by_cases h : a ∈ S <;> simp [h]

theorem exists_perm_image {α : Type} [Fintype α] [DecidableEq α] (S S' : Finset α) (h : S.card = S'.card) :
    ∃ σ : Equiv.Perm α, S.image σ = S' := by
  have hc : Sᶜ.card = S'ᶜ.card := by rw [Finset.card_compl, Finset.card_compl, h]
  let e1 : {x // x ∈ S} ≃ {x // x ∈ S'} := Finset.equivOfCardEq (by simpa using h)
  let e2 : {x // x ∉ S} ≃ {x // x ∉ S'} :=
    (Equiv.subtypeEquivRight (fun x => by simp)).trans
      ((Finset.equivOfCardEq (s := Sᶜ) (t := S'ᶜ) hc).trans (Equiv.subtypeEquivRight (fun x => by simp)))
  let σ : Equiv.Perm α := (Equiv.sumCompl (· ∈ S)).symm.trans
    ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ S')))
  refine ⟨σ, ?_⟩
  have hsub : S.image σ ⊆ S' := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have : σ x = (e1 ⟨x, hx⟩ : α) := by
      simp [σ, Equiv.sumCompl, hx]
    rw [this]; exact (e1 ⟨x, hx⟩).2
  exact Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injective _ σ.injective, h])

section integrals
variable (n : ℕ) (ρ : Op n)

theorem int_xs_zero (S : Finset (Fin (2 * n))) (hS : S.Nonempty) :
    ∫ U, xs n S ρ U ∂(haarProb (gaussUnitaries n)) = 0 := by
  obtain ⟨a, ha⟩ := hS
  have h1 := haarProb_integral_mul_left (gaussUnitaries n) (flipU n a) (flipU_mem n a) (xs n S ρ) (xs_cont n S ρ)
  simp only [xs_flip, ha, if_true] at h1
  have : ∫ U, (-1 : ℝ) * xs n S ρ U ∂(haarProb (gaussUnitaries n)) =
      -∫ U, xs n S ρ U ∂(haarProb (gaussUnitaries n)) := by
    rw [integral_const_mul]; ring
  rw [this] at h1
  linarith

theorem int_xs_sq_swap (S : Finset (Fin (2 * n))) (a b : Fin (2 * n)) (hab : a ≠ b) :
    ∫ U, (xs n S ρ U) ^ 2 ∂(haarProb (gaussUnitaries n)) =
    ∫ U, (xs n (S.image (Equiv.swap a b)) ρ U) ^ 2 ∂(haarProb (gaussUnitaries n)) := by
  have h1 := haarProb_integral_mul_left (gaussUnitaries n) (swapU n a b hab) (swapU_mem n a b hab)
    (fun U => (xs n S ρ U) ^ 2) ((xs_cont n S ρ).pow 2)
  obtain ⟨ε, hε, e⟩ := swap_conj_majHerm n a b hab S
  simp only [fun U => xs_mul_unit n S ρ (swapU n a b hab) U _ ε e hε] at h1
  exact h1.symm

theorem int_xs_sq_perm (σ : Equiv.Perm (Fin (2 * n))) :
    ∀ S : Finset (Fin (2 * n)), ∫ U, (xs n S ρ U) ^ 2 ∂(haarProb (gaussUnitaries n)) =
    ∫ U, (xs n (S.image σ) ρ U) ^ 2 ∂(haarProb (gaussUnitaries n)) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro S; simp
  | swap_mul f x y hxy ih =>
    intro S
    rw [ih S, int_xs_sq_swap n ρ (S.image f) x y hxy, Finset.image_image]
    rfl

theorem int_xs_sq_eq (S S' : Finset (Fin (2 * n))) (h : S.card = S'.card) :
    ∫ U, (xs n S ρ U) ^ 2 ∂(haarProb (gaussUnitaries n)) =
    ∫ U, (xs n S' ρ U) ^ 2 ∂(haarProb (gaussUnitaries n)) := by
  obtain ⟨σ, hσ⟩ := exists_perm_image S S' h
  rw [int_xs_sq_perm n ρ σ S, hσ]

end integrals

theorem haarProb_integral_congr {D : Type} [Fintype D] [DecidableEq D]
    (G : Subgroup (unitaryGroup D ℂ)) (f g : unitaryGroup D ℂ → ℝ) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ U ∈ G.topologicalClosure, f U = g U) :
    ∫ U, f U ∂(haarProb G) = ∫ U, g U ∂(haarProb G) := by
  unfold haarProb
  have hm : Measurable (Subtype.val : G.topologicalClosure → unitaryGroup D ℂ) := measurable_subtype_coe
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable, integral_map hm.aemeasurable hg.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x => h x.1 x.2))

theorem sum_xs_sq_closure (n : ℕ) (ρ : Op n) (hρ : ρᴴ = ρ) (k : ℕ) (U : unitaryGroup (Qubits n) ℂ)
    (hU : U ∈ (gaussUnitaries n).topologicalClosure) :
    ∑ T ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k, (xs n T ρ U) ^ 2 =
      ∑ T ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k, ((majHerm n T * ρ).trace.re) ^ 2 := by
  have hc : Continuous (fun U : unitaryGroup (Qubits n) ℂ =>
      ∑ T ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k, (xs n T ρ U) ^ 2) :=
    continuous_finset_sum _ (fun T _ => (xs_cont n T ρ).pow 2)
  set Cl : Set (unitaryGroup (Qubits n) ℂ) := {U : unitaryGroup (Qubits n) ℂ | ∑ T ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k, (xs n T ρ U) ^ 2 =
      ∑ T ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k, ((majHerm n T * ρ).trace.re) ^ 2} with hCl
  have hcl : IsClosed Cl := isClosed_eq hc continuous_const
  have hsub : ((gaussUnitaries n : Subgroup _) : Set (unitaryGroup (Qubits n) ℂ)) ⊆ Cl := by
    intro V hV
    show _ = _
    simp only [xs_eq]
    exact A_inv n V hV ρ hρ k
  have := closure_minimal hsub hcl
  have hU' : U ∈ closure ((gaussUnitaries n : Subgroup _) : Set (unitaryGroup (Qubits n) ℂ)) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hU
  exact this hU'

theorem wexp_eq (n : ℕ) (S : Finset (Fin (2 * n))) (ρ : Op n) (hρ : ρ.trace = 1)
    (U : unitaryGroup (Qubits n) ℂ) :
    wexp (1 - majHerm n S) U ρ = 1 - xs n S ρ U := by
  unfold wexp xs
  have h1 : star (U : Op n) * (U : Op n) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have : star (U : Op n) * (1 - majHerm n S) * (U : Op n) * ρ =
      ρ - star (U : Op n) * majHerm n S * (U : Op n) * ρ := by
    rw [mul_sub, sub_mul, sub_mul, mul_one, h1, one_mul]
  rw [this, Matrix.trace_sub, hρ]
  simp

theorem int_xs_sq_formula (n : ℕ) (S : Finset (Fin (2 * n))) (ρ : Op n) (hρ : ρᴴ = ρ) :
    ((((2 * n).choose S.card : ℕ) : ℝ)) * ∫ U, (xs n S ρ U) ^ 2 ∂(haarProb (gaussUnitaries n)) =
      ∑ T ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard S.card, ((majHerm n T * ρ).trace.re) ^ 2 := by
  haveI := haarProb_isProb (gaussUnitaries n)
  have hint : ∀ T : Finset (Fin (2 * n)), Integrable (fun U => (xs n T ρ U) ^ 2) (haarProb (gaussUnitaries n)) := by
    intro T
    exact ((xs_cont n T ρ).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : ∑ T ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard S.card,
      ∫ U, (xs n T ρ U) ^ 2 ∂(haarProb (gaussUnitaries n)) =
      ((((2 * n).choose S.card : ℕ) : ℝ)) * ∫ U, (xs n S ρ U) ^ 2 ∂(haarProb (gaussUnitaries n)) := by
    rw [Finset.sum_congr rfl (g := fun _ => ∫ U, (xs n S ρ U) ^ 2 ∂(haarProb (gaussUnitaries n)))]
    · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · intro T hT
      exact (int_xs_sq_eq n ρ S T (by rw [(Finset.mem_powersetCard.mp hT).2])).symm
  rw [← h1, ← integral_finset_sum _ (fun T _ => hint T)]
  rw [haarProb_integral_congr (gaussUnitaries n) (fun U => ∑ T ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard S.card, (xs n T ρ U) ^ 2) (fun _ => ∑ T ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard S.card,
        ((majHerm n T * ρ).trace.re) ^ 2)
    (continuous_finset_sum _ (fun T _ => (xs_cont n T ρ).pow 2)) continuous_const
    (fun U hU => sum_xs_sq_closure n ρ hρ S.card U hU)]
  simp

theorem odd_trace_zero (n : ℕ) (T : Finset (Fin (2 * n))) (hT : Odd T.card) (ρ : Op n)
    (hρ : ρ * parity n = parity n * ρ) : (majHerm n T * ρ).trace = 0 := by
  have h1 : parity n * majHerm n T = -(majHerm n T * parity n) := by
    rw [majHerm_eq, mul_smul_comm, parity_majProd, hT.neg_one_pow, smul_mul_assoc, neg_one_smul, smul_neg]
  have h2 : (majHerm n T * ρ).trace = -(majHerm n T * ρ).trace := by
    calc (majHerm n T * ρ).trace = (majHerm n T * ρ * (parity n * parity n)).trace := by
          rw [parity_sq, mul_one]
      _ = (majHerm n T * parity n * ρ * parity n).trace := by
          congr 1
          calc majHerm n T * ρ * (parity n * parity n) = majHerm n T * (ρ * parity n) * parity n := by
                simp only [mul_assoc]
            _ = _ := by rw [hρ]; simp only [mul_assoc]
      _ = (parity n * (majHerm n T * parity n * ρ)).trace := Matrix.trace_mul_comm _ _
      _ = ((parity n * majHerm n T) * parity n * ρ).trace := by simp only [mul_assoc]
      _ = _ := by
          rw [h1, neg_mul, neg_mul, mul_assoc (majHerm n T), parity_sq, mul_one, Matrix.trace_neg]
  have h3 := h2
  have : (2 : ℂ) * (majHerm n T * ρ).trace = 0 := by linear_combination h3
  have h4 := (mul_eq_zero.mp this).resolve_left (by norm_num)
  exact h4


theorem parity_vac (n : ℕ) : parity n *ᵥ vac n = vac n := by
  ext x
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : Qubits n)]
  · have : parity n x 0 = if x = 0 then 1 else 0 := by
      rw [parity_eq]
      show ∏ k, pauliZ (x k) ((0 : Qubits n) k) = _
      have : ∀ k, pauliZ (x k) ((0 : Qubits n) k) = if x k = 0 then 1 else 0 := by
        intro k
        simp only [pauliZ, Pi.zero_apply]
        by_cases h : x k = 0 <;> simp [h]
      simp only [this]
      rw [Finset.prod_boole]
      simp only [Finset.mem_univ, true_implies]
      congr 1
      simp [funext_iff]
    rw [this]
    by_cases hx : x = 0 <;> simp [hx, vac]
  · intro y _ hy
    simp [vac, hy]
  · simp

theorem proj_vac_comm (n : ℕ) : proj (vac n) * parity n = parity n * proj (vac n) := by
  have h1 : parity n * proj (vac n) = proj (vac n) := by
    unfold proj
    rw [Matrix.mul_vecMulVec, parity_vac]
  have h2 : proj (vac n) * parity n = proj (vac n) := by
    have := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_mul, parity_herm] at this
    have hh : (proj (vac n))ᴴ = proj (vac n) := (Matrix.posSemidef_vecMulVec_self_star (vac n)).isHermitian
    rwa [hh] at this
  rw [h1, h2]

theorem proj_vac_herm (n : ℕ) : (proj (vac n))ᴴ = proj (vac n) :=
  (Matrix.posSemidef_vecMulVec_self_star (vac n)).isHermitian

theorem proj_vac_trace (n : ℕ) : (proj (vac n)).trace = 1 := by
  unfold proj
  rw [Matrix.trace_vecMulVec]
  simp [vac, dotProduct, Finset.sum_ite_eq]


/-! ## Vacuum sector purities `B_ℓ(|0⟩⟨0|) = C(n, ℓ)` -/

/-- 2×2 diagonal matrix with unimodular diagonal entries. -/
def DU (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop := M 0 1 = 0 ∧ M 1 0 = 0 ∧ ‖M 0 0‖ = 1 ∧ ‖M 1 1‖ = 1
/-- 2×2 antidiagonal matrix with unimodular antidiagonal entries. -/
def AU (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop := M 0 0 = 0 ∧ M 1 1 = 0 ∧ ‖M 0 1‖ = 1 ∧ ‖M 1 0‖ = 1

theorem DU_mul_DU {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : DU A) (hB : DU B) : DU (A * B) := by
  obtain ⟨a1, a2, a3, a4⟩ := hA
  obtain ⟨b1, b2, b3, b4⟩ := hB
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, a1, a2, b1, b2, norm_mul, a3, a4, b3, b4]

theorem DU_mul_AU {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : DU A) (hB : AU B) : AU (A * B) := by
  obtain ⟨a1, a2, a3, a4⟩ := hA
  obtain ⟨b1, b2, b3, b4⟩ := hB
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, a1, a2, b1, b2, norm_mul, a3, a4, b3, b4]

theorem AU_mul_DU {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : AU A) (hB : DU B) : AU (A * B) := by
  obtain ⟨a1, a2, a3, a4⟩ := hA
  obtain ⟨b1, b2, b3, b4⟩ := hB
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, a1, a2, b1, b2, norm_mul, a3, a4, b3, b4]

theorem AU_mul_AU {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : AU A) (hB : AU B) : DU (A * B) := by
  obtain ⟨a1, a2, a3, a4⟩ := hA
  obtain ⟨b1, b2, b3, b4⟩ := hB
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, a1, a2, b1, b2, norm_mul, a3, a4, b3, b4]

theorem DU_one : DU (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

theorem list_prod_DU_AU {α : Type} (f : α → Matrix (Fin 2) (Fin 2) ℂ) (P : α → Prop)
    [DecidablePred P] (hP : ∀ a, P a → AU (f a)) (hN : ∀ a, ¬ P a → DU (f a)) (l : List α) :
    (Even (l.countP (fun a => decide (P a))) → DU (l.map f).prod) ∧
      (¬ Even (l.countP (fun a => decide (P a))) → AU (l.map f).prod) := by
  induction l with
  | nil =>
    refine ⟨fun _ => ?_, fun h => absurd (by simp) h⟩
    simpa using DU_one
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.countP_cons]
    by_cases ha : P a
    · simp only [ha, decide_true, if_true]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have : ¬ Even (l.countP (fun a => decide (P a))) := by
          intro h'; exact (Nat.even_add_one.mp h) h'
        exact AU_mul_AU (hP a ha) (ih.2 this)
      · have : Even (l.countP (fun a => decide (P a))) := by
          by_contra h'; exact h (Nat.even_add_one.mpr h')
        exact AU_mul_DU (hP a ha) (ih.1 this)
    · simp only [ha, decide_false]
      refine ⟨fun h => DU_mul_DU (hN a ha) (ih.1 (by simpa using h)),
        fun h => DU_mul_AU (hN a ha) (ih.2 (by simpa using h))⟩

theorem mjSite_class (n : ℕ) (p : Fin (2 * n)) (k : Fin n) :
    (p.val / 2 = k.val → AU (mjSite n p k)) ∧ (¬ p.val / 2 = k.val → DU (mjSite n p k)) := by
  unfold mjSite
  constructor
  · intro h
    have h1 : ¬ k.val < p.val / 2 := by omega
    have h2 : k.val = p.val / 2 := by omega
    rw [if_neg h1, if_pos h2]
    split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pauliX, pauliY]
  · intro h
    by_cases h1 : k.val < p.val / 2
    · rw [if_pos h1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pauliZ]
    · have h2 : ¬ k.val = p.val / 2 := by omega
      rw [if_neg h1, if_neg h2]; exact DU_one

theorem ps_list_prod {n : ℕ} (L : List (Fin n → Matrix (Fin 2) (Fin 2) ℂ)) :
    (L.map pauliString).prod = pauliString (fun k => (L.map (fun σ => σ k)).prod) := by
  induction L with
  | nil => simp only [List.map_nil, List.prod_nil]; exact (ps_one n).symm
  | cons σ L ih => simp only [List.map_cons, List.prod_cons, ih, ps_mul]

theorem majProd_ps (n : ℕ) (S : Finset (Fin (2 * n))) :
    majProd n S = pauliString (fun k => ((S.sort (· ≤ ·)).map (fun p => mjSite n p k)).prod) := by
  unfold majProd
  have : (S.sort (· ≤ ·)).map (majorana n) = ((S.sort (· ≤ ·)).map (mjSite n)).map pauliString := by
    rw [List.map_map]; rfl
  rw [this, ps_list_prod]
  simp only [List.map_map]
  rfl

theorem majProd_00 (n : ℕ) (S : Finset (Fin (2 * n))) :
    majProd n S 0 0 = ∏ k : Fin n, ((S.sort (· ≤ ·)).map (fun p => mjSite n p k)).prod 0 0 := by
  rw [majProd_ps]; rfl

/-- `S` meets every pair `{2k, 2k+1}` in an even number of points. -/
def PairEven (n : ℕ) (S : Finset (Fin (2 * n))) : Prop :=
  ∀ k : Fin n, Even (S.filter (fun p => p.val / 2 = k.val)).card

instance (n : ℕ) : DecidablePred (PairEven n) := fun S => by
  unfold PairEven; infer_instance

theorem site_DU_AU (n : ℕ) (S : Finset (Fin (2 * n))) (k : Fin n) :
    (Even (S.filter (fun p => p.val / 2 = k.val)).card →
        DU ((S.sort (· ≤ ·)).map (fun p => mjSite n p k)).prod) ∧
    (¬ Even (S.filter (fun p => p.val / 2 = k.val)).card →
        AU ((S.sort (· ≤ ·)).map (fun p => mjSite n p k)).prod) := by
  have h := list_prod_DU_AU (fun p => mjSite n p k) (fun p => p.val / 2 = k.val)
    (fun p hp => (mjSite_class n p k).1 hp) (fun p hp => (mjSite_class n p k).2 hp)
    (S.sort (· ≤ ·))
  rw [List.countP_eq_length_filter, sort_filter_len S (fun p => p.val / 2 = k.val)] at h
  exact h

theorem norm_majProd_00 (n : ℕ) (S : Finset (Fin (2 * n))) :
    ‖majProd n S 0 0‖ = if PairEven n S then 1 else 0 := by
  rw [majProd_00, norm_prod]
  split_ifs with h
  · exact Finset.prod_eq_one (fun k _ => ((site_DU_AU n S k).1 (h k)).2.2.1)
  · unfold PairEven at h
    rw [not_forall] at h
    obtain ⟨k, hk⟩ := h
    have h0 := ((site_DU_AU n S k).2 hk).1
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [h0, norm_zero])

theorem trace_vac (n : ℕ) (A : Op n) : (A * proj (vac n)).trace = A 0 0 := by
  rw [tr_proj]
  simp [vac, dotProduct, Matrix.mulVec]

theorem re_sq_vac (n : ℕ) (S : Finset (Fin (2 * n))) :
    ((majHerm n S * proj (vac n)).trace.re) ^ 2 = if PairEven n S then 1 else 0 := by
  have hreal := herm_tr_real n S (proj (vac n)) (proj_vac_herm n)
  have hnorm : ‖(majHerm n S * proj (vac n)).trace‖ = if PairEven n S then 1 else 0 := by
    rw [trace_vac, majHerm_eq, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow, norm_neg,
      Complex.norm_I, one_pow, one_mul, norm_majProd_00]
  have key : ((majHerm n S * proj (vac n)).trace.re) ^ 2 =
      ‖(majHerm n S * proj (vac n)).trace‖ ^ 2 := by
    have h1 : ‖(((majHerm n S * proj (vac n)).trace.re ^ 2 : ℝ) : ℂ)‖ =
        ‖((majHerm n S * proj (vac n)).trace) ^ 2‖ := by rw [hreal]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_pow] at h1
    exact h1
  rw [key, hnorm]; split_ifs <;> simp

/-! ### counting the pair-even sets -/

/-- `p ↦ ⌊p/2⌋`, the mode of the Majorana index `p`. -/
def half (n : ℕ) (p : Fin (2 * n)) : Fin n := ⟨p.val / 2, by have := p.2; omega⟩

/-- `P(T) = ⋃_{k ∈ T} {2k, 2k+1}`. -/
def pairSet (n : ℕ) (T : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun p => half n p ∈ T)

theorem half_eq_iff (n : ℕ) (p : Fin (2 * n)) (k : Fin n) : half n p = k ↔ p.val / 2 = k.val := by
  simp [half, Fin.ext_iff]

theorem fiber_eq (n : ℕ) (k : Fin n) :
    (Finset.univ.filter (fun p : Fin (2 * n) => p.val / 2 = k.val)) =
      {⟨2 * k.val, by have := k.isLt; omega⟩, ⟨2 * k.val + 1, by have := k.isLt; omega⟩} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]
  omega

theorem fiber_card (n : ℕ) (k : Fin n) :
    (Finset.univ.filter (fun p : Fin (2 * n) => p.val / 2 = k.val)).card = 2 := by
  rw [fiber_eq, Finset.card_pair]
  simp [Fin.ext_iff]

theorem pairSet_filter (n : ℕ) (T : Finset (Fin n)) (k : Fin n) :
    (pairSet n T).filter (fun p => p.val / 2 = k.val) =
      if k ∈ T then Finset.univ.filter (fun p : Fin (2 * n) => p.val / 2 = k.val) else ∅ := by
  ext p
  simp only [pairSet, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with hk
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩; rw [show half n p = k from (half_eq_iff n p k).mpr h]; exact hk
  · simp only [Finset.notMem_empty, iff_false, not_and]
    intro h1 h2; rw [show half n p = k from (half_eq_iff n p k).mpr h2] at h1; exact hk h1

theorem pairSet_pairEven (n : ℕ) (T : Finset (Fin n)) : PairEven n (pairSet n T) := by
  intro k
  rw [pairSet_filter]
  split_ifs
  · rw [fiber_card]; exact even_two
  · simp

theorem pairSet_card (n : ℕ) (T : Finset (Fin n)) : (pairSet n T).card = 2 * T.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := half n) (t := T)
    (fun p hp => by simpa [pairSet] using hp)]
  rw [Finset.sum_congr rfl (g := fun _ => 2)]
  · simp [mul_comm]
  · intro k hk
    have : (pairSet n T).filter (fun p => half n p = k) =
        (pairSet n T).filter (fun p => p.val / 2 = k.val) :=
      Finset.filter_congr (fun p _ => half_eq_iff n p k)
    rw [this, pairSet_filter, if_pos hk, fiber_card]

theorem pairSet_image (n : ℕ) (T : Finset (Fin n)) : (pairSet n T).image (half n) = T := by
  ext k
  simp only [Finset.mem_image, pairSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact hp
  · intro hk
    have e : half n ⟨2 * k.val, by have := k.isLt; omega⟩ = k := by
      apply Fin.ext; simp only [half]; omega
    exact ⟨⟨2 * k.val, by have := k.isLt; omega⟩, by rw [e]; exact hk, e⟩

theorem pairEven_fiber (n : ℕ) (S : Finset (Fin (2 * n))) (hS : PairEven n S) (k : Fin n)
    (q : Fin (2 * n)) (hq : q ∈ S) (hqk : q.val / 2 = k.val) :
    S.filter (fun p => p.val / 2 = k.val) =
      Finset.univ.filter (fun p : Fin (2 * n) => p.val / 2 = k.val) := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.2
  · rw [fiber_card]
    have h1 : 0 < (S.filter (fun p => p.val / 2 = k.val)).card :=
      Finset.card_pos.mpr ⟨q, by simp [hq, hqk]⟩
    obtain ⟨m, hm⟩ := hS k
    omega

theorem pairSet_image_eq (n : ℕ) (S : Finset (Fin (2 * n))) (hS : PairEven n S) :
    pairSet n (S.image (half n)) = S := by
  ext p
  simp only [pairSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, hqp⟩
    have hqk : q.val / 2 = (half n p).val := by rw [← hqp]; rfl
    have hfib := pairEven_fiber n S hS (half n p) q hq hqk
    have hp : p ∈ Finset.univ.filter (fun p' : Fin (2 * n) => p'.val / 2 = (half n p).val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [← hfib] at hp
    exact (Finset.mem_filter.mp hp).1
  · intro hp; exact ⟨p, hp, rfl⟩

theorem pairEven_card (n : ℕ) (S : Finset (Fin (2 * n))) (hS : PairEven n S) :
    S.card = 2 * (S.image (half n)).card := by
  conv_lhs => rw [← pairSet_image_eq n S hS]
  exact pairSet_card n _

theorem card_pairEven (n ℓ : ℕ) :
    (((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * ℓ)).filter (PairEven n)).card =
      n.choose ℓ := by
  have h : (((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * ℓ)).filter (PairEven n)) =
      ((Finset.univ : Finset (Fin n)).powersetCard ℓ).image (pairSet n) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨hc, hS⟩
      refine ⟨S.image (half n), ?_, pairSet_image_eq n S hS⟩
      have := pairEven_card n S hS
      omega
    · rintro ⟨T, hT, rfl⟩
      exact ⟨by rw [pairSet_card, hT], pairSet_pairEven n T⟩
  rw [h, Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  intro T1 _ T2 _ hT
  have := congrArg (Finset.image (half n)) hT
  simpa [pairSet_image] using this

theorem sectorPurity_vac (n ℓ : ℕ) : sectorPurity n ℓ (proj (vac n)) = (n.choose ℓ : ℝ) := by
  unfold sectorPurity
  simp only [re_sq_vac]
  rw [Finset.sum_boole]
  exact_mod_cast card_pairEven n ℓ

theorem sectorPurity_nonneg (n ℓ : ℕ) (ρ : Op n) : 0 ≤ sectorPurity n ℓ ρ :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem sectorPurity_gaussPure (n ℓ : ℕ) (σ : Op n) (hσ : σ ∈ gaussPure n) :
    sectorPurity n ℓ σ = (n.choose ℓ : ℝ) := by
  obtain ⟨U, hU, rfl⟩ := hσ
  unfold sectorPurity
  rw [A_inv n U hU (proj (vac n)) (proj_vac_herm n) (2 * ℓ)]
  exact sectorPurity_vac n ℓ

theorem gaussPure_herm (n : ℕ) (σ : Op n) (hσ : σ ∈ gaussPure n) : σᴴ = σ := by
  obtain ⟨U, hU, rfl⟩ := hσ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, proj_vac_herm]
  simp [Matrix.star_eq_conjTranspose, mul_assoc]

theorem tr_re_comb (n : ℕ) (S : Finset (Fin (2 * n))) (x y : Op n) (a b : ℝ) :
    (majHerm n S * (a • x + b • y)).trace.re =
      a * (majHerm n S * x).trace.re + b * (majHerm n S * y).trace.re := by
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul]
  simp [Complex.add_re]

theorem sectorPurity_le_of_convGauss (n ℓ : ℕ) (σ : Op n) (hσ : σ ∈ convGauss n) :
    σᴴ = σ ∧ sectorPurity n ℓ σ ≤ (n.choose ℓ : ℝ) := by
  have hconv : Convex ℝ {σ : Op n | σᴴ = σ ∧ sectorPurity n ℓ σ ≤ (n.choose ℓ : ℝ)} := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hx.1,
        hy.1]
      simp
    · show sectorPurity n ℓ (a • x + b • y) ≤ _
      have h1 : ∀ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * ℓ),
          ((majHerm n S * (a • x + b • y)).trace.re) ^ 2 ≤
            a * ((majHerm n S * x).trace.re) ^ 2 + b * ((majHerm n S * y).trace.re) ^ 2 := by
        intro S _
        rw [tr_re_comb]
        set u := (majHerm n S * x).trace.re
        set v := (majHerm n S * y).trace.re
        have key : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
          rw [show b = 1 - a by linarith]; ring
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
      calc sectorPurity n ℓ (a • x + b • y)
          ≤ ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * ℓ),
              (a * ((majHerm n S * x).trace.re) ^ 2 + b * ((majHerm n S * y).trace.re) ^ 2) :=
            Finset.sum_le_sum h1
        _ = a * sectorPurity n ℓ x + b * sectorPurity n ℓ y := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
        _ ≤ a * (n.choose ℓ : ℝ) + b * (n.choose ℓ : ℝ) := by
            gcongr
            · exact hx.2
            · exact hy.2
        _ = (n.choose ℓ : ℝ) := by rw [← add_mul, hab, one_mul]
  have hsub : gaussPure n ⊆ {σ : Op n | σᴴ = σ ∧ sectorPurity n ℓ σ ≤ (n.choose ℓ : ℝ)} := by
    intro σ hσ
    exact ⟨gaussPure_herm n σ hσ, le_of_eq (sectorPurity_gaussPure n ℓ σ hσ)⟩
  exact convexHull_min hsub hconv hσ

/-! ### Theorem 8 -/

theorem evenSeed_card (n ℓ : ℕ) (hℓn : ℓ ≤ n) :
    ((Finset.univ : Finset (Fin (2 * n))).filter (fun p => p.val < 2 * ℓ)).card = 2 * ℓ := by
  rw [Fin.card_filter_val_lt]; omega

theorem weMoment_evenSeed (n ℓ : ℕ) (hℓn : ℓ ≤ n) (ρ : Op n) (hρ : ρᴴ = ρ) :
    weMoment (evenSeed n ℓ) (gaussUnitaries n) 2 ρ =
      (((2 * n).choose (2 * ℓ) : ℕ) : ℝ)⁻¹ * sectorPurity n ℓ ρ := by
  have h := int_xs_sq_formula n
    ((Finset.univ : Finset (Fin (2 * n))).filter (fun p => p.val < 2 * ℓ)) ρ hρ
  rw [evenSeed_card n ℓ hℓn] at h
  have hC : ((((2 * n).choose (2 * ℓ)) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  unfold weMoment sectorPurity
  rw [← h]
  have e : ∀ U : unitaryGroup (Qubits n) ℂ, wexp (evenSeed n ℓ) U ρ =
      xs n ((Finset.univ : Finset (Fin (2 * n))).filter (fun p => p.val < 2 * ℓ)) ρ U :=
    fun U => rfl
  simp only [e]
  field_simp

theorem threshold_evenSeed (n ℓ : ℕ) (hℓn : ℓ ≤ n) :
    weThreshold (evenSeed n ℓ) (gaussUnitaries n) 2 (convGauss n) ^ 2 =
      (n.choose ℓ : ℝ) / ((2 * n).choose (2 * ℓ) : ℝ) := by
  have hCpos : (0 : ℝ) < (((2 * n).choose (2 * ℓ) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  set C : ℝ := (((2 * n).choose (2 * ℓ) : ℕ) : ℝ) with hC
  set v : ℝ := (n.choose ℓ : ℝ) / C with hv_def
  have hv : 0 ≤ v := div_nonneg (Nat.cast_nonneg _) hCpos.le
  have hnorm : ∀ σ ∈ convGauss n, weNorm (evenSeed n ℓ) (gaussUnitaries n) 2 σ =
      (C⁻¹ * sectorPurity n ℓ σ) ^ (((2 : ℕ) : ℝ)⁻¹) := by
    intro σ hσ
    unfold weNorm
    rw [weMoment_evenSeed n ℓ hℓn σ (sectorPurity_le_of_convGauss n ℓ σ hσ).1]
  have hvac : proj (vac n) ∈ convGauss n :=
    subset_convexHull ℝ _ ⟨1, (gaussUnitaries n).one_mem, by simp⟩
  have hsup : weThreshold (evenSeed n ℓ) (gaussUnitaries n) 2 (convGauss n) =
      v ^ (((2 : ℕ) : ℝ)⁻¹) := by
    unfold weThreshold
    apply IsGreatest.csSup_eq
    refine ⟨⟨proj (vac n), hvac, ?_⟩, ?_⟩
    · beta_reduce
      rw [hnorm _ hvac, sectorPurity_vac, hv_def, div_eq_inv_mul]
    · rintro _ ⟨σ, hσ, rfl⟩
      beta_reduce
      rw [hnorm σ hσ]
      apply Real.rpow_le_rpow
      · exact mul_nonneg (inv_nonneg.mpr hCpos.le) (sectorPurity_nonneg n ℓ σ)
      · rw [hv_def, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (sectorPurity_le_of_convGauss n ℓ σ hσ).2
          (inv_nonneg.mpr hCpos.le)
      · positivity
  rw [hsup, Real.rpow_inv_natCast_pow hv (by norm_num)]


/-! ## The Majorana correlation matrix and the first sector purity -/

/-- `G_{jk}(φ) = Re Tr(-i γ_j γ_k φ)`. -/
def Gm (n : ℕ) (φ : Op n) (j k : Fin (2 * n)) : ℝ :=
  (-Complex.I * (majorana n j * majorana n k * φ).trace).re

theorem Gm_diag (n : ℕ) (φ : Op n) (hφ : φ.trace = 1) (j : Fin (2 * n)) : Gm n φ j j = 0 := by
  unfold Gm; rw [maj_sq, one_mul, hφ]; simp

theorem Gm_anti (n : ℕ) (φ : Op n) (j k : Fin (2 * n)) (hjk : j ≠ k) :
    Gm n φ k j = -Gm n φ j k := by
  unfold Gm
  have : majorana n k * majorana n j * φ = -(majorana n j * majorana n k * φ) := by
    rw [maj_anti n k j (Ne.symm hjk), neg_mul]
  rw [this, Matrix.trace_neg, mul_neg, Complex.neg_re]

theorem majHerm_pair (n : ℕ) (j k : Fin (2 * n)) (hjk : j < k) :
    majHerm n {j, k} = (-Complex.I) • (majorana n j * majorana n k) := by
  have hs : ({j, k} : Finset (Fin (2 * n))).sort (· ≤ ·) = [j, k] := by
    have h1 : ∀ b ∈ ({k} : Finset (Fin (2 * n))), j ≤ b := by
      intro b hb; rw [Finset.mem_singleton] at hb; rw [hb]; exact hjk.le
    have h2 : j ∉ ({k} : Finset (Fin (2 * n))) := by simp [hjk.ne]
    rw [Finset.sort_insert (· ≤ ·) h1 h2]
    simp
  have hc : ({j, k} : Finset (Fin (2 * n))).card = 2 := Finset.card_pair hjk.ne
  rw [majHerm_eq, hc]
  unfold majProd; rw [hs]; simp

theorem tr_majHerm_pair (n : ℕ) (φ : Op n) (j k : Fin (2 * n)) (hjk : j < k) :
    (majHerm n {j, k} * φ).trace.re = Gm n φ j k := by
  rw [majHerm_pair n j k hjk, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]; rfl

theorem pair_inj {α : Type} [LinearOrder α] (a b c d : α) (hab : a < b) (hcd : c < d)
    (h : ({a, b} : Finset α) = {c, d}) : a = c ∧ b = d := by
  have ha : a ∈ ({c, d} : Finset α) := h ▸ (by simp)
  have hb : b ∈ ({c, d} : Finset α) := h ▸ (by simp)
  have hc : c ∈ ({a, b} : Finset α) := h.symm ▸ (by simp)
  have hd : d ∈ ({a, b} : Finset α) := h.symm ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    rcases hd with hd | hd <;> subst_vars <;>
    first | exact ⟨rfl, rfl⟩ | (exfalso; exact lt_irrefl _ (lt_trans hab hcd)) |
      (exfalso; exact lt_irrefl _ hab) | (exfalso; exact lt_irrefl _ hcd) |
      (exfalso; exact lt_asymm hab hcd) | skip
  all_goals first | exact ⟨rfl, rfl⟩ | (exfalso; exact lt_irrefl _ (lt_trans hab hcd)) |
      (exfalso; exact lt_irrefl _ (lt_trans hcd hab)) | (exfalso; exact lt_asymm hab hcd)

theorem sectorPurity_one_eq (n : ℕ) (φ : Op n) :
    sectorPurity n 1 φ = ∑ j : Fin (2 * n), ∑ k : Fin (2 * n),
      (if j < k then (Gm n φ j k) ^ 2 else 0) := by
  unfold sectorPurity
  rw [show 2 * 1 = 2 by rfl]
  have himg : ((Finset.univ : Finset (Fin (2 * n) × Fin (2 * n))).filter (fun p => p.1 < p.2)).image
      (fun p => ({p.1, p.2} : Finset (Fin (2 * n)))) =
      (Finset.univ : Finset (Fin (2 * n))).powersetCard 2 := by
    ext S
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact Finset.card_pair hp.ne
    · intro hS
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS
      rcases lt_or_gt_of_ne hxy with h | h
      · exact ⟨(x, y), h, rfl⟩
      · exact ⟨(y, x), h, Finset.pair_comm _ _⟩
  rw [← himg, Finset.sum_image]
  · rw [← Finset.sum_product' (f := fun j k => if j < k then (Gm n φ j k) ^ 2 else 0)]
    rw [← Finset.univ_product_univ, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs with h
    · rw [tr_majHerm_pair n φ p.1 p.2 h]
    · rfl
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hq
    obtain ⟨h1, h2⟩ := pair_inj p.1 p.2 q.1 q.2 hp hq hpq
    exact Prod.ext h1 h2

theorem sum_Gm_sq (n : ℕ) (φ : Op n) (hφ : φ.trace = 1) :
    ∑ j : Fin (2 * n), ∑ k : Fin (2 * n), (Gm n φ j k) ^ 2 = 2 * sectorPurity n 1 φ := by
  rw [sectorPurity_one_eq]
  have hsplit : ∀ j k : Fin (2 * n), (Gm n φ j k) ^ 2 =
      (if j < k then (Gm n φ j k) ^ 2 else 0) + (if k < j then (Gm n φ k j) ^ 2 else 0) := by
    intro j k
    rcases lt_trichotomy j k with h | h | h
    · simp [h, not_lt.mpr h.le]
    · subst h; simp [Gm_diag n φ hφ]
    · simp [h, not_lt.mpr h.le, Gm_anti n φ k j h.ne]
  rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => hsplit j k))]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j k => if k < j then (Gm n φ k j) ^ 2 else 0)]
  ring

/-! ## Reflection unitaries `γ(v) Z^{⊗n}` for arbitrary unit vectors -/

/-- `γ(v) = Σ_k v_k γ_k`. -/
def gvec (n : ℕ) (v : Fin (2 * n) → ℝ) : Op n := ∑ k, ((v k : ℝ) : ℂ) • majorana n k

theorem gvec_herm (n : ℕ) (v : Fin (2 * n) → ℝ) : (gvec n v)ᴴ = gvec n v := by
  unfold gvec
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.conjTranspose_smul, maj_herm]; simp

theorem maj_gvec (n : ℕ) (v : Fin (2 * n) → ℝ) (j : Fin (2 * n)) :
    majorana n j * gvec n v + gvec n v * majorana n j = ((2 * v j : ℝ) : ℂ) • (1 : Op n) := by
  unfold gvec
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  have e : ∀ k, majorana n j * (((v k : ℝ) : ℂ) • majorana n k) +
      (((v k : ℝ) : ℂ) • majorana n k) * majorana n j =
      ((v k : ℝ) : ℂ) • (majorana n j * majorana n k + majorana n k * majorana n j) := by
    intro k; rw [mul_smul_comm, smul_mul_assoc, smul_add]
  simp only [e]
  rw [Finset.sum_eq_single j]
  · rw [maj_sq, ← two_smul ℂ (1 : Op n), smul_smul]
    congr 1; push_cast; ring
  · intro k _ hkj
    rw [maj_anti n j k (Ne.symm hkj), neg_add_cancel, smul_zero]
  · simp

theorem gvec_sq (n : ℕ) (v : Fin (2 * n) → ℝ) (hv : ∑ k, v k ^ 2 = 1) :
    gvec n v * gvec n v = 1 := by
  have h : gvec n v * gvec n v + gvec n v * gvec n v = (2 : ℂ) • (1 : Op n) := by
    conv_lhs => rw [show gvec n v * gvec n v + gvec n v * gvec n v =
      (∑ k, ((v k : ℝ) : ℂ) • majorana n k) * gvec n v +
        gvec n v * (∑ k, ((v k : ℝ) : ℂ) • majorana n k) from rfl]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    have e : ∀ k, ((v k : ℝ) : ℂ) • majorana n k * gvec n v +
        gvec n v * (((v k : ℝ) : ℂ) • majorana n k) =
        (((v k : ℝ) : ℂ) * ((2 * v k : ℝ) : ℂ)) • (1 : Op n) := by
      intro k
      rw [smul_mul_assoc, mul_smul_comm, ← smul_add, maj_gvec, smul_smul]
    simp only [e]
    rw [← Finset.sum_smul]
    congr 1
    have : ∑ k, v k * (2 * v k) = 2 := by
      rw [show (∑ k, v k * (2 * v k)) = 2 * ∑ k, v k ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring), hv]; ring
    exact_mod_cast this
  rw [← two_smul ℂ (gvec n v * gvec n v)] at h
  exact smul_right_injective (Op n) (two_ne_zero) h

theorem parity_gvec (n : ℕ) (v : Fin (2 * n) → ℝ) :
    parity n * gvec n v * parity n = -gvec n v := by
  unfold gvec
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [mul_smul_comm, smul_mul_assoc, parity_conj_maj, smul_neg]

theorem gvec_conj (n : ℕ) (v : Fin (2 * n) → ℝ) (hv : ∑ k, v k ^ 2 = 1) (j : Fin (2 * n)) :
    gvec n v * majorana n j * gvec n v = ((2 * v j : ℝ) : ℂ) • gvec n v - majorana n j := by
  have h := maj_gvec n v j
  have e : majorana n j * gvec n v = ((2 * v j : ℝ) : ℂ) • (1 : Op n) - gvec n v * majorana n j := by
    rw [← h]; abel
  rw [mul_assoc, e, mul_sub, mul_smul_comm, mul_one, ← mul_assoc, gvec_sq n v hv, one_mul]

/-- The reflection `R_v = I − 2vvᵀ`. -/
def reflM (n : ℕ) (v : Fin (2 * n) → ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun j k => (if j = k then 1 else 0) - 2 * v j * v k

theorem reflM_apply (n : ℕ) (v : Fin (2 * n) → ℝ) (j k : Fin (2 * n)) :
    reflM n v j k = (if j = k then 1 else 0) - 2 * v j * v k := rfl

theorem reflM_orth (n : ℕ) (v : Fin (2 * n) → ℝ) (hv : ∑ k, v k ^ 2 = 1) :
    reflM n v ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff' (Fin (2 * n)) ℝ]
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, Matrix.star_apply, star_trivial, reflM_apply]
  have e : ∀ j, ((if j = k then (1:ℝ) else 0) - 2 * v j * v k) *
      ((if j = l then 1 else 0) - 2 * v j * v l) =
      (if j = k then (if j = l then 1 else 0) else 0) - (if j = k then 2 * v j * v l else 0) -
        (if j = l then 2 * v j * v k else 0) + 4 * v k * v l * v j ^ 2 := by
    intro j; split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, ← Finset.mul_sum, hv]
  split_ifs with h
  · subst h; ring
  · ring

theorem star_hv (n : ℕ) (v : Fin (2 * n) → ℝ) :
    star (gvec n v * parity n) = parity n * gvec n v := by
  rw [star_mul, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, gvec_herm, parity_herm]

theorem hv_unit (n : ℕ) (v : Fin (2 * n) → ℝ) (hv : ∑ k, v k ^ 2 = 1) :
    gvec n v * parity n ∈ unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_hv]
  calc gvec n v * parity n * (parity n * gvec n v)
      = gvec n v * (parity n * parity n) * gvec n v := by simp only [mul_assoc]
    _ = 1 := by rw [parity_sq, mul_one, gvec_sq n v hv]

/-- The Gaussian reflection unitary `γ(v) Z^{⊗n}`. -/
def reflU (n : ℕ) (v : Fin (2 * n) → ℝ) (hv : ∑ k, v k ^ 2 = 1) : unitaryGroup (Qubits n) ℂ :=
  ⟨_, hv_unit n v hv⟩

theorem reflM_sum (n : ℕ) (v : Fin (2 * n) → ℝ) (j : Fin (2 * n)) :
    ∑ k, ((reflM n v j k : ℝ) : ℂ) • majorana n k =
      majorana n j - ((2 * v j : ℝ) : ℂ) • gvec n v := by
  have hj : majorana n j = ∑ k, (((if j = k then (1:ℝ) else 0) : ℝ) : ℂ) • majorana n k := by
    simp [Finset.sum_ite_eq]
  unfold gvec
  rw [hj, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [smul_smul, ← sub_smul]
  congr 1
  rw [reflM_apply]
  push_cast; ring

theorem reflU_conj (n : ℕ) (v : Fin (2 * n) → ℝ) (hv : ∑ k, v k ^ 2 = 1) (j : Fin (2 * n)) :
    star (reflU n v hv : Op n) * majorana n j * (reflU n v hv : Op n) =
      ∑ k, ((reflM n v j k : ℝ) : ℂ) • majorana n k := by
  show star (gvec n v * parity n) * majorana n j * (gvec n v * parity n) = _
  rw [star_hv, reflM_sum]
  have e1 : parity n * gvec n v * majorana n j * (gvec n v * parity n) =
      parity n * (gvec n v * majorana n j * gvec n v) * parity n := by simp only [mul_assoc]
  rw [e1, gvec_conj n v hv, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, parity_gvec,
    parity_conj_maj, smul_neg]
  abel

theorem reflU_mem (n : ℕ) (v : Fin (2 * n) → ℝ) (hv : ∑ k, v k ^ 2 = 1) :
    reflU n v hv ∈ gaussUnitaries n := by
  apply Subgroup.subset_closure
  exact ⟨reflM n v, reflM_orth n v hv, fun j => reflU_conj n v hv j⟩

/-! ## Transformation of the correlation matrix -/

theorem trace_sum_sum (n : ℕ) (R1 R2 : Fin (2 * n) → ℝ) (φ : Op n) :
    ((∑ a, ((R1 a : ℝ) : ℂ) • majorana n a) * (∑ b, ((R2 b : ℝ) : ℂ) • majorana n b) * φ).trace =
      ∑ a, ∑ b, ((R1 a * R2 b : ℝ) : ℂ) * (majorana n a * majorana n b * φ).trace := by
  rw [Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.trace_smul, smul_eq_mul]
  push_cast; ring

theorem Gm_conj (n : ℕ) (U : unitaryGroup (Qubits n) ℂ) (R : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hR : ∀ j, star (U : Op n) * majorana n j * (U : Op n) = ∑ k, ((R j k : ℝ) : ℂ) • majorana n k)
    (φ : Op n) (j k : Fin (2 * n)) :
    Gm n ((U : Op n) * φ * star (U : Op n)) j k = ∑ a, ∑ b, R j a * R k b * Gm n φ a b := by
  have h2 : (U : Op n) * star (U : Op n) = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have e : (majorana n j * majorana n k * ((U : Op n) * φ * star (U : Op n))).trace =
      ((star (U : Op n) * majorana n j * (U : Op n)) *
        (star (U : Op n) * majorana n k * (U : Op n)) * φ).trace := by
    calc (majorana n j * majorana n k * ((U : Op n) * φ * star (U : Op n))).trace
        = ((majorana n j * majorana n k * (U : Op n) * φ) * star (U : Op n)).trace := by
          simp only [mul_assoc]
      _ = (star (U : Op n) * (majorana n j * majorana n k * (U : Op n) * φ)).trace :=
          Matrix.trace_mul_comm _ _
      _ = _ := by
          congr 1
          calc star (U : Op n) * (majorana n j * majorana n k * (U : Op n) * φ)
              = star (U : Op n) * majorana n j * 1 * majorana n k * (U : Op n) * φ := by
                simp only [mul_assoc, one_mul]
            _ = _ := by rw [← h2]; simp only [mul_assoc]
  unfold Gm
  rw [e, hR j, hR k, trace_sum_sum, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [mul_left_comm, Complex.re_ofReal_mul]

/-! ## Row bound for the correlation matrix of a state -/

theorem tr_le_one_of_sq (n : ℕ) (K φ : Op n) (hK : Kᴴ = K) (hK2 : K * K = 1) (hφ : IsState φ) :
    (K * φ).trace.re ≤ 1 := by
  set M : Op n := 1 - K with hM
  have hMM : Mᴴ * M = (2 : ℂ) • M := by
    rw [hM, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hK, sub_mul, mul_sub, mul_sub,
      one_mul, mul_one, one_mul, hK2, two_smul]
    abel
  have hpsd := hφ.1.mul_mul_conjTranspose_same M
  have htr := hpsd.trace_nonneg
  have e : (M * φ * Mᴴ).trace = (2 : ℂ) * (1 - (K * φ).trace) := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, hMM, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
      hM, sub_mul, one_mul, Matrix.trace_sub, hφ.2]
  rw [e] at htr
  have := (Complex.le_def.mp htr).1
  simp at this
  linarith

theorem row_bound (n : ℕ) (φ : Op n) (hφ : IsState φ) (j : Fin (2 * n)) :
    ∑ k, (Gm n φ j k) ^ 2 ≤ 1 := by
  set r2 := ∑ k, (Gm n φ j k) ^ 2 with hr2
  by_cases h0 : r2 = 0
  · rw [h0]; norm_num
  have hpos : 0 < r2 := lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Ne.symm h0)
  set r := Real.sqrt r2 with hr_def
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  set b : Fin (2 * n) → ℝ := fun k => Gm n φ j k / r with hb_def
  have hr2' : r ^ 2 = r2 := Real.sq_sqrt hpos.le
  have hb : ∑ k, b k ^ 2 = 1 := by
    have : ∑ k, b k ^ 2 = r2 / r ^ 2 := by
      rw [hr2, Finset.sum_div]; refine Finset.sum_congr rfl (fun k _ => ?_); simp only [hb_def]; ring
    rw [this, hr2', div_self h0]
  have hbj : b j = 0 := by simp [hb_def, Gm_diag n φ hφ.2]
  have hanti : gvec n b * majorana n j = -(majorana n j * gvec n b) := by
    have h := maj_gvec n b j
    rw [hbj, mul_zero, Complex.ofReal_zero, zero_smul] at h
    exact eq_neg_of_add_eq_zero_right h
  set K : Op n := (-Complex.I) • (majorana n j * gvec n b) with hK_def
  have hKh : Kᴴ = K := by
    rw [hK_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, gvec_herm, maj_herm, hanti]
    simp
  have hK2 : K * K = 1 := by
    rw [hK_def, smul_mul_assoc, mul_smul_comm, smul_smul]
    have : majorana n j * gvec n b * (majorana n j * gvec n b) = -1 := by
      calc majorana n j * gvec n b * (majorana n j * gvec n b)
          = majorana n j * (gvec n b * majorana n j) * gvec n b := by simp only [mul_assoc]
        _ = -(majorana n j * majorana n j * (gvec n b * gvec n b)) := by
            rw [hanti]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = -1 := by rw [maj_sq, gvec_sq n b hb, one_mul]
    rw [this]; simp
  have htr : (K * φ).trace.re = r := by
    have e1 : (K * φ).trace.re = ∑ k, b k * Gm n φ j k := by
      rw [hK_def, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
      unfold gvec
      rw [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, mul_left_comm,
        Complex.re_ofReal_mul]
      rfl
    rw [e1]
    have : ∑ k, b k * Gm n φ j k = r2 / r := by
      rw [hr2, Finset.sum_div]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [hb_def]; ring
    rw [this, hr_def, div_eq_iff hr.ne', ← sq, Real.sq_sqrt hpos.le]
  have := tr_le_one_of_sq n K φ hKh hK2 hφ
  rw [htr] at this
  have hsq : r2 = r ^ 2 := (Real.sq_sqrt hpos.le).symm
  nlinarith

theorem rows_eq_one (n : ℕ) (φ : Op n) (hφ : IsState φ)
    (hsum : ∑ j, ∑ k, (Gm n φ j k) ^ 2 = 2 * n) (j : Fin (2 * n)) :
    ∑ k, (Gm n φ j k) ^ 2 = 1 := by
  have hle := fun j => row_bound n φ hφ j
  have h0 : ∑ j, (1 - ∑ k, (Gm n φ j k) ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]; simp
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hle j))).mp h0 j
    (Finset.mem_univ _)
  linarith

theorem others_zero {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → ℝ) (i0 : ι)
    (h1 : ∑ i, g i ^ 2 = 1) (h2 : g i0 ^ 2 = 1) (i : ι) (hi : i ≠ i0) : g i = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), h2] at h1
  have h0 : ∑ x ∈ Finset.univ.erase i0, g x ^ 2 = 0 := by linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (g x))).mp h0 i
    (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  exact pow_eq_zero_iff two_ne_zero |>.mp this

theorem Gm_refl_row (n : ℕ) (φ : Op n) (v : Fin (2 * n) → ℝ) (hv : ∑ k, v k ^ 2 = 1)
    (a : Fin (2 * n)) (ha : v a = 0) (m : Fin (2 * n)) :
    Gm n ((reflU n v hv : Op n) * φ * star (reflU n v hv : Op n)) a m =
      Gm n φ a m - 2 * v m * ∑ d, v d * Gm n φ a d := by
  rw [Gm_conj n (reflU n v hv) (reflM n v) (reflU_conj n v hv) φ a m]
  rw [Finset.sum_eq_single a]
  · have hRaa : reflM n v a a = 1 := by rw [reflM_apply, ha]; simp
    rw [hRaa]
    simp only [one_mul, reflM_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun d _ => by ring)
  · intro c _ hc
    apply Finset.sum_eq_zero
    intro d _
    rw [reflM_apply, ha, if_neg (Ne.symm hc)]; ring
  · simp

/-! ## Bringing the correlation matrix to the vacuum form by Gaussian reflections -/

/-- Rows `0, 2, …, 2k−2` of the correlation matrix are the vacuum rows `e_1, e_3, …`. -/
def InvP (n : ℕ) (φ : Op n) (k : ℕ) : Prop :=
  ∀ a : Fin (2 * n), a.val % 2 = 0 → a.val < 2 * k → ∀ m : Fin (2 * n),
    Gm n φ a m = if m.val = a.val + 1 then 1 else 0

theorem inv_odd_row (n : ℕ) (φ : Op n) (hrows : ∀ j, ∑ k, (Gm n φ j k) ^ 2 = 1)
    (k : ℕ) (hinv : InvP n φ k) (a : Fin (2 * n)) (ha : a.val % 2 = 0) (hak : a.val < 2 * k)
    (b : Fin (2 * n)) (hb : b.val = a.val + 1) (m : Fin (2 * n)) (hm : m ≠ a) :
    Gm n φ b m = 0 := by
  have hab : a ≠ b := by intro h; rw [h] at hb; omega
  have hba : Gm n φ b a = -1 := by
    rw [Gm_anti n φ a b hab, hinv a ha hak b, if_pos hb]
  exact others_zero (fun x => Gm n φ b x) a (hrows b) (by simp only [hba]; norm_num) m hm

theorem inv_f_zero (n : ℕ) (φ : Op n) (hφ : IsState φ) (hrows : ∀ j, ∑ k, (Gm n φ j k) ^ 2 = 1)
    (k : ℕ) (hinv : InvP n φ k) (a0 : Fin (2 * n)) (ha0 : a0.val = 2 * k) (m : Fin (2 * n))
    (hm : m.val ≤ 2 * k) : Gm n φ a0 m = 0 := by
  rcases Nat.lt_or_ge m.val (2 * k) with hlt | hge
  · have hne : m ≠ a0 := by intro h; rw [h] at hlt; omega
    rw [Gm_anti n φ m a0 hne]
    rcases Nat.even_or_odd m.val with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [hinv m (by omega) hlt a0, if_neg (by omega)]; simp
    · have h := inv_odd_row n φ hrows k hinv ⟨m.val - 1, by omega⟩ (by simp only; omega)
        (by simp only; omega) m (by simp only; omega) a0
        (by intro h; rw [Fin.ext_iff] at h; simp only at h; omega)
      rw [h]; simp
  · have : m = a0 := Fin.ext (by omega)
    rw [this]; exact Gm_diag n φ hφ.2 a0

theorem step (n : ℕ) (φ : Op n) (hφ : IsState φ) (hrows : ∀ j, ∑ k, (Gm n φ j k) ^ 2 = 1)
    (k : ℕ) (hk : k < n) (hinv : InvP n φ k) :
    ∃ V ∈ gaussUnitaries n, InvP n ((V : Op n) * φ * star (V : Op n)) (k + 1) := by
  set a0 : Fin (2 * n) := ⟨2 * k, by omega⟩ with ha0_def
  set b0 : Fin (2 * n) := ⟨2 * k + 1, by omega⟩ with hb0_def
  have hf0 : ∀ m : Fin (2 * n), m.val ≤ 2 * k → Gm n φ a0 m = 0 :=
    fun m hm => inv_f_zero n φ hφ hrows k hinv a0 rfl m hm
  have hf1 : ∑ m, (Gm n φ a0 m) ^ 2 = 1 := hrows a0
  have hb0a : ∀ m : Fin (2 * n), m = b0 ↔ m.val = a0.val + 1 := by
    intro m; rw [Fin.ext_iff]
  by_cases hfb : Gm n φ a0 b0 = 1
  · refine ⟨1, (gaussUnitaries n).one_mem, ?_⟩
    have e1 : ((1 : unitaryGroup (Qubits n) ℂ) : Op n) * φ * star ((1 : unitaryGroup (Qubits n) ℂ) : Op n) = φ := by
      simp
    rw [e1]
    intro a ha hak m
    rcases Nat.lt_or_ge a.val (2 * k) with hlt | hge
    · exact hinv a ha hlt m
    · have hA : a = a0 := Fin.ext (by simp only [ha0_def]; omega)
      rw [hA]
      by_cases hm : m = b0
      · rw [hm, hfb, if_pos ((hb0a b0).mp rfl)]
      · rw [if_neg (fun h => hm ((hb0a m).mpr h))]
        exact others_zero (fun x => Gm n φ a0 x) b0 hf1 (by simp only [hfb]; norm_num) m hm
  · have hle : Gm n φ a0 b0 ^ 2 ≤ 1 := by
      rw [← hf1]
      exact Finset.single_le_sum (f := fun i => (Gm n φ a0 i) ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ b0)
    have hfb_lt : Gm n φ a0 b0 < 1 := by
      have : Gm n φ a0 b0 ≤ 1 := by nlinarith
      exact lt_of_le_of_ne this hfb
    set u : Fin (2 * n) → ℝ := fun m => Gm n φ a0 m - (if m = b0 then 1 else 0) with hu_def
    have hu2 : ∑ m, u m ^ 2 = 2 - 2 * Gm n φ a0 b0 := by
      have e : ∀ m, u m ^ 2 = (Gm n φ a0 m) ^ 2 - 2 * (if m = b0 then Gm n φ a0 m else 0) +
          (if m = b0 then 1 else 0) := by
        intro m; simp only [hu_def]; split_ifs <;> ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, hf1]
      ring
    have hu2pos : 0 < ∑ m, u m ^ 2 := by rw [hu2]; linarith
    set s := Real.sqrt (∑ m, u m ^ 2) with hs_def
    have hs : 0 < s := Real.sqrt_pos.mpr hu2pos
    have hs2 : s ^ 2 = 2 - 2 * Gm n φ a0 b0 := by rw [hs_def, Real.sq_sqrt hu2pos.le, hu2]
    set v : Fin (2 * n) → ℝ := fun m => u m / s with hv_def
    have hv : ∑ m, v m ^ 2 = 1 := by
      have : ∑ m, v m ^ 2 = (∑ m, u m ^ 2) / s ^ 2 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun m _ => ?_); simp only [hv_def]; ring
      rw [this, hs_def, Real.sq_sqrt hu2pos.le, div_self hu2pos.ne']
    have hv0 : ∀ m : Fin (2 * n), m.val ≤ 2 * k → v m = 0 := by
      intro m hm
      have hmb : m ≠ b0 := by intro h; rw [Fin.ext_iff] at h; simp only [hb0_def] at h; omega
      simp only [hv_def, hu_def, hf0 m hm, if_neg hmb]; simp
    refine ⟨reflU n v hv, reflU_mem n v hv, ?_⟩
    intro a ha hak m
    rw [Gm_refl_row n φ v hv a (hv0 a (by omega)) m]
    rcases Nat.lt_or_ge a.val (2 * k) with hlt | hge
    · have hsum : ∑ d, v d * Gm n φ a d = 0 := by
        apply Finset.sum_eq_zero
        intro d _
        rw [hinv a ha hlt d]
        split_ifs with h
        · rw [hv0 d (by omega)]; ring
        · ring
      rw [hsum, mul_zero, sub_zero]; exact hinv a ha hlt m
    · have hA : a = a0 := Fin.ext (by simp only [ha0_def]; omega)
      rw [hA]
      have hsum : ∑ d, v d * Gm n φ a0 d = s / 2 := by
        have e : ∀ d, v d * Gm n φ a0 d =
            ((Gm n φ a0 d) ^ 2 - (if d = b0 then Gm n φ a0 d else 0)) / s := by
          intro d; simp only [hv_def, hu_def]; split_ifs <;> ring
        simp only [e, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, hf1]
        field_simp
        nlinarith [hs2]
      rw [hsum]
      have : Gm n φ a0 m - 2 * v m * (s / 2) = Gm n φ a0 m - u m := by
        simp only [hv_def]; field_simp
      rw [this]
      simp only [hu_def]
      by_cases hm : m = b0
      · rw [if_pos hm, if_pos ((hb0a m).mp hm)]; ring
      · rw [if_neg hm, if_neg (fun h => hm ((hb0a m).mpr h))]; ring

/-! ## The procedure and the vacuum -/

theorem conj_state (n : ℕ) (U : unitaryGroup (Qubits n) ℂ) (ψ : Op n) (hψ : IsState ψ) :
    IsState ((U : Op n) * ψ * star (U : Op n)) := by
  have h1 : star (U : Op n) * (U : Op n) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  refine ⟨?_, ?_⟩
  · have := hψ.1.mul_mul_conjTranspose_same (U : Op n)
    simpa [Matrix.star_eq_conjTranspose] using this
  · rw [Matrix.trace_mul_comm, ← mul_assoc, h1, one_mul, hψ.2]

theorem procedure (n : ℕ) (ψ : Op n) (hψ : IsState ψ) (hB : sectorPurity n 1 ψ = n) :
    ∀ k ≤ n, ∃ U ∈ gaussUnitaries n, InvP n ((U : Op n) * ψ * star (U : Op n)) k := by
  intro k
  induction k with
  | zero => intro _; exact ⟨1, (gaussUnitaries n).one_mem, fun a _ h => absurd h (by omega)⟩
  | succ k ih =>
    intro hk
    obtain ⟨U, hU, hinv⟩ := ih (by omega)
    have hφ : IsState ((U : Op n) * ψ * star (U : Op n)) := conj_state n U ψ hψ
    have hB' : sectorPurity n 1 ((U : Op n) * ψ * star (U : Op n)) = n := by
      rw [← hB]; unfold sectorPurity; exact A_inv n U hU ψ hψ.1.isHermitian (2 * 1)
    have hrows : ∀ j, ∑ m, (Gm n ((U : Op n) * ψ * star (U : Op n)) j m) ^ 2 = 1 :=
      rows_eq_one n _ hφ (by rw [sum_Gm_sq n _ hφ.2, hB'])
    obtain ⟨V, hV, hinv'⟩ := step n _ hφ hrows k (by omega) hinv
    refine ⟨V * U, (gaussUnitaries n).mul_mem hV hU, ?_⟩
    have e : ((V * U : unitaryGroup (Qubits n) ℂ) : Op n) * ψ *
        star ((V * U : unitaryGroup (Qubits n) ℂ) : Op n) =
        (V : Op n) * ((U : Op n) * ψ * star (U : Op n)) * star (V : Op n) := by
      simp only [Subgroup.coe_mul, Submonoid.coe_mul, star_mul, mul_assoc]
    rw [e]; exact hinv'

/-- `Z_i` on qubit `i`. -/
def Zs (n : ℕ) (i : Fin n) : Op n := pauliString (fun k => if k = i then pauliZ else 1)

theorem Zs_eq (n : ℕ) (i : Fin n) :
    (-Complex.I) • (majorana n ⟨2 * i.val, by omega⟩ * majorana n ⟨2 * i.val + 1, by omega⟩) =
      Zs n i := by
  rw [majorana_eq, majorana_eq, ps_mul]
  have e : (fun k => mjSite n ⟨2 * i.val, by omega⟩ k * mjSite n ⟨2 * i.val + 1, by omega⟩ k) =
      fun k => (if k = i then Complex.I else 1) • (if k = i then pauliZ else 1) := by
    funext k
    unfold mjSite
    simp only
    have h1 : (2 * i.val) / 2 = i.val := by omega
    have h2 : (2 * i.val + 1) / 2 = i.val := by omega
    rw [h1, h2]
    by_cases hk : k = i
    · subst hk
      simp only [lt_irrefl, if_false, if_true]
      have h3 : (2 * k.val) % 2 = 0 := by omega
      have h4 : ¬ (2 * k.val + 1) % 2 = 0 := by omega
      rw [if_pos h3, if_neg h4]
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
    · have hk' : k.val ≠ i.val := fun h => hk (Fin.ext h)
      simp only [hk, if_false, one_smul]
      rcases Nat.lt_or_gt_of_ne hk' with h | h
      · rw [if_pos h, if_pos h]
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), one_mul]
  rw [e, ps_smul]
  have hp : (∏ k : Fin n, (if k = i then Complex.I else 1)) = Complex.I := by
    rw [Finset.prod_ite_eq']; simp
  rw [hp, smul_smul]
  unfold Zs
  simp

theorem Zs_apply (n : ℕ) (i : Fin n) (x y : Qubits n) :
    Zs n i x y = if x = y then (if x i = 0 then 1 else -1) else 0 := by
  unfold Zs pauliString
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, Finset.prod_eq_single i]
    · simp only [if_true, pauliZ, ne_eq, not_true_eq_false, if_false]
    · intro k _ hk; simp [hk]
    · simp
  · rw [if_neg hxy]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
      by_contra hc; push Not at hc; exact hxy (funext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    by_cases hki : k = i
    · simp [hki, pauliZ] at hk ⊢; intro h; exact absurd h hk
    · simp [hki, hk]

theorem Gm_pair_Zs (n : ℕ) (φ : Op n) (i : Fin n) :
    Gm n φ ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩ = (Zs n i * φ).trace.re := by
  rw [← Zs_eq n i, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]; rfl

theorem re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.mul_re]

theorem tr_Zs_proj_re (n : ℕ) (i : Fin n) (w : Qubits n → ℂ) :
    (Zs n i * proj w).trace.re = ∑ x, (if x i = 0 then (1 : ℝ) else -1) * ‖w x‖ ^ 2 := by
  rw [tr_proj]
  simp only [dotProduct, Matrix.mulVec, Zs_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  split_ifs with h
  · rw [one_mul, one_mul, re_star_mul_self]
  · rw [neg_one_mul, mul_neg, Complex.neg_re, re_star_mul_self, neg_one_mul]

theorem unit_norm_sum (n : ℕ) (w : Qubits n → ℂ) (hw : IsUnitVec w) : ∑ x, ‖w x‖ ^ 2 = 1 := by
  have h := congrArg Complex.re hw
  unfold dotProduct at h
  simp only [Pi.star_apply, Complex.re_sum, re_star_mul_self, Complex.one_re] at h
  exact h

theorem vac_of_Zs (n : ℕ) (w : Qubits n → ℂ) (hw : IsUnitVec w)
    (hz : ∀ i : Fin n, (Zs n i * proj w).trace.re = 1) : ∀ x : Qubits n, x ≠ 0 → w x = 0 := by
  intro x hx
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  have hnorm := unit_norm_sum n w hw
  have hzi := hz i
  rw [tr_Zs_proj_re] at hzi
  have h0 : ∑ y, (1 - (if y i = 0 then (1 : ℝ) else -1)) * ‖w y‖ ^ 2 = 0 := by
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hnorm, hzi, sub_self]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by
    split_ifs <;> positivity)).mp h0 x (Finset.mem_univ _)
  rw [if_neg hi] at hterm
  have : ‖w x‖ ^ 2 = 0 := by linarith
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)

theorem gauss_of_B1 (n : ℕ) (ψ : Op n) (hψ : IsPureState ψ) (hB : sectorPurity n 1 ψ = n) :
    ψ ∈ gaussPure n := by
  obtain ⟨v, hv, rfl⟩ := hψ
  have hst : IsState (proj v) := by
    refine ⟨Matrix.posSemidef_vecMulVec_self_star v, ?_⟩
    unfold proj; rw [Matrix.trace_vecMulVec, dotProduct_comm]; exact hv
  obtain ⟨U, hU, hinv⟩ := procedure n (proj v) hst hB n le_rfl
  have h1 : star (U : Op n) * (U : Op n) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  set w := (U : Op n) *ᵥ v with hw_def
  have hφ : (U : Op n) * proj v * star (U : Op n) = proj w := by
    unfold proj
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hw_def, Matrix.star_mulVec,
      Matrix.star_eq_conjTranspose]
  have hw : IsUnitVec w := by
    unfold IsUnitVec
    rw [hw_def, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.star_eq_conjTranspose, h1, Matrix.one_mulVec]
    exact hv
  have hz : ∀ i : Fin n, (Zs n i * proj w).trace.re = 1 := by
    intro i
    rw [← Gm_pair_Zs, ← hφ]
    have := hinv ⟨2 * i.val, by omega⟩ (by simp) (by simp only; omega) ⟨2 * i.val + 1, by omega⟩
    rw [this]; simp
  have hw0 := vac_of_Zs n w hw hz
  have hpw : proj w = proj (vac n) := by
    ext x y
    simp only [proj, Matrix.vecMulVec_apply, vac, Pi.star_apply]
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · subst hx; subst hy
        simp only [if_true, star_one, mul_one]
        have : ∑ z, star (w z) * w z = 1 := hw
        rw [Finset.sum_eq_single 0] at this
        · rw [mul_comm]; exact this
        · intro z _ hz; rw [hw0 z hz]; simp
        · simp
      · rw [hw0 y hy]; simp [hy]
    · rw [hw0 x hx]; simp [hx]
  refine ⟨U⁻¹, (gaussUnitaries n).inv_mem hU, ?_⟩
  have e2 : ((U⁻¹ : unitaryGroup (Qubits n) ℂ) : Op n) = star (U : Op n) := rfl
  rw [e2, star_star, ← hpw, ← hφ]
  calc proj v = (star (U : Op n) * (U : Op n)) * proj v * (star (U : Op n) * (U : Op n)) := by
        rw [h1]; simp
    _ = _ := by simp only [mul_assoc]

/-! ## Theorem 14 -/

theorem genB_coeff_one (n : ℕ) (hn : 1 ≤ n) (A : Op n) :
    (genB n A).coeff 1 = sectorPurity n 1 A := by
  unfold genB
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  rw [if_pos (Finset.mem_range.mpr (by omega))]

theorem coeffs_vanish (n : ℕ) (c : ℕ → ℝ)
    (hS : ∀ p, 1 ≤ p → p ≤ n / 4 →
      ∑ j ∈ Finset.Icc p (n / 4), (4 : ℝ) ^ (n - 3 * j) * ((2 * j).choose (j - p) : ℝ) * c j = 0) :
    ∀ j, 1 ≤ j → j ≤ n / 4 → c j = 0 := by
  have key : ∀ t : ℕ, ∀ j, 1 ≤ j → j ≤ n / 4 → n / 4 - j = t → c j = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro j hj1 hjn ht
      have hsum := hS j hj1 hjn
      rw [Finset.sum_eq_single j] at hsum
      · have h4 : (4 : ℝ) ^ (n - 3 * j) ≠ 0 := pow_ne_zero _ (by norm_num)
        simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one] at hsum
        exact (mul_eq_zero.mp hsum).resolve_left h4
      · intro j' hj' hne
        have hj'' := Finset.mem_Icc.mp hj'
        have hlt : j < j' := lt_of_le_of_ne hj''.1 (Ne.symm hne)
        rw [ih (n / 4 - j') (by omega) j' (by omega) hj''.2 rfl]; ring
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hjn⟩) h
  exact fun j hj1 hjn => key (n / 4 - j) j hj1 hjn rfl

theorem B1_of_central (n : ℕ) (hn : 4 ≤ n) (ψ : Op n) (hψ : IsFixedParityPure n ψ)
    (hS : ∀ p, 1 ≤ p → p ≤ n / 4 → sFun n (n - 4 * p) ψ = 0) :
    sectorPurity n 1 ψ = n := by
  obtain ⟨c, hc0, hc⟩ := lemma_12 n hn ψ hψ
  have hS' : ∀ p, 1 ≤ p → p ≤ n / 4 →
      ∑ j ∈ Finset.Icc p (n / 4), (4 : ℝ) ^ (n - 3 * j) * ((2 * j).choose (j - p) : ℝ) * c j = 0 := by
    intro p h1 h2
    have h := lemma_15 n hn ψ hψ c hc0 hc p h1 h2
    rw [hS p h1 h2] at h
    have hne : ((-1 : ℝ) ^ p) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp h.symm).resolve_left hne
  have hcz := coeffs_vanish n c hS'
  have hgen : genB n ψ = (1 + Polynomial.X) ^ n := by
    rw [hc, Finset.sum_eq_single 0]
    · simp [hc0]
    · intro j hj hj0
      rw [hcz j (by omega) (by have := Finset.mem_range.mp hj; omega)]
      simp
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have h1 := genB_coeff_one n (by omega) ψ
  rw [hgen, Polynomial.coeff_one_add_X_pow, Nat.choose_one_right] at h1
  exact h1.symm

theorem theorem_14_main (n : ℕ) (hn : 4 ≤ n) (ψ : Op n) (hψ : IsFixedParityPure n ψ) :
    0 ≤ sectorPurity n (n / 2) ψ - (n.choose (n / 2) : ℝ) ∧
    (sectorPurity n (n / 2) ψ - (n.choose (n / 2) : ℝ) = 0 ↔ ψ ∈ gaussPure n) := by
  have h16 := lemma_16 n hn ψ hψ
  have hterm : ∀ p ∈ Finset.Icc 1 (n / 4), 0 ≤ (beta n p : ℝ) * sFun n (n - 4 * p) ψ := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hp
    have hb : (0 : ℝ) < beta n p := by exact_mod_cast lemma_13 n p h1 h2
    exact mul_nonneg hb.le (lemma_14 n hn ψ hψ (n - 4 * p) (by omega))
  refine ⟨by rw [h16]; exact Finset.sum_nonneg hterm, ⟨fun h0 => ?_, fun hG => ?_⟩⟩
  · rw [h16] at h0
    have hS : ∀ p, 1 ≤ p → p ≤ n / 4 → sFun n (n - 4 * p) ψ = 0 := by
      intro p h1 h2
      have h := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp h0 p (Finset.mem_Icc.mpr ⟨h1, h2⟩)
      have hb : (0 : ℝ) < beta n p := by exact_mod_cast lemma_13 n p h1 h2
      exact (mul_eq_zero.mp h).resolve_left hb.ne'
    exact gauss_of_B1 n ψ hψ.1 (B1_of_central n hn ψ hψ hS)
  · rw [sectorPurity_gaussPure n (n / 2) ψ hG]; ring


/-! ## The second moment for an arbitrary Hermitian seed -/

/-- The full degree-`k` sector sum `Σ_{|S|=k} (Re Tr(γ̂_S X))²`. -/
def secSum (n k : ℕ) (X : Op n) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k, ((majHerm n S * X).trace.re) ^ 2

theorem herm_complete (n : ℕ) (X : Op n) :
    X = ((2 : ℂ) ^ n)⁻¹ • ∑ S : Finset (Fin (2 * n)), ((majHerm n S * X).trace) • majHerm n S := by
  conv_lhs => rw [majProd_complete n X]
  congr 1
  refine Finset.sum_congr rfl (fun S _ => ?_)
  have h : ((-Complex.I) ^ (S.card * (S.card - 1) / 2)) * ((-Complex.I) ^ (S.card * (S.card - 1) / 2)) =
      (-1) ^ (S.card * (S.card - 1) / 2) := by
    rw [← mul_pow]; congr 1; simp
  rw [majHerm_eq, majProd_H, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, smul_mul_assoc,
    Matrix.trace_smul, smul_eq_mul, smul_smul]
  congr 1
  rw [mul_right_comm, h]

theorem tr_herm_im (n : ℕ) (S : Finset (Fin (2 * n))) (X : Op n) (hX : Xᴴ = X) :
    (majHerm n S * X).trace.im = 0 := by
  have h : star (majHerm n S * X).trace = (majHerm n S * X).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX, majHerm_herm,
      Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp h

theorem wexp_expand (n : ℕ) (O ρ : Op n) (hO : Oᴴ = O) (U : unitaryGroup (Qubits n) ℂ) :
    wexp O U ρ = ((2 : ℝ) ^ n)⁻¹ *
      ∑ S : Finset (Fin (2 * n)), (majHerm n S * O).trace.re * xs n S ρ U := by
  have hO' := herm_complete n O
  have e : (star (U : Op n) * O * (U : Op n) * ρ).trace =
      ((2 : ℂ) ^ n)⁻¹ * ∑ S : Finset (Fin (2 * n)),
        (majHerm n S * O).trace * (star (U : Op n) * majHerm n S * (U : Op n) * ρ).trace := by
    calc (star (U : Op n) * O * (U : Op n) * ρ).trace
        = (star (U : Op n) * (((2 : ℂ) ^ n)⁻¹ • ∑ S : Finset (Fin (2 * n)),
            ((majHerm n S * O).trace) • majHerm n S) * (U : Op n) * ρ).trace := by
          rw [← hO']
      _ = _ := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
            Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
          congr 1
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hc : ((2 : ℂ) ^ n)⁻¹ = ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  unfold wexp
  rw [e, hc, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [Complex.mul_re, tr_herm_im n S O hO, zero_mul, sub_zero]
  rfl

theorem int_xs_cross (n : ℕ) (ρ : Op n) (S T : Finset (Fin (2 * n))) (h : S ≠ T) :
    ∫ U, xs n S ρ U * xs n T ρ U ∂(haarProb (gaussUnitaries n)) = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, ¬ (a ∈ S ↔ a ∈ T) := by
    by_contra hc; push Not at hc; exact h (Finset.ext hc)
  have h1 := haarProb_integral_mul_left (gaussUnitaries n) (flipU n a) (flipU_mem n a)
    (fun U => xs n S ρ U * xs n T ρ U) ((xs_cont n S ρ).mul (xs_cont n T ρ))
  simp only [xs_flip] at h1
  have hsign : (if a ∈ S then (-1 : ℝ) else 1) * (if a ∈ T then -1 else 1) = -1 := by
    by_cases hS : a ∈ S <;> by_cases hT : a ∈ T <;> simp_all
  have e : ∀ U, (if a ∈ S then (-1 : ℝ) else 1) * xs n S ρ U *
      ((if a ∈ T then -1 else 1) * xs n T ρ U) = -(xs n S ρ U * xs n T ρ U) := by
    intro U
    rw [show (if a ∈ S then (-1 : ℝ) else 1) * xs n S ρ U * ((if a ∈ T then -1 else 1) * xs n T ρ U)
      = ((if a ∈ S then (-1 : ℝ) else 1) * (if a ∈ T then -1 else 1)) * (xs n S ρ U * xs n T ρ U) by
        ring, hsign]
    ring
  simp only [e, integral_neg] at h1
  linarith

theorem int_sq_sum (n : ℕ) (ρ : Op n) (a : Finset (Fin (2 * n)) → ℝ) :
    ∫ U, (∑ S : Finset (Fin (2 * n)), a S * xs n S ρ U) ^ 2 ∂(haarProb (gaussUnitaries n)) =
      ∑ S : Finset (Fin (2 * n)), a S ^ 2 * ∫ U, (xs n S ρ U) ^ 2 ∂(haarProb (gaussUnitaries n)) := by
  haveI := haarProb_isProb (gaussUnitaries n)
  have hint : ∀ S T : Finset (Fin (2 * n)),
      Integrable (fun U => a S * a T * (xs n S ρ U * xs n T ρ U)) (haarProb (gaussUnitaries n)) := by
    intro S T
    exact (continuous_const.mul ((xs_cont n S ρ).mul (xs_cont n T ρ))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e : ∀ U, (∑ S : Finset (Fin (2 * n)), a S * xs n S ρ U) ^ 2 =
      ∑ S : Finset (Fin (2 * n)), ∑ T : Finset (Fin (2 * n)),
        a S * a T * (xs n S ρ U * xs n T ρ U) := by
    intro U
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun T _ => by ring))
  simp only [e]
  rw [integral_finset_sum _ (fun S _ => integrable_finset_sum _ (fun T _ => hint S T))]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [integral_finset_sum _ (fun T _ => hint S T)]
  rw [Finset.sum_eq_single S]
  · rw [integral_const_mul]
    congr 1
    · ring
    · congr 1; funext U; ring
  · intro T _ hT
    rw [integral_const_mul, int_xs_cross n ρ S T (Ne.symm hT), mul_zero]
  · simp

theorem sum_by_card (n : ℕ) (f : Finset (Fin (2 * n)) → ℝ) :
    ∑ S : Finset (Fin (2 * n)), f S =
      ∑ k ∈ Finset.range (2 * n + 1),
        ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k, f S := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (2 * n + 1))
    (g := Finset.card) (fun S _ => by
      have := Finset.card_le_univ S; rw [Fintype.card_fin] at this
      exact Finset.mem_range.mpr (by omega))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.univ_filter_card_eq]

theorem weMoment_two (n : ℕ) (O ρ : Op n) (hO : Oᴴ = O) (hρ : ρᴴ = ρ) :
    weMoment O (gaussUnitaries n) 2 ρ = ((2 : ℝ) ^ n)⁻¹ ^ 2 *
      ∑ k ∈ Finset.range (2 * n + 1), secSum n k O * secSum n k ρ / ((2 * n).choose k : ℝ) := by
  unfold weMoment
  simp only [wexp_expand n O ρ hO, mul_pow]
  rw [integral_const_mul, int_sq_sum]
  congr 1
  rw [sum_by_card]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hC : ((2 * n).choose k : ℝ) ≠ 0 ∨ ((2 * n).choose k : ℝ) = 0 := by tauto
  unfold secSum
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hc : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have h := int_xs_sq_formula n S ρ hρ
  rw [hc] at h
  rcases eq_or_ne ((2 * n).choose k : ℝ) 0 with h0 | h0
  · have : (0 : ℝ) < ((2 * n).choose k : ℝ) := by
      have hk : k ≤ 2 * n := by
        have := Finset.card_le_univ S; rw [hc, Fintype.card_fin] at this; exact this
      exact_mod_cast Nat.choose_pos hk
    linarith
  · have h' : ∫ U, (xs n S ρ U) ^ 2 ∂(haarProb (gaussUnitaries n)) =
        (∑ T ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k, ((majHerm n T * ρ).trace.re) ^ 2) /
          ((2 * n).choose k : ℝ) := by
      rw [eq_div_iff h0, mul_comm]; exact_mod_cast h
    rw [h']; ring

/-! ## Sector data of the seed `P_n`, `4 ≤ n ≤ 7` -/

theorem corrMat_eq (n : ℕ) (ψ : Op n) (hψ : ψ.trace = 1) (j k : Fin (2 * n)) :
    corrMat n ψ j k = Gm n ψ j k := by
  by_cases h : j = k
  · subst h
    rw [Gm_diag n ψ hψ]
    unfold corrMat
    simp
  · have hanti := maj_anti n j k h
    unfold corrMat Gm
    have e : (majorana n j * majorana n k - majorana n k * majorana n j) * ψ =
        (2 : ℂ) • (majorana n j * majorana n k * ψ) := by
      have : majorana n k * majorana n j = -(majorana n j * majorana n k) := by rw [hanti]; simp
      rw [this, sub_neg_eq_add, ← two_smul ℂ, smul_mul_assoc]
    rw [e, Matrix.trace_smul, smul_eq_mul]
    congr 1; ring

theorem faf_eq (n : ℕ) (ψ : Op n) (hψ : ψ.trace = 1) : faf n ψ = n - sectorPurity n 1 ψ := by
  unfold faf
  have h : ((corrMat n ψ)ᵀ * corrMat n ψ).trace = ∑ j, ∑ k, (Gm n ψ j k) ^ 2 := by
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, corrMat_eq n ψ hψ]
    rw [Finset.sum_comm]
    simp [sq]
  rw [h, sum_Gm_sq n ψ hψ]; ring

/-- the string `1^g 0^{n-g}`. -/
def uvec (n g : ℕ) : Qubits n := fun i => if i.val < g then 1 else 0

/-- `c(|0^n⟩ + |1^g0^{n-g}⟩)`. -/
def wv (n g : ℕ) (c : ℂ) : Qubits n → ℂ :=
  fun x => (if x = 0 then c else 0) + (if x = uvec n g then c else 0)

theorem uvec_ne (n g : ℕ) (hg : 0 < g) (hgn : g ≤ n) : (0 : Qubits n) ≠ uvec n g := by
  intro h
  have := congrFun h ⟨0, by omega⟩
  simp [uvec, hg] at this

theorem expect_wv (n g : ℕ) (hg : 0 < g) (hgn : g ≤ n) (c : ℂ) (M : Op n) :
    (M * proj (wv n g c)).trace = star c * c *
      (M 0 0 + M 0 (uvec n g) + M (uvec n g) 0 + M (uvec n g) (uvec n g)) := by
  rw [tr_proj]
  have hu := uvec_ne n g hg hgn
  have hMv : ∀ x, (M *ᵥ wv n g c) x = M x 0 * c + M x (uvec n g) * c := by
    intro x
    simp only [Matrix.mulVec, dotProduct, wv, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hs : ∀ (x : Qubits n), star (wv n g c x) =
      (if x = 0 then star c else 0) + (if x = uvec n g then star c else 0) := by
    intro x; simp only [wv, star_add]; split_ifs <;> simp
  simp only [dotProduct, hMv, Pi.star_apply, hs, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem trace_proj_wv (n g : ℕ) (hg : 0 < g) (hgn : g ≤ n) (c : ℂ) (hc : star c * c = 1 / 2) :
    (proj (wv n g c)).trace = 1 := by
  have h := expect_wv n g hg hgn c 1
  rw [one_mul] at h
  rw [h, hc]
  have hu := uvec_ne n g hg hgn
  simp [Matrix.one_apply, hu, Ne.symm hu]
  norm_num

theorem majmaj_apply (n : ℕ) (j k : Fin (2 * n)) (x y : Qubits n) :
    (majorana n j * majorana n k) x y = ∏ s, (mjSite n j s * mjSite n k s) (x s) (y s) := by
  rw [majorana_eq, majorana_eq, ps_mul]; rfl

theorem site_AU (n : ℕ) (j k : Fin (2 * n)) (s : Fin n) (hj : j.val / 2 = s.val)
    (hk : ¬ k.val / 2 = s.val) : AU (mjSite n j s * mjSite n k s) :=
  AU_mul_DU ((mjSite_class n j s).1 hj) ((mjSite_class n k s).2 hk)

theorem site_DU (n : ℕ) (j k : Fin (2 * n)) (s : Fin n) (hj : ¬ j.val / 2 = s.val)
    (hk : ¬ k.val / 2 = s.val) : DU (mjSite n j s * mjSite n k s) :=
  DU_mul_DU ((mjSite_class n j s).2 hj) ((mjSite_class n k s).2 hk)

theorem majmaj_zero_entries (n g : ℕ) (hg : 3 ≤ g) (hgn : g ≤ n) (j k : Fin (2 * n))
    (hjk : j.val / 2 ≠ k.val / 2) :
    (majorana n j * majorana n k) 0 0 = 0 ∧
    (majorana n j * majorana n k) 0 (uvec n g) = 0 ∧
    (majorana n j * majorana n k) (uvec n g) 0 = 0 ∧
    (majorana n j * majorana n k) (uvec n g) (uvec n g) = 0 := by
  set a : Fin n := ⟨j.val / 2, by have := j.2; omega⟩
  have hA := site_AU n j k a rfl (by simp only [a]; omega)
  obtain ⟨s, hs1, hs2, hs3⟩ : ∃ s : Fin n, s.val < 3 ∧ ¬ j.val / 2 = s.val ∧ ¬ k.val / 2 = s.val := by
    by_cases h0 : j.val / 2 ≠ 0 ∧ k.val / 2 ≠ 0
    · exact ⟨⟨0, by omega⟩, by simp, by simp; omega, by simp; omega⟩
    · by_cases h1 : j.val / 2 ≠ 1 ∧ k.val / 2 ≠ 1
      · exact ⟨⟨1, by omega⟩, by simp, by simp; omega, by simp; omega⟩
      · exact ⟨⟨2, by omega⟩, by simp, by simp; omega, by simp; omega⟩
  have hD := site_DU n j k s hs2 hs3
  have hus : uvec n g s = 1 := by simp [uvec]; omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [majmaj_apply]
  · exact Finset.prod_eq_zero (Finset.mem_univ a) hA.1
  · refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
    show (mjSite n j s * mjSite n k s) 0 (uvec n g s) = 0
    rw [hus]; exact hD.1
  · refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
    show (mjSite n j s * mjSite n k s) (uvec n g s) 0 = 0
    rw [hus]; exact hD.2.1
  · refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    show (mjSite n j a * mjSite n k a) (uvec n g a) (uvec n g a) = 0
    unfold uvec; split_ifs
    · exact hA.2.1
    · exact hA.1

theorem Gm_wv (n g : ℕ) (hg : 3 ≤ g) (hgn : g ≤ n) (c : ℂ) (hc : star c * c = 1 / 2)
    (j k : Fin (2 * n)) :
    (Gm n (proj (wv n g c)) j k) ^ 2 =
      if j.val / 2 = k.val / 2 ∧ j ≠ k ∧ g ≤ j.val / 2 then 1 else 0 := by
  have htr := trace_proj_wv n g (by omega) hgn c hc
  have hu := uvec_ne n g (by omega) hgn
  by_cases hjk : j.val / 2 = k.val / 2
  · by_cases hjk' : j = k
    · subst hjk'; rw [Gm_diag n _ htr]; simp
    · set i : Fin n := ⟨j.val / 2, by have := j.2; omega⟩ with hi_def
      have key : Gm n (proj (wv n g c)) ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩ =
          if g ≤ i.val then 1 else 0 := by
        rw [Gm_pair_Zs, expect_wv n g (by omega) hgn c, hc, Zs_apply, Zs_apply, Zs_apply, Zs_apply]
        simp only [if_true, hu, Ne.symm hu, if_false, Pi.zero_apply, add_zero, zero_add]
        by_cases hgi : g ≤ i.val
        · have : uvec n g i = 0 := by simp [uvec]; omega
          rw [if_pos hgi, this]; norm_num
        · have : uvec n g i = 1 := by simp [uvec]; omega
          rw [if_neg hgi, this]; norm_num
      have ha : 2 * i.val < 2 * n := by have := i.isLt; omega
      have hb : 2 * i.val + 1 < 2 * n := by have := i.isLt; omega
      have key' : ∀ p q : Fin (2 * n), p.val = 2 * i.val → q.val = 2 * i.val + 1 →
          Gm n (proj (wv n g c)) p q = if g ≤ i.val then 1 else 0 := by
        intro p q hp hq
        have ep : p = ⟨2 * i.val, ha⟩ := Fin.ext hp
        have eq' : q = ⟨2 * i.val + 1, hb⟩ := Fin.ext hq
        rw [ep, eq']; exact key
      have hcond : (j.val / 2 = k.val / 2 ∧ j ≠ k ∧ g ≤ j.val / 2) ↔ g ≤ i.val := by
        simp only [hi_def]; exact ⟨fun h => h.2.2, fun h => ⟨hjk, hjk', h⟩⟩
      have hjkv : j.val ≠ k.val := fun h => hjk' (Fin.ext h)
      rcases (show (j.val = 2 * i.val ∧ k.val = 2 * i.val + 1) ∨
          (j.val = 2 * i.val + 1 ∧ k.val = 2 * i.val) by simp only [hi_def]; omega) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [key' j k h1 h2]
        by_cases hgi : g ≤ i.val
        · rw [if_pos hgi, if_pos (hcond.mpr hgi)]; norm_num
        · rw [if_neg hgi, if_neg (fun h => hgi (hcond.mp h))]; norm_num
      · rw [Gm_anti n _ k j (Ne.symm hjk'), key' k j h2 h1]
        by_cases hgi : g ≤ i.val
        · rw [if_pos hgi, if_pos (hcond.mpr hgi)]; norm_num
        · rw [if_neg hgi, if_neg (fun h => hgi (hcond.mp h))]; norm_num
  · obtain ⟨h1, h2, h3, h4⟩ := majmaj_zero_entries n g hg hgn j k hjk
    have : Gm n (proj (wv n g c)) j k = 0 := by
      unfold Gm; rw [expect_wv n g (by omega) hgn c, h1, h2, h3, h4]; simp
    rw [this, if_neg (fun h => hjk h.1)]; norm_num

theorem partner_card (n : ℕ) (j : Fin (2 * n)) :
    (Finset.univ.filter (fun k : Fin (2 * n) => j.val / 2 = k.val / 2 ∧ j ≠ k)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨⟨if j.val % 2 = 0 then j.val + 1 else j.val - 1, by have := j.2; split_ifs <;> omega⟩, ?_⟩
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, ne_eq]
  split_ifs <;> omega

theorem B1_wv (n g : ℕ) (hg : 3 ≤ g) (hgn : g ≤ n) (c : ℂ) (hc : star c * c = 1 / 2) :
    sectorPurity n 1 (proj (wv n g c)) = (n : ℝ) - g := by
  have h := sum_Gm_sq n (proj (wv n g c)) (trace_proj_wv n g (by omega) hgn c hc)
  simp only [Gm_wv n g hg hgn c hc] at h
  have hinner : ∀ j : Fin (2 * n), ∑ k : Fin (2 * n),
      (if j.val / 2 = k.val / 2 ∧ j ≠ k ∧ g ≤ j.val / 2 then (1 : ℝ) else 0) =
      if g ≤ j.val / 2 then 1 else 0 := by
    intro j
    by_cases hj : g ≤ j.val / 2
    · rw [if_pos hj]
      have : ∀ k : Fin (2 * n), (if j.val / 2 = k.val / 2 ∧ j ≠ k ∧ g ≤ j.val / 2 then (1 : ℝ) else 0) =
          if (j.val / 2 = k.val / 2 ∧ j ≠ k) then 1 else 0 := by
        intro k; simp only [hj, and_true]
      simp only [this]
      rw [Finset.sum_boole, partner_card]; norm_num
    · rw [if_neg hj]
      exact Finset.sum_eq_zero (fun k _ => by rw [if_neg (fun h => hj h.2.2)])
  simp only [hinner] at h
  rw [Finset.sum_boole] at h
  have hcard : (Finset.univ.filter (fun j : Fin (2 * n) => g ≤ j.val / 2)).card = 2 * n - 2 * g := by
    have e : Finset.univ.filter (fun j : Fin (2 * n) => g ≤ j.val / 2) =
        (Finset.univ.filter (fun j : Fin (2 * n) => j.val < 2 * g))ᶜ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]; omega
    rw [e, Finset.card_compl, Fin.card_filter_val_lt, Fintype.card_fin]; omega
  rw [hcard] at h
  have : ((2 * n - 2 * g : ℕ) : ℝ) = 2 * ((n : ℝ) - g) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [this] at h
  linarith

theorem parity_apply (n : ℕ) (x y : Qubits n) :
    parity n x y = if x = y then ∏ k, (if x k = 0 then (1 : ℂ) else -1) else 0 := by
  unfold parity pauliString
  by_cases hxy : x = y
  · subst hxy; rw [if_pos rfl]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    simp [pauliZ]
  · rw [if_neg hxy]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
      by_contra hc; push Not at hc; exact hxy (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [pauliZ, hk])

theorem parity_wv (n g : ℕ) (hg : 0 < g) (hgn : g ≤ n) (hge : Even g) (c : ℂ) :
    parity n *ᵥ wv n g c = wv n g c := by
  have hu := uvec_ne n g hg hgn
  have hpu : ∏ k : Fin n, (if uvec n g k = 0 then (1 : ℂ) else -1) = 1 := by
    have e : ∀ k : Fin n, (if uvec n g k = 0 then (1 : ℂ) else -1) =
        if k.val < g then -1 else 1 := by
      intro k; simp only [uvec]; split_ifs <;> simp_all
    simp only [e]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      Fin.card_filter_val_lt, min_eq_right hgn]
    exact hge.neg_one_pow
  ext x
  simp only [Matrix.mulVec, dotProduct, parity_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  by_cases h0 : x = 0
  · subst h0; simp
  · by_cases h1 : x = uvec n g
    · subst h1; rw [hpu, one_mul]
    · simp [wv, h0, h1]

theorem proj_wv_comm (n g : ℕ) (hg : 0 < g) (hgn : g ≤ n) (hge : Even g) (c : ℂ) :
    proj (wv n g c) * parity n = parity n * proj (wv n g c) := by
  have h1 : parity n * proj (wv n g c) = proj (wv n g c) := by
    unfold proj
    rw [Matrix.mul_vecMulVec, parity_wv n g hg hgn hge]
  have h2 : proj (wv n g c) * parity n = proj (wv n g c) := by
    have := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_mul, parity_herm] at this
    have hh : (proj (wv n g c))ᴴ = proj (wv n g c) :=
      (Matrix.posSemidef_vecMulVec_self_star (wv n g c)).isHermitian
    rwa [hh] at this
  rw [h1, h2]

theorem wv_fixed (n g : ℕ) (hg : 0 < g) (hgn : g ≤ n) (hge : Even g) (c : ℂ)
    (hc : star c * c = 1 / 2) : IsFixedParityPure n (proj (wv n g c)) := by
  refine ⟨⟨wv n g c, ?_, rfl⟩, proj_wv_comm n g hg hgn hge c⟩
  have h := trace_proj_wv n g hg hgn c hc
  unfold proj at h
  rw [Matrix.trace_vecMulVec, dotProduct_comm] at h
  exact h

/-! ## Explicit second moments for `P_n`, `4 ≤ n ≤ 7` -/

theorem sum_odd_vanish (f : ℕ → ℝ) (hf : ∀ ℓ, f (2 * ℓ + 1) = 0) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1), f k = ∑ ℓ ∈ Finset.range (n + 1), f (2 * ℓ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, hf m, Finset.sum_range_succ (n := m + 1),
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
    ring

theorem secSum_odd (n ℓ : ℕ) (ψ : Op n) (hψ : ψ * parity n = parity n * ψ) :
    secSum n (2 * ℓ + 1) ψ = 0 := by
  unfold secSum
  apply Finset.sum_eq_zero
  intro S hS
  rw [odd_trace_zero n S (by rw [(Finset.mem_powersetCard.mp hS).2]; exact odd_two_mul_add_one ℓ)
    ψ hψ]
  simp

theorem weMoment_even (n : ℕ) (O ψ : Op n) (hO : Oᴴ = O) (hψH : ψᴴ = ψ)
    (hψ : ψ * parity n = parity n * ψ) :
    weMoment O (gaussUnitaries n) 2 ψ = ((2 : ℝ) ^ n)⁻¹ ^ 2 *
      ∑ ℓ ∈ Finset.range (n + 1),
        sectorPurity n ℓ O * sectorPurity n ℓ ψ / ((2 * n).choose (2 * ℓ) : ℝ) := by
  rw [weMoment_two n O ψ hO hψH]
  congr 1
  rw [sum_odd_vanish (fun k => secSum n k O * secSum n k ψ / ((2 * n).choose k : ℝ))
    (fun ℓ => by simp only [secSum_odd n ℓ ψ hψ, mul_zero, zero_div]) n]
  rfl

/-- `D_n = (1+z)^{n-4} z (1-z)^2`. -/
noncomputable def Dpoly (n : ℕ) : Polynomial ℝ :=
  (1 + Polynomial.X) ^ (n - 4) * (Polynomial.X * (1 - Polynomial.X) ^ 2)

theorem genB_coeff (n : ℕ) (A : Op n) (ℓ : ℕ) (hℓ : ℓ ≤ n) :
    (genB n A).coeff ℓ = sectorPurity n ℓ A := by
  unfold genB
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]

theorem Dpoly_coeff_one (n : ℕ) : (Dpoly n).coeff 1 = 1 := by
  unfold Dpoly
  rw [show ((1 + Polynomial.X) ^ (n - 4) * (Polynomial.X * (1 - Polynomial.X) ^ 2) : Polynomial ℝ) =
      Polynomial.X * ((1 + Polynomial.X) ^ (n - 4) * (1 - Polynomial.X) ^ 2) by ring]
  rw [Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
  simp

theorem coeff_formula (n : ℕ) (h4 : 4 ≤ n) (h7 : n ≤ 7) (A : Op n) (hA : IsFixedParityPure n A)
    (ℓ : ℕ) (hℓ : ℓ ≤ n) :
    sectorPurity n ℓ A = (n.choose ℓ : ℝ) + (sectorPurity n 1 A - n) * (Dpoly n).coeff ℓ := by
  obtain ⟨c, hc0, hc⟩ := lemma_12 n h4 A hA
  have hn4 : n / 4 = 1 := by omega
  have hgen : genB n A = (1 + Polynomial.X) ^ n + Polynomial.C (c 1) * Dpoly n := by
    rw [hc, hn4]
    simp [Finset.sum_range_succ, hc0, Dpoly, mul_assoc]
  have hB : ∀ m, m ≤ n → sectorPurity n m A = (n.choose m : ℝ) + c 1 * (Dpoly n).coeff m := by
    intro m hm
    rw [← genB_coeff n A m hm, hgen, Polynomial.coeff_add, Polynomial.coeff_one_add_X_pow,
      Polynomial.coeff_C_mul]
  have h1 := hB 1 (by omega)
  rw [Dpoly_coeff_one, Nat.choose_one_right, mul_one] at h1
  rw [hB ℓ hℓ, h1]
  ring

/-- the seed `P_n`, `4 ≤ n ≤ 7`, as a two-term GHZ-like vector. -/
theorem seedVec_eq (n : ℕ) (h4 : 4 ≤ n) (h7 : n ≤ 7) :
    seedVec n = wv n (if n % 4 < 2 then 4 else 6) (((Real.sqrt 2)⁻¹ : ℂ) ^ (n / 4)) := by
  set g := if n % 4 < 2 then 4 else 6 with hg
  have hgn : g ≤ n := by simp only [hg]; split_ifs <;> omega
  have hg4 : 4 ≤ g := by simp only [hg]; split_ifs <;> omega
  have hblock : ∀ i : Fin n, seedBlock n i = if i.val < g then some 0 else none := by
    intro i
    have := i.isLt
    simp only [seedBlock, hg]
    split_ifs <;> first | rfl | omega
  have hb2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
  have hu := uvec_ne n g (by omega) hgn
  funext x
  have hcond : ((∀ i : Fin n, seedBlock n i = none → x i = 0) ∧
      (∀ i j : Fin n, seedBlock n i = seedBlock n j → seedBlock n i ≠ none → x i = x j)) ↔
      (x = 0 ∨ x = uvec n g) := by
    simp only [hblock]
    constructor
    · rintro ⟨h1, h2⟩
      have hx0 : ∀ i : Fin n, i.val < g → x i = x ⟨0, by omega⟩ := by
        intro i hi
        exact h2 i ⟨0, by omega⟩ (by simp [hi]; omega) (by simp [hi])
      have hxg : ∀ i : Fin n, ¬ i.val < g → x i = 0 := by
        intro i hi; exact h1 i (by simp [hi])
      rcases hb2 (x ⟨0, by omega⟩) with hb | hb
      · left; funext i
        by_cases hi : i.val < g
        · rw [hx0 i hi, hb]; rfl
        · rw [hxg i hi]; rfl
      · right; funext i
        by_cases hi : i.val < g
        · rw [hx0 i hi, hb]; simp [uvec, hi]
        · rw [hxg i hi]; simp [uvec, hi]
    · rintro (rfl | rfl)
      · exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
      · refine ⟨fun i hi => ?_, fun i j hij hne => ?_⟩
        · have : ¬ i.val < g := by intro h; simp [h] at hi
          simp [uvec, this]
        · have hi : i.val < g := by by_contra h; simp [h] at hne
          have hj : j.val < g := by by_contra h; simp [hi, h] at hij
          simp [uvec, hi, hj]
  unfold seedVec wv
  by_cases h0 : x = 0
  · rw [if_pos (hcond.mpr (Or.inl h0)), if_pos h0, if_neg (by rw [h0]; exact hu)]; ring
  · by_cases h1 : x = uvec n g
    · rw [if_pos (hcond.mpr (Or.inr h1)), if_neg h0, if_pos h1]; ring
    · rw [if_neg (fun h => (hcond.mp h).elim h0 h1), if_neg h0, if_neg h1]; ring

theorem seed_const (n : ℕ) (h4 : 4 ≤ n) (h7 : n ≤ 7) :
    star (((Real.sqrt 2)⁻¹ : ℂ) ^ (n / 4)) * (((Real.sqrt 2)⁻¹ : ℂ) ^ (n / 4)) = 1 / 2 := by
  have hn4 : n / 4 = 1 := by omega
  rw [hn4, pow_one, Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem seedProj_eq (n : ℕ) (h4 : 4 ≤ n) (h7 : n ≤ 7) :
    seedProj n = proj (wv n (if n % 4 < 2 then 4 else 6) (((Real.sqrt 2)⁻¹ : ℂ) ^ (n / 4))) := by
  unfold seedProj; rw [seedVec_eq n h4 h7]

theorem seedProj_fixed (n : ℕ) (h4 : 4 ≤ n) (h7 : n ≤ 7) : IsFixedParityPure n (seedProj n) := by
  rw [seedProj_eq n h4 h7]
  have hg : (if n % 4 < 2 then 4 else 6) ≤ n := by split_ifs <;> omega
  have hge : Even (if n % 4 < 2 then 4 else 6) := by split_ifs <;> decide
  exact wv_fixed n _ (by split_ifs <;> omega) hg hge _ (seed_const n h4 h7)

theorem seedProj_B1 (n : ℕ) (h4 : 4 ≤ n) (h7 : n ≤ 7) :
    sectorPurity n 1 (seedProj n) = (n : ℝ) - (if n % 4 < 2 then 4 else 6 : ℕ) := by
  rw [seedProj_eq n h4 h7]
  exact B1_wv n _ (by split_ifs <;> omega) (by split_ifs <;> omega) _ (seed_const n h4 h7)

theorem seedProj_herm (n : ℕ) : (seedProj n)ᴴ = seedProj n :=
  (Matrix.posSemidef_vecMulVec_self_star (seedVec n)).isHermitian

theorem cor4_formula (n : ℕ) (h4 : 4 ≤ n) (h7 : n ≤ 7) (ψ : Op n) (hψ : IsFixedParityPure n ψ)
    (hst : IsState ψ) :
    weMoment (seedProj n) (gaussUnitaries n) 2 ψ = ((2 : ℝ) ^ n)⁻¹ ^ 2 *
      ∑ ℓ ∈ Finset.range (n + 1),
        ((n.choose ℓ : ℝ) - ((if n % 4 < 2 then 4 else 6 : ℕ) : ℝ) * (Dpoly n).coeff ℓ) *
        ((n.choose ℓ : ℝ) + (sectorPurity n 1 ψ - n) * (Dpoly n).coeff ℓ) /
          ((2 * n).choose (2 * ℓ) : ℝ) := by
  rw [weMoment_even n _ ψ (seedProj_herm n) hst.1.isHermitian hψ.2]
  congr 1
  refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
  have hℓn : ℓ ≤ n := by have := Finset.mem_range.mp hℓ; omega
  rw [coeff_formula n h4 h7 (seedProj n) (seedProj_fixed n h4 h7) ℓ hℓn, seedProj_B1 n h4 h7,
    coeff_formula n h4 h7 ψ hψ ℓ hℓn]
  ring

theorem cor4_n4 (ψ : Op 4) (hψ : IsPureState ψ) (hF : ψ ∈ physStates 4) :
    weMoment (seedProj 4) (gaussUnitaries 4) 2 ψ = (8 + faf 4 ψ) / 640 := by
  rw [cor4_formula 4 le_rfl (by norm_num) ψ ⟨hψ, hF.2⟩ hF.1, faf_eq 4 ψ hF.1.2]
  have hD : Dpoly 4 = Polynomial.X - 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    unfold Dpoly; norm_num; ring
  simp only [hD, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow, Nat.choose]
  ring

theorem cor4_n5 (ψ : Op 5) (hψ : IsPureState ψ) (hF : ψ ∈ physStates 5) :
    weMoment (seedProj 5) (gaussUnitaries 5) 2 ψ = (40 + faf 5 ψ) / 11520 := by
  rw [cor4_formula 5 (by norm_num) (by norm_num) ψ ⟨hψ, hF.2⟩ hF.1, faf_eq 5 ψ hF.1.2]
  have hD : Dpoly 5 = Polynomial.X - Polynomial.X ^ 2 - Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    unfold Dpoly; norm_num; ring
  simp only [hD, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow, Nat.choose]
  ring

theorem cor4_n6 (ψ : Op 6) (hψ : IsPureState ψ) (hF : ψ ∈ physStates 6) :
    weMoment (seedProj 6) (gaussUnitaries 6) 2 ψ = (52 + faf 6 ψ) / 59136 := by
  rw [cor4_formula 6 (by norm_num) (by norm_num) ψ ⟨hψ, hF.2⟩ hF.1, faf_eq 6 ψ hF.1.2]
  have hD : Dpoly 6 = Polynomial.X - 2 * Polynomial.X ^ 3 + Polynomial.X ^ 5 := by
    unfold Dpoly; norm_num; ring
  simp only [hD, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow, Nat.choose]
  ring

theorem cor4_n7 (ψ : Op 7) (hψ : IsPureState ψ) (hF : ψ ∈ physStates 7) :
    weMoment (seedProj 7) (gaussUnitaries 7) 2 ψ = (364 + faf 7 ψ) / 1537536 := by
  rw [cor4_formula 7 (by norm_num) le_rfl ψ ⟨hψ, hF.2⟩ hF.1, faf_eq 7 ψ hF.1.2]
  have hD : Dpoly 7 = Polynomial.X + Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 - 2 * Polynomial.X ^ 4 +
      Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
    unfold Dpoly; norm_num; ring
  simp only [hD, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow, Nat.choose]
  ring
def ZS (n : ℕ) : Set (Op n) :=
  {σ | IsState σ ∧ ∀ T : Finset (Fin (2 * n)), Odd T.card → (majHerm n T * σ).trace.re = 0}

theorem ZS_convex (n : ℕ) : Convex ℝ (ZS n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨⟨(hx.1.1.smul ha).add (hy.1.1.smul hb), ?_⟩, ?_⟩
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hx.1.2, hy.1.2]
    rw [← add_smul, hab, one_smul]
  · intro T hT
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul]
    simp [Complex.add_re, hx.2 T hT, hy.2 T hT]

theorem gaussPure_sub_ZS (n : ℕ) : gaussPure n ⊆ ZS n := by
  rintro σ ⟨U, hU, rfl⟩
  have h1 : star (U : Op n) * (U : Op n) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hpsd : (proj (vac n)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star (vac n)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have := hpsd.mul_mul_conjTranspose_same (U : Op n)
    simpa [Matrix.star_eq_conjTranspose] using this
  · rw [Matrix.trace_mul_comm, ← mul_assoc, h1, one_mul, proj_vac_trace]
  · intro T hT
    have hA := A_inv n U hU (proj (vac n)) (proj_vac_herm n) T.card
    have h0 : ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard T.card,
        ((majHerm n S * proj (vac n)).trace.re) ^ 2 = 0 := by
      refine Finset.sum_eq_zero (fun S hS => ?_)
      have hSo : Odd S.card := by rw [(Finset.mem_powersetCard.mp hS).2]; exact hT
      rw [odd_trace_zero n S hSo _ (proj_vac_comm n)]; simp
    rw [h0] at hA
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hA T
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp hz

/-! ## The convex Gaussian threshold and faithfulness -/

theorem weMoment_nonneg (n : ℕ) (O ρ : Op n) : 0 ≤ weMoment O (gaussUnitaries n) 2 ρ :=
  integral_nonneg (fun U => sq_nonneg _)

theorem secSum_nonneg (n k : ℕ) (X : Op n) : 0 ≤ secSum n k X :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem secSum_le_vac (n k : ℕ) (σ : Op n) (hσ : σ ∈ convGauss n) :
    secSum n k σ ≤ secSum n k (proj (vac n)) := by
  rcases Nat.even_or_odd k with ⟨ℓ, hℓ⟩ | ⟨ℓ, hℓ⟩
  · rw [show k = 2 * ℓ by omega]
    show sectorPurity n ℓ σ ≤ sectorPurity n ℓ (proj (vac n))
    rw [sectorPurity_vac]
    exact (sectorPurity_le_of_convGauss n ℓ σ hσ).2
  · have hZ : σ ∈ ZS n := convexHull_min (gaussPure_sub_ZS n) (ZS_convex n) hσ
    have h0 : secSum n k σ = 0 := by
      unfold secSum
      apply Finset.sum_eq_zero
      intro S hS
      rw [hZ.2 S (by rw [(Finset.mem_powersetCard.mp hS).2, hℓ]; exact odd_two_mul_add_one ℓ)]
      simp
    rw [h0]; exact secSum_nonneg n k _

theorem weMoment_le_vac (n : ℕ) (O : Op n) (hO : Oᴴ = O) (σ : Op n) (hσ : σ ∈ convGauss n) :
    weMoment O (gaussUnitaries n) 2 σ ≤ weMoment O (gaussUnitaries n) 2 (proj (vac n)) := by
  rw [weMoment_two n O σ hO (sectorPurity_le_of_convGauss n 0 σ hσ).1,
    weMoment_two n O _ hO (proj_vac_herm n)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro k _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (secSum_le_vac n k σ hσ) (secSum_nonneg n k O)

theorem threshold_vac (n : ℕ) (O : Op n) (hO : Oᴴ = O) :
    weThreshold O (gaussUnitaries n) 2 (convGauss n) =
      weNorm O (gaussUnitaries n) 2 (proj (vac n)) := by
  have hvac : proj (vac n) ∈ convGauss n :=
    subset_convexHull ℝ _ ⟨1, (gaussUnitaries n).one_mem, by simp⟩
  unfold weThreshold
  apply IsGreatest.csSup_eq
  refine ⟨⟨proj (vac n), hvac, rfl⟩, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  unfold weNorm
  exact Real.rpow_le_rpow (weMoment_nonneg n O σ) (weMoment_le_vac n O hO σ hσ) (by positivity)

theorem vac_phys (n : ℕ) : IsPureState (proj (vac n)) ∧ proj (vac n) ∈ physStates n := by
  have htr := proj_vac_trace n
  refine ⟨⟨vac n, ?_, rfl⟩, ⟨Matrix.posSemidef_vecMulVec_self_star (vac n), htr⟩, proj_vac_comm n⟩
  unfold proj at htr
  rw [Matrix.trace_vecMulVec, dotProduct_comm] at htr
  exact htr

theorem faf_vac (n : ℕ) : faf n (proj (vac n)) = 0 := by
  rw [faf_eq n _ (proj_vac_trace n), sectorPurity_vac]; simp

theorem B1_le (n : ℕ) (ψ : Op n) (hψ : IsState ψ) : sectorPurity n 1 ψ ≤ n := by
  have h := sum_Gm_sq n ψ hψ.2
  have hle : ∑ j : Fin (2 * n), ∑ k : Fin (2 * n), (Gm n ψ j k) ^ 2 ≤ ∑ j : Fin (2 * n), (1 : ℝ) :=
    Finset.sum_le_sum (fun j _ => row_bound n ψ hψ j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hle
  push_cast at hle
  linarith

theorem faf_pos_iff (n : ℕ) (ψ : Op n) (hψ : IsPureState ψ) (hF : ψ ∈ physStates n) :
    0 < faf n ψ ↔ ψ ∉ gaussPure n := by
  rw [faf_eq n ψ hF.1.2]
  have hle := B1_le n ψ hF.1
  constructor
  · intro h hG
    rw [sectorPurity_gaussPure n 1 ψ hG] at h
    simp at h
  · intro hG
    have hne : sectorPurity n 1 ψ ≠ n := fun h => hG (gauss_of_B1 n ψ hψ h)
    have := lt_of_le_of_ne hle hne
    linarith

theorem corollary_4_main :
    (∀ ψ : Op 4, IsPureState ψ → ψ ∈ physStates 4 →
      weMoment (seedProj 4) (gaussUnitaries 4) 2 ψ = (8 + faf 4 ψ) / 640) ∧
    (∀ ψ : Op 5, IsPureState ψ → ψ ∈ physStates 5 →
      weMoment (seedProj 5) (gaussUnitaries 5) 2 ψ = (40 + faf 5 ψ) / 11520) ∧
    (∀ ψ : Op 6, IsPureState ψ → ψ ∈ physStates 6 →
      weMoment (seedProj 6) (gaussUnitaries 6) 2 ψ = (52 + faf 6 ψ) / 59136) ∧
    (∀ ψ : Op 7, IsPureState ψ → ψ ∈ physStates 7 →
      weMoment (seedProj 7) (gaussUnitaries 7) 2 ψ = (364 + faf 7 ψ) / 1537536) ∧
    (∀ n : ℕ, 4 ≤ n → n ≤ 7 → ∀ ψ : Op n, IsPureState ψ → ψ ∈ physStates n →
      (weThreshold (seedProj n) (gaussUnitaries n) 2 (convGauss n) <
          weNorm (seedProj n) (gaussUnitaries n) 2 ψ ↔ ψ ∉ gaussPure n)) := by
  refine ⟨cor4_n4, cor4_n5, cor4_n6, cor4_n7, ?_⟩
  intro n h4 h7 ψ hψ hF
  obtain ⟨hvP, hvF⟩ := vac_phys n
  rw [threshold_vac n _ (seedProj_herm n)]
  unfold weNorm
  rw [Real.rpow_lt_rpow_iff (weMoment_nonneg n _ _) (weMoment_nonneg n _ _) (by positivity),
    ← faf_pos_iff n ψ hψ hF]
  have hv := faf_vac n
  interval_cases n
  · rw [cor4_n4 ψ hψ hF, cor4_n4 _ hvP hvF, hv]
    constructor <;> intro h <;> linarith
  · rw [cor4_n5 ψ hψ hF, cor4_n5 _ hvP hvF, hv]
    constructor <;> intro h <;> linarith
  · rw [cor4_n6 ψ hψ hF, cor4_n6 _ hvP hvF, hv]
    constructor <;> intro h <;> linarith
  · rw [cor4_n7 ψ hψ hF, cor4_n7 _ hvP hvF, hv]
    constructor <;> intro h <;> linarith

end WitnessExpansion

theorem solution :
    (∀ ψ : FermiCap.Gaussian.Op 4, WitnessExpansion.IsPureState ψ → ψ ∈ WitnessExpansion.physStates 4 →
      WitnessExpansion.weMoment (WitnessExpansion.seedProj 4) (WitnessExpansion.gaussUnitaries 4) 2 ψ =
        (8 + WitnessExpansion.faf 4 ψ) / 640) ∧
    (∀ ψ : FermiCap.Gaussian.Op 5, WitnessExpansion.IsPureState ψ → ψ ∈ WitnessExpansion.physStates 5 →
      WitnessExpansion.weMoment (WitnessExpansion.seedProj 5) (WitnessExpansion.gaussUnitaries 5) 2 ψ =
        (40 + WitnessExpansion.faf 5 ψ) / 11520) ∧
    (∀ ψ : FermiCap.Gaussian.Op 6, WitnessExpansion.IsPureState ψ → ψ ∈ WitnessExpansion.physStates 6 →
      WitnessExpansion.weMoment (WitnessExpansion.seedProj 6) (WitnessExpansion.gaussUnitaries 6) 2 ψ =
        (52 + WitnessExpansion.faf 6 ψ) / 59136) ∧
    (∀ ψ : FermiCap.Gaussian.Op 7, WitnessExpansion.IsPureState ψ → ψ ∈ WitnessExpansion.physStates 7 →
      WitnessExpansion.weMoment (WitnessExpansion.seedProj 7) (WitnessExpansion.gaussUnitaries 7) 2 ψ =
        (364 + WitnessExpansion.faf 7 ψ) / 1537536) ∧
    (∀ n : ℕ, 4 ≤ n → n ≤ 7 → ∀ ψ : FermiCap.Gaussian.Op n, WitnessExpansion.IsPureState ψ →
      ψ ∈ WitnessExpansion.physStates n →
      (WitnessExpansion.weThreshold (WitnessExpansion.seedProj n) (WitnessExpansion.gaussUnitaries n) 2
          (WitnessExpansion.convGauss n) <
          WitnessExpansion.weNorm (WitnessExpansion.seedProj n) (WitnessExpansion.gaussUnitaries n) 2 ψ ↔
        ψ ∉ WitnessExpansion.gaussPure n)) :=
  WitnessExpansion.corollary_4_main
