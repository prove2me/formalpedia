-- Prove2me | solution 1 for WitnessExpansion.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T13:17:32.466193+00:00
-- url     : https://prove2.me/submissions/ee7b8fe2-56a1-4e1c-affc-d6444af9788a

import Mathlib
import Definitions.hex_1d.hex_33.Def_WitnessExpansion_Fermion

set_option autoImplicit false

open Matrix
open scoped Kronecker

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


/-! ### Fierz identity in vector form -/

/-- number of odd Majorana indices in `S` -/
def oddc (n : ℕ) (S : Finset (Fin (2 * n))) : ℕ := (S.filter (fun p => p.val % 2 = 1)).card

theorem majProd_adj_entry (n : ℕ) (S : Finset (Fin (2 * n))) (b d : Qubits n) :
    (majProd n S)ᴴ b d = (-1 : ℂ) ^ oddc n S * majProd n S d b := by
  have h1 := congrFun (congrFun (majProd_H n S) b) d
  have h2 := congrFun (congrFun (majProd_T n S) b) d
  simp only [Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul] at h1 h2
  rw [h1, h2, ← mul_assoc, ← pow_add, oddc]
  congr 1
  rw [← add_assoc, ← two_mul, pow_add, pow_mul]; simp

/-- Fierz: `Σ_S (-1)^{odd(S)} γ_S[a,c] γ_S[d,b] = 2^n δ_{ad} δ_{cb}`. -/
theorem fierz_entry (n : ℕ) (a c d b : Qubits n) :
    ∑ S : Finset (Fin (2 * n)), (-1 : ℂ) ^ oddc n S * (majProd n S a c * majProd n S d b) =
      (2 : ℂ) ^ n * (if a = d ∧ c = b then 1 else 0) := by
  rw [← majProd_entry_sum n a b c d]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [majProd_adj_entry]; ring


theorem fierz_vec (n : ℕ) (p v : Qubits n → ℂ) :
    ∑ S : Finset (Fin (2 * n)), (-1 : ℂ) ^ oddc n S *
        ((star p ⬝ᵥ (majProd n S *ᵥ p)) * (star v ⬝ᵥ (majProd n S *ᵥ v))) =
      (2 : ℂ) ^ n * ((star p ⬝ᵥ star v) * (p ⬝ᵥ v)) := by
  have e1 : ∀ S : Finset (Fin (2 * n)), (-1 : ℂ) ^ oddc n S *
        ((star p ⬝ᵥ (majProd n S *ᵥ p)) * (star v ⬝ᵥ (majProd n S *ᵥ v))) =
      ∑ d, ∑ b, ∑ a, ∑ c, (star p a * p c * (star v d * v b)) *
        ((-1 : ℂ) ^ oddc n S * (majProd n S a c * majProd n S d b)) := by
    intro S
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  have swap4 : ∀ f : Finset (Fin (2 * n)) → Qubits n → Qubits n → Qubits n → Qubits n → ℂ,
      ∑ S, ∑ d, ∑ b, ∑ a, ∑ c, f S d b a c = ∑ d, ∑ b, ∑ a, ∑ c, ∑ S, f S d b a c := by
    intro f
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  simp only [e1]
  rw [swap4]
  simp only [← Finset.mul_sum, fierz_entry]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x i => 2 ^ n * (star (p i) * star (v i) * (p x * v x)))]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single d, Finset.sum_eq_single b]
  · simp only [and_self, if_true]; ring
  · intro y _ hy; simp [hy]
  · simp
  · intro y _ hy; simp [hy]
  · simp


/-! ### vector-level parity and bilinear vanishing -/

theorem ev_conj {n : ℕ} (A B : Op n) (v : Qubits n → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (B *ᵥ (A *ᵥ v)) = star v ⬝ᵥ ((Aᴴ * B * A) *ᵥ v) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ]

theorem bilin_antisym {n : ℕ} (N : Op n) (hN : Nᵀ = -N) (v : Qubits n → ℂ) :
    (N *ᵥ v) ⬝ᵥ v = 0 := by
  have h : (N *ᵥ v) ⬝ᵥ v = v ⬝ᵥ (Nᵀ *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hN, Matrix.neg_mulVec, dotProduct_neg, dotProduct_comm v] at h
  have : (2 : ℂ) * ((N *ᵥ v) ⬝ᵥ v) = 0 := by linear_combination h
  simpa using this


theorem par_lambda {n : ℕ} (v : Qubits n → ℂ) (hv : star v ⬝ᵥ v = 1) (lam : ℂ)
    (h : parity n *ᵥ v = lam • v) : star lam = lam ∧ lam ≠ 0 := by
  constructor
  · have h1 : star (parity n *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ (parity n *ᵥ v) := by
      rw [Matrix.star_mulVec, parity_herm, Matrix.dotProduct_mulVec]
    rw [h, star_smul, smul_dotProduct, dotProduct_smul, hv] at h1
    simpa using h1
  · intro h0
    rw [h0, zero_smul] at h
    have : v = 0 := by
      have := congrArg (fun w => parity n *ᵥ w) h
      simp only [Matrix.mulVec_zero, Matrix.mulVec_mulVec, parity_sq, Matrix.one_mulVec] at this
      exact this
    rw [this] at hv; simp at hv

theorem par_vanish1 {n : ℕ} (v : Qubits n → ℂ) (hv : star v ⬝ᵥ v = 1) (lam : ℂ)
    (h : parity n *ᵥ v = lam • v) (X : Op n) (hX : parity n * X = -(X * parity n)) :
    star v ⬝ᵥ (X *ᵥ v) = 0 := by
  obtain ⟨hr, hz⟩ := par_lambda v hv lam h
  have h1 : star v ⬝ᵥ ((parity n * X) *ᵥ v) = star lam * (star v ⬝ᵥ (X *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have : star v ᵥ* parity n = star (parity n *ᵥ v) := by
      rw [Matrix.star_mulVec, parity_herm]
    rw [this, h, star_smul, smul_dotProduct]; rfl
  have h2 : star v ⬝ᵥ ((X * parity n) *ᵥ v) = lam * (star v ⬝ᵥ (X *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, dotProduct_smul]; rfl
  rw [hX, Matrix.neg_mulVec, dotProduct_neg, h2, hr] at h1
  have : (2 * lam) * (star v ⬝ᵥ (X *ᵥ v)) = 0 := by linear_combination -h1
  rcases mul_eq_zero.mp this with h3 | h3
  · exact absurd h3 (mul_ne_zero two_ne_zero hz)
  · exact h3

theorem par_vanish2 {n : ℕ} (v : Qubits n → ℂ) (hv : star v ⬝ᵥ v = 1) (lam : ℂ)
    (h : parity n *ᵥ v = lam • v) (N : Op n) (hN : parity n * N = -(N * parity n)) :
    (N *ᵥ v) ⬝ᵥ v = 0 := by
  obtain ⟨hr, hz⟩ := par_lambda v hv lam h
  have h1 : ((parity n * N) *ᵥ v) ⬝ᵥ v = lam * ((N *ᵥ v) ⬝ᵥ v) := by
    rw [← Matrix.mulVec_mulVec]
    have e : ∀ (A : Op n) (w u : Qubits n → ℂ), (A *ᵥ w) ⬝ᵥ u = w ⬝ᵥ (Aᵀ *ᵥ u) := by
      intro A w u
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [e, parity_T, h, dotProduct_smul]; rfl
  have h2 : ((N * parity n) *ᵥ v) ⬝ᵥ v = lam * ((N *ᵥ v) ⬝ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, smul_dotProduct]; rfl
  rw [hN, Matrix.neg_mulVec, neg_dotProduct, h2] at h1
  have : (2 * lam) * ((N *ᵥ v) ⬝ᵥ v) = 0 := by linear_combination -h1
  rcases mul_eq_zero.mp this with h3 | h3
  · exact absurd h3 (mul_ne_zero two_ne_zero hz)
  · exact h3


/-! ### the operator M = γ_T γ_O -/

def oddSet (n : ℕ) : Finset (Fin (2 * n)) := Finset.univ.filter (fun p => p.val % 2 = 1)

theorem card_oddSet (n : ℕ) : (oddSet n).card = n := by
  have h : (Finset.univ : Finset (Fin n)).card = (oddSet n).card := by
    refine Finset.card_bij (fun k _ => (⟨2 * k.val + 1, by have := k.2; omega⟩ : Fin (2 * n))) ?_ ?_ ?_
    · intro k _; simp [oddSet]
    · intro a _ b _ h; simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)
    · intro p hp
      simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p.val / 2, by have := p.2; omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
  simpa using h.symm

theorem oddc_eq (n : ℕ) (S : Finset (Fin (2 * n))) : oddc n S = (oddSet n ∩ S).card := by
  unfold oddc oddSet
  congr 1
  ext p; simp [and_comm]

def Mop (n : ℕ) (T : Finset (Fin (2 * n))) : Op n := majProd n T * majProd n (oddSet n)

theorem Mop_mul_H (n : ℕ) (T : Finset (Fin (2 * n))) : Mop n T * (Mop n T)ᴴ = 1 := by
  unfold Mop
  rw [Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc (majProd n (oddSet n)), majProd_mul_H, one_mul,
    majProd_mul_H]

theorem Mop_H_mul (n : ℕ) (T : Finset (Fin (2 * n))) : (Mop n T)ᴴ * Mop n T = 1 := by
  unfold Mop
  rw [Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc (majProd n T)ᴴ, majProd_H_mul, one_mul,
    majProd_H_mul]

theorem Mop_comm_even (n : ℕ) (T S : Finset (Fin (2 * n))) (hS : Even S.card) :
    Mop n T * majProd n S =
      (-1 : ℂ) ^ ((T ∩ S).card + (oddSet n ∩ S).card) • (majProd n S * Mop n T) := by
  unfold Mop
  have e1 := majProd_majProd_comm n T S
  have e2 := majProd_majProd_comm n (oddSet n) S
  have h1 : (-1 : ℂ) ^ (T.card * S.card + (T ∩ S).card) = (-1) ^ (T ∩ S).card := by
    rw [pow_add, (hS.mul_left T.card).neg_one_pow, one_mul]
  have h2 : (-1 : ℂ) ^ ((oddSet n).card * S.card + (oddSet n ∩ S).card) = (-1) ^ (oddSet n ∩ S).card := by
    rw [pow_add, (hS.mul_left (oddSet n).card).neg_one_pow, one_mul]
  rw [h1] at e1; rw [h2] at e2
  rw [mul_assoc, e2, mul_smul_comm, ← mul_assoc, e1, smul_mul_assoc, smul_smul, mul_assoc, pow_add,
    mul_comm ((-1 : ℂ) ^ (oddSet n ∩ S).card)]

theorem Mop_parity (n : ℕ) (T : Finset (Fin (2 * n))) :
    parity n * Mop n T = (-1 : ℂ) ^ (T.card + n) • (Mop n T * parity n) := by
  unfold Mop
  rw [← mul_assoc, parity_majProd, smul_mul_assoc, mul_assoc, parity_majProd, mul_smul_comm, smul_smul,
    ← mul_assoc, ← pow_add, card_oddSet]

theorem Mop_T (n : ℕ) (T : Finset (Fin (2 * n))) :
    (Mop n T)ᵀ = (-1 : ℂ) ^ ((n + n * (n - 1) / 2) + ((oddSet n ∩ T).card + T.card * (T.card - 1) / 2) +
      (n * T.card + (oddSet n ∩ T).card)) • Mop n T := by
  unfold Mop
  rw [Matrix.transpose_mul, majProd_T, majProd_T, smul_mul_assoc, mul_smul_comm, smul_smul]
  have e := majProd_majProd_comm n (oddSet n) T
  rw [card_oddSet, Finset.inter_comm] at e
  have hoc : (Finset.filter (fun p : Fin (2 * n) => p.val % 2 = 1) T).card = (oddSet n ∩ T).card := oddc_eq n T
  have hoc2 : (Finset.filter (fun p : Fin (2 * n) => p.val % 2 = 1) (oddSet n)).card = n := by
    have := oddc_eq n (oddSet n)
    rw [Finset.inter_self, card_oddSet] at this
    exact this
  rw [hoc, hoc2, card_oddSet, e, smul_smul, ← pow_add]
  simp only [Finset.inter_comm T (oddSet n)]
  congr 1
  exact (pow_add (-1 : ℂ) _ _).symm


/-! ### arithmetic -/

def tri (m : ℕ) : ℕ := m * (m - 1) / 2

theorem tri_succ (m : ℕ) : tri (m + 1) = tri m + m := by
  unfold tri
  have := tri_nat m
  simpa [Nat.add_sub_cancel] using this.symm

theorem tri_mod (m : ℕ) : tri m % 2 = (if m % 4 < 2 then 0 else 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases lt_or_ge m 4 with h | h
    · interval_cases m <;> simp [tri]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
      have := ih k (by omega)
      have e : tri (k + 4) = tri k + k + (k + 1) + (k + 2) + (k + 3) := by
        rw [show k + 4 = k + 3 + 1 from rfl, tri_succ, tri_succ, tri_succ, tri_succ]
      rw [e]
      split_ifs at this ⊢ <;> omega

theorem E_odd (n t u : ℕ) (h1 : (t + n) % 2 = 0) (h2 : t % 4 ≠ n % 4) :
    ((n + tri n) + (u + tri t) + (n * t + u)) % 2 = 1 := by
  have a := tri_mod n
  have b := tri_mod t
  have c : n * t % 2 = (n % 2) * (t % 2) % 2 := Nat.mul_mod _ _ _
  have hn2 : n % 2 = (n % 4) % 2 := by omega
  have ht2 : t % 2 = (t % 4) % 2 := by omega
  rw [hn2, ht2] at c
  generalize n * t = w at *
  generalize tri n = x at *
  generalize tri t = y at *
  have hn : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have ht : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hn with hn | hn | hn | hn <;> rcases ht with ht | ht | ht | ht <;>
    simp [hn, ht] at a b c h2 <;> omega


/-! ### the vanishing of the twisted sum -/

theorem odd_card_vanish (n : ℕ) (v : Qubits n → ℂ) (hv : star v ⬝ᵥ v = 1) (lam : ℂ)
    (hP : parity n *ᵥ v = lam • v) (S : Finset (Fin (2 * n))) (hS : Odd S.card) :
    star v ⬝ᵥ (majProd n S *ᵥ v) = 0 := by
  apply par_vanish1 v hv lam hP
  rw [parity_majProd, hS.neg_one_pow]; simp

theorem beta_zero (n : ℕ) (v : Qubits n → ℂ) (hv : star v ⬝ᵥ v = 1) (lam : ℂ)
    (hP : parity n *ᵥ v = lam • v) (T : Finset (Fin (2 * n))) (hT : T.card % 4 ≠ n % 4) :
    ((Mop n T)ᴴ *ᵥ v) ⬝ᵥ v = 0 := by
  by_cases hpar : (T.card + n) % 2 = 0
  · apply bilin_antisym
    have hE := E_odd n T.card (oddSet n ∩ T).card (by omega) hT
    have h1 := Mop_T n T
    have h2 : (-1 : ℂ) ^ ((n + n * (n - 1) / 2) + ((oddSet n ∩ T).card + T.card * (T.card - 1) / 2) +
      (n * T.card + (oddSet n ∩ T).card)) = -1 := by
      apply Odd.neg_one_pow
      rw [Nat.odd_iff]; exact hE
    rw [h2, neg_one_smul] at h1
    ext i j
    have := congrFun (congrFun h1 j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] at this ⊢
    rw [this]; simp
  · apply par_vanish2 v hv lam hP
    have h1 := Mop_parity n T
    have h2 : (-1 : ℂ) ^ (T.card + n) = -1 := by
      apply Odd.neg_one_pow; rw [Nat.odd_iff]; omega
    rw [h2, neg_one_smul] at h1
    have h3 := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, parity_herm] at h3
    rw [h3, neg_neg]


theorem term_eq (n : ℕ) (v : Qubits n → ℂ) (hv : star v ⬝ᵥ v = 1) (lam : ℂ)
    (hP : parity n *ᵥ v = lam • v) (T S : Finset (Fin (2 * n))) :
    (-1 : ℂ) ^ (T ∩ S).card * (star v ⬝ᵥ (majProd n S *ᵥ v)) ^ 2 =
      (-1 : ℂ) ^ oddc n S * ((star ((Mop n T)ᴴ *ᵥ v) ⬝ᵥ (majProd n S *ᵥ ((Mop n T)ᴴ *ᵥ v))) *
        (star v ⬝ᵥ (majProd n S *ᵥ v))) := by
  rcases Nat.even_or_odd S.card with hS | hS
  · rw [ev_conj, Matrix.conjTranspose_conjTranspose, Mop_comm_even n T S hS, smul_mul_assoc,
      mul_assoc, Mop_mul_H, mul_one, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, oddc_eq]
    have h1 : ((-1 : ℂ) ^ (oddSet n ∩ S).card) * (-1) ^ (oddSet n ∩ S).card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    rw [pow_add, sq]
    linear_combination (-((-1 : ℂ) ^ (T ∩ S).card * (star v ⬝ᵥ (majProd n S *ᵥ v)) *
      (star v ⬝ᵥ (majProd n S *ᵥ v)))) * h1
  · rw [odd_card_vanish n v hv lam hP S hS]; simp


/-- the twisted sum vanishes unless `|T| ≡ n (mod 4)` -/
theorem G_zero (n : ℕ) (v : Qubits n → ℂ) (hv : star v ⬝ᵥ v = 1) (lam : ℂ)
    (hP : parity n *ᵥ v = lam • v) (T : Finset (Fin (2 * n))) (hT : T.card % 4 ≠ n % 4) :
    ∑ S : Finset (Fin (2 * n)), (-1 : ℂ) ^ (T ∩ S).card * (star v ⬝ᵥ (majProd n S *ᵥ v)) ^ 2 = 0 := by
  simp only [term_eq n v hv lam hP T]
  rw [fierz_vec, show (((Mop n T)ᴴ *ᵥ v) ⬝ᵥ v) = 0 from beta_zero n v hv lam hP T hT]
  simp


/-! ### Krawtchouk identity -/
section Kraw
open Polynomial


theorem coeff_one_sub_X_pow' (t j : ℕ) : ((1 - X : ℤ[X]) ^ t).coeff j = (-1) ^ j * (t.choose j : ℤ) := by
  rw [show (1 - X : ℤ[X]) = -X + 1 by ring, add_pow, finset_sum_coeff]
  have h : ∀ m ∈ Finset.range (t + 1),
      ((-X : ℤ[X]) ^ m * 1 ^ (t - m) * (t.choose m : ℤ[X])).coeff j =
        if m = j then (-1) ^ j * (t.choose j : ℤ) else 0 := by
    intro m _
    rw [one_pow, mul_one, neg_pow, show ((t.choose m : ℕ) : ℤ[X]) = C ((t.choose m : ℕ) : ℤ) by simp,
      show ((-1 : ℤ[X]) ^ m * X ^ m * C ((t.choose m : ℕ) : ℤ)) = C ((-1) ^ m * (t.choose m : ℤ)) * X ^ m by
        simp [mul_comm, mul_left_comm, mul_assoc], coeff_C_mul_X_pow]
    by_cases hm : j = m
    · subst hm; simp
    · simp [hm, Ne.symm hm]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  by_cases hj : j < t + 1
  · simp [hj]
  · have : t < j := by omega
    simp [Finset.mem_range, hj, Nat.choose_eq_zero_of_lt this]

theorem kraw_eq (n r : ℕ) (S : Finset (Fin (2 * n))) :
    (kraw r S.card n : ℤ) =
      ∑ T ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard r, (-1 : ℤ) ^ (T ∩ S).card := by
  set s : Fin (2 * n) → ℤ := fun i => if i ∈ S then -1 else 1 with hs
  have hq : (∏ i : Fin (2 * n), (1 + C (s i) * X : ℤ[X])) = (1 - X) ^ S.card * (1 + X) ^ (2 * n - S.card) := by
    have : ∀ i : Fin (2 * n), (1 + C (s i) * X : ℤ[X]) = if i ∈ S then (1 - X) else (1 + X) := by
      intro i; simp only [hs]; split_ifs <;> simp [sub_eq_add_neg]
    simp only [this]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    · rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_sdiff_of_subset
        (Finset.subset_univ _)]; simp
  have hc : (∏ i : Fin (2 * n), (1 + C (s i) * X : ℤ[X])).coeff r =
      ∑ T ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard r, (-1 : ℤ) ^ (T ∩ S).card := by
    rw [Finset.prod_one_add (f := fun i => C (s i) * X)]
    rw [finset_sum_coeff]
    have : ∀ T : Finset (Fin (2 * n)), (∏ i ∈ T, (C (s i) * X : ℤ[X])).coeff r =
        if T.card = r then (-1 : ℤ) ^ (T ∩ S).card else 0 := by
      intro T
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, coeff_C_mul_X_pow]
      have hp : (∏ i ∈ T, s i) = (-1) ^ (T ∩ S).card := by
        simp only [hs]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
          Finset.filter_mem_eq_inter, Finset.inter_comm]
      rw [hp]
      by_cases h : r = T.card
      · simp [h]
      · simp [h, Ne.symm h]
    simp only [this]
    rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  rw [← hc, hq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold kraw
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_one_sub_X_pow', coeff_one_add_X_pow]

end Kraw


/-! ### assembling S_r -/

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

theorem real_sq (n : ℕ) (S : Finset (Fin (2 * n))) (v : Qubits n → ℂ) :
    ((((star v ⬝ᵥ (majHerm n S *ᵥ v)).re ^ 2 : ℝ) : ℂ)) = (star v ⬝ᵥ (majHerm n S *ᵥ v)) ^ 2 := by
  set x := star v ⬝ᵥ (majHerm n S *ᵥ v) with hx
  have h : star x = x := by rw [hx, star_ev, majHerm_herm]
  have : x = (x.re : ℂ) := by
    apply Complex.ext
    · simp
    · have := congrArg Complex.im h
      simp at this ⊢
      linarith
  push_cast
  rw [← this]

theorem sq_phase (n ℓ : ℕ) (S : Finset (Fin (2 * n))) (v : Qubits n → ℂ) (hS : S.card = 2 * ℓ) :
    (-1 : ℂ) ^ ℓ * (star v ⬝ᵥ (majHerm n S *ᵥ v)) ^ 2 = (star v ⬝ᵥ (majProd n S *ᵥ v)) ^ 2 := by
  have hk : S.card * (S.card - 1) / 2 = ℓ * (2 * ℓ - 1) := by
    rw [hS, show 2 * ℓ * (2 * ℓ - 1) = 2 * (ℓ * (2 * ℓ - 1)) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have hc : ((-Complex.I) ^ (S.card * (S.card - 1) / 2)) ^ 2 = (-1 : ℂ) ^ ℓ := by
    rw [hk, ← pow_mul, mul_comm, pow_mul, neg_sq, Complex.I_sq]
    rcases Nat.even_or_odd ℓ with h | h
    · rw [h.neg_one_pow, (h.mul_right (2 * ℓ - 1)).neg_one_pow]
    · have : Odd (ℓ * (2 * ℓ - 1)) := h.mul (by rcases h with ⟨m, hm⟩; exact ⟨2 * m, by omega⟩)
      rw [h.neg_one_pow, this.neg_one_pow]
  rw [majHerm_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_pow, hc, ← mul_assoc,
    ← mul_pow]
  norm_num


theorem sum_range_even (g : ℕ → ℂ) (hg : ∀ t, Odd t → g t = 0) (m : ℕ) :
    ∑ t ∈ Finset.range (2 * m + 1), g t = ∑ l ∈ Finset.range (m + 1), g (2 * l) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ (fun l => g (2 * l)) (m + 1), hg (2 * m + 1) ⟨m, rfl⟩]
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]; ring

theorem sum_even_reindex (n : ℕ) (f : Finset (Fin (2 * n)) → ℂ) (hf : ∀ S, Odd S.card → f S = 0) :
    ∑ l ∈ Finset.range (n + 1), ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * l), f S =
      ∑ S, f S := by
  have h1 : ∑ S, f S = ∑ t ∈ Finset.range (2 * n + 1),
      ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard t, f S := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (2 * n + 1))
      (g := Finset.card) (fun S _ => by
        have := Finset.card_le_univ S
        simp only [Finset.mem_range]; simp at this; omega)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  rw [h1, sum_range_even (fun t => ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard t, f S)]
  intro t ht
  refine Finset.sum_eq_zero fun S hS => hf S ?_
  rw [(Finset.mem_powersetCard.mp hS).2]; exact ht


theorem par_eigen (n : ℕ) (v : Qubits n → ℂ) (hv : star v ⬝ᵥ v = 1)
    (hc : proj v * parity n = parity n * proj v) :
    parity n *ᵥ v = (star v ⬝ᵥ (parity n *ᵥ v)) • v := by
  have h := congrArg (fun M => M *ᵥ v) hc
  simp only [proj] at h
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec] at h
  simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, hv] at h
  simpa [Matrix.mulVec_smul, hv] using h.symm


theorem sectorPurity_phase (n ℓ : ℕ) (v : Qubits n → ℂ) :
    (-1 : ℂ) ^ ℓ * ((sectorPurity n ℓ (proj v) : ℝ) : ℂ) =
      ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * ℓ),
        (star v ⬝ᵥ (majProd n S *ᵥ v)) ^ 2 := by
  unfold sectorPurity
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hc : S.card = 2 * ℓ := (Finset.mem_powersetCard.mp hS).2
  rw [tr_proj, real_sq]
  exact sq_phase n ℓ S v hc

/-- (F4) Lemma 12 core: `S_r(ψ) = 0` for `r ≢ n (mod 4)`, fixed-parity pure `ψ`. -/
theorem sFun_zero (n r : ℕ) (hr : r % 4 ≠ n % 4) (ψ : Op n) (hψ : IsFixedParityPure n ψ) :
    sFun n r ψ = 0 := by
  obtain ⟨⟨v, hv, rfl⟩, hcomm⟩ := hψ
  have hv' : star v ⬝ᵥ v = 1 := hv
  have hP := par_eigen n v hv' hcomm
  have key : ((sFun n r (proj v) : ℝ) : ℂ) = 0 := by
    have e1 : ((sFun n r (proj v) : ℝ) : ℂ) = ∑ ℓ ∈ Finset.range (n + 1), (kraw r (2 * ℓ) n : ℂ) *
        ((-1 : ℂ) ^ ℓ * ((sectorPurity n ℓ (proj v) : ℝ) : ℂ)) := by
      unfold sFun
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      push_cast; ring
    have e2 : ∀ ℓ, (kraw r (2 * ℓ) n : ℂ) * ((-1 : ℂ) ^ ℓ * ((sectorPurity n ℓ (proj v) : ℝ) : ℂ)) =
        ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * ℓ),
          (∑ T ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard r, (-1 : ℂ) ^ (T ∩ S).card) *
            (star v ⬝ᵥ (majProd n S *ᵥ v)) ^ 2 := by
      intro ℓ
      rw [sectorPurity_phase, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hc : S.card = 2 * ℓ := (Finset.mem_powersetCard.mp hS).2
      have := kraw_eq n r S
      rw [hc] at this
      have h2 : (kraw r (2 * ℓ) n : ℂ) = ∑ T ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard r,
          (-1 : ℂ) ^ (T ∩ S).card := by
        have := congrArg (fun z : ℤ => (z : ℂ)) this
        simpa using this
      rw [h2]
    rw [e1]
    simp only [e2]
    rw [sum_even_reindex n (fun S => (∑ T ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard r,
        (-1 : ℂ) ^ (T ∩ S).card) * (star v ⬝ᵥ (majProd n S *ᵥ v)) ^ 2)]
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun T hT => ?_
      have hTc : T.card = r := (Finset.mem_powersetCard.mp hT).2
      exact G_zero n v hv' _ hP T (by rw [hTc]; exact hr)
    · intro S hS
      rw [odd_card_vanish n v hv' _ hP S hS]; simp
  exact_mod_cast key


theorem coeff_one_sub_X_pow15 (t j : ℕ) :
    ((1 - Polynomial.X : Polynomial ℝ) ^ t).coeff j = (-1 : ℝ) ^ j * (t.choose j : ℝ) := by
  have : (1 - Polynomial.X : Polynomial ℝ) ^ t = ((1 + Polynomial.X : Polynomial ℝ) ^ t).comp (-Polynomial.X) := by
    simp [sub_eq_add_neg, add_comm]
  rw [this]
  have h2 : ((1 + Polynomial.X : Polynomial ℝ) ^ t) = ((Polynomial.X + 1 : Polynomial ℝ) ^ t) := by rw [add_comm]
  rw [h2]
  rw [show ((Polynomial.X + 1 : Polynomial ℝ) ^ t).comp (-Polynomial.X) = ((Polynomial.X + 1 : Polynomial ℝ) ^ t).comp (Polynomial.C (-1) * Polynomial.X) by simp]
  rw [Polynomial.comp_C_mul_X_coeff]
  rw [Polynomial.coeff_X_add_one_pow]
  simp [mul_comm]

theorem kraw_coeff (r ℓ n : ℕ) (hl : ℓ ≤ n) :
    (-1 : ℝ) ^ ℓ * (kraw r (2 * ℓ) n : ℝ) =
      (((-(1 - Polynomial.X) ^ 2 : Polynomial ℝ) ^ ℓ) * (((1 + Polynomial.X) ^ 2 : Polynomial ℝ) ^ (n - ℓ))).coeff r := by
  have e1 : ((-(1 - Polynomial.X) ^ 2 : Polynomial ℝ) ^ ℓ) * (((1 + Polynomial.X) ^ 2 : Polynomial ℝ) ^ (n - ℓ))
      = Polynomial.C ((-1 : ℝ) ^ ℓ) * ((1 - Polynomial.X : Polynomial ℝ) ^ (2 * ℓ) * (1 + Polynomial.X) ^ (2 * n - 2 * ℓ)) := by
    rw [neg_pow, show 2 * n - 2 * ℓ = 2 * (n - ℓ) by omega, pow_mul, pow_mul (1 + Polynomial.X : Polynomial ℝ)]
    simp only [Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]
    ring
  rw [e1, Polynomial.coeff_C_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold kraw
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_one_sub_X_pow15, Polynomial.coeff_one_add_X_pow]

theorem core_identity (n : ℕ) (b c : ℕ → ℝ)
    (hc : ∑ ℓ ∈ Finset.range (n + 1), Polynomial.C (b ℓ) * Polynomial.X ^ ℓ =
      ∑ j ∈ Finset.range (n / 4 + 1), Polynomial.C (c j) *
        (1 + Polynomial.X) ^ (n - 4 * j) * (Polynomial.X * (1 - Polynomial.X) ^ 2) ^ j) :
    ∑ ℓ ∈ Finset.range (n + 1), Polynomial.C (b ℓ) *
        (((-(1 - Polynomial.X) ^ 2 : Polynomial ℝ) ^ ℓ) * (((1 + Polynomial.X) ^ 2 : Polynomial ℝ) ^ (n - ℓ))) =
      ∑ j ∈ Finset.range (n / 4 + 1), Polynomial.C (c j) *
        ((4 * Polynomial.X) ^ (n - 4 * j) * (-4 * (1 - Polynomial.X ^ 4) ^ 2 : Polynomial ℝ) ^ j) := by
  set V : Polynomial ℝ := (1 + Polynomial.X) ^ 2 with hV
  set W : Polynomial ℝ := -(1 - Polynomial.X) ^ 2 with hW
  apply RatFunc.algebraMap_injective ℝ
  set φ := algebraMap (Polynomial ℝ) (RatFunc ℝ) with hφ
  have hV0 : φ V ≠ 0 := by
    rw [hφ]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℝ)).mpr (by
      rw [hV]; exact pow_ne_zero _ (by
        intro h
        have := congrArg (fun p => p.eval 0) h
        simp at this))
  set x : RatFunc ℝ := (φ V)⁻¹ with hx
  have hVx : φ V * x = 1 := mul_inv_cancel₀ hV0
  set w : RatFunc ℝ := φ W * x with hw
  let E : Polynomial ℝ →+* RatFunc ℝ := Polynomial.eval₂RingHom (algebraMap ℝ (RatFunc ℝ)) w
  have hEC : ∀ r : ℝ, E (Polynomial.C r) = algebraMap ℝ (RatFunc ℝ) r := fun r => by
    simp [E]
  have hEX : E Polynomial.X = w := by simp [E]
  have hφC : ∀ r : ℝ, φ (Polynomial.C r) = algebraMap ℝ (RatFunc ℝ) r := fun r => by
    simp [hφ, ← Polynomial.algebraMap_apply]
  have L : ∀ ℓ ∈ Finset.range (n + 1), φ (Polynomial.C (b ℓ) * (W ^ ℓ * V ^ (n - ℓ))) =
      φ V ^ n * E (Polynomial.C (b ℓ) * Polynomial.X ^ ℓ) := by
    intro ℓ hℓ
    have hl : ℓ ≤ n := by simpa [Nat.lt_succ_iff] using hℓ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
    simp only [map_mul, map_pow, hEC, hEX, hφC, hw]
    have h1 : φ V ^ ℓ * x ^ ℓ = 1 := by rw [← mul_pow, hVx, one_pow]
    have e : ℓ + m - ℓ = m := by omega
    rw [e]
    calc _ = algebraMap ℝ (RatFunc ℝ) (b ℓ) * φ W ^ ℓ * φ V ^ m := by ring
      _ = algebraMap ℝ (RatFunc ℝ) (b ℓ) * φ W ^ ℓ * φ V ^ m * (φ V ^ ℓ * x ^ ℓ) := by rw [h1, mul_one]
      _ = _ := by ring
  have R : ∀ j ∈ Finset.range (n / 4 + 1),
      φ (Polynomial.C (c j) * ((4 * Polynomial.X) ^ (n - 4 * j) * (-4 * (1 - Polynomial.X ^ 4) ^ 2 : Polynomial ℝ) ^ j)) =
      φ V ^ n * E (Polynomial.C (c j) * (1 + Polynomial.X) ^ (n - 4 * j) * (Polynomial.X * (1 - Polynomial.X) ^ 2) ^ j) := by
    intro j hj
    have hj4 : 4 * j ≤ n := by
      have := Finset.mem_range.mp hj
      omega
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hj4
    have e : n - 4 * j = a := by omega
    rw [e]
    have hn : n = 4 * j + a := ha
    have h1 : φ V ^ a * x ^ a = 1 := by rw [← mul_pow, hVx, one_pow]
    have h3 : φ V ^ (3 * j) * x ^ (3 * j) = 1 := by rw [← mul_pow, hVx, one_pow]
    have hv : φ V = (1 + φ Polynomial.X) ^ 2 := by simp [hV]
    have hWv : φ W = -(1 - φ Polynomial.X) ^ 2 := by simp [hW]
    have h4 : (1 + w) = 4 * φ Polynomial.X * x := by
      have : 1 + w = (φ V * x) + φ W * x := by rw [hVx, hw]
      rw [this, ← add_mul, hv, hWv]; ring
    have h5 : (1 - w) = 2 * (1 + φ Polynomial.X ^ 2) * x := by
      have : 1 - w = (φ V * x) - φ W * x := by rw [hVx, hw]
      rw [this, ← sub_mul, hv, hWv]; ring
    have hlhs : φ (Polynomial.C (c j) * ((4 * Polynomial.X) ^ a * (-4 * (1 - Polynomial.X ^ 4) ^ 2 : Polynomial ℝ) ^ j))
        = algebraMap ℝ (RatFunc ℝ) (c j) * ((4 * φ Polynomial.X) ^ a * (-4 * (1 - φ Polynomial.X ^ 4) ^ 2) ^ j) := by
      simp [hφC, map_ofNat]
    have hrhs : E (Polynomial.C (c j) * (1 + Polynomial.X) ^ a * (Polynomial.X * (1 - Polynomial.X) ^ 2) ^ j)
        = algebraMap ℝ (RatFunc ℝ) (c j) * (1 + w) ^ a * (w * (1 - w) ^ 2) ^ j := by
      simp [hEC, hEX]
    rw [hlhs, hrhs, h4, h5, hn]
    have hvn : φ V ^ (4 * j + a) = φ V ^ a * φ V ^ (3 * j) * φ V ^ j := by ring
    rw [hvn]
    have h6 : φ V * φ W * (4 * (1 + φ Polynomial.X ^ 2) ^ 2) =
        -4 * (1 - φ Polynomial.X ^ 4) ^ 2 := by rw [hv, hWv]; ring
    have hq : w * (2 * (1 + φ Polynomial.X ^ 2) * x) ^ 2 = (φ W * (4 * (1 + φ Polynomial.X ^ 2) ^ 2)) * x ^ 3 := by
      rw [hw]; ring
    symm
    rw [hq, mul_pow]
    calc _ = (φ V ^ a * x ^ a) * (φ V ^ (3 * j) * x ^ (3 * j)) * algebraMap ℝ (RatFunc ℝ) (c j) *
          (4 * φ Polynomial.X) ^ a * (φ V * (φ W * (4 * (1 + φ Polynomial.X ^ 2) ^ 2))) ^ j := by
          simp only [mul_pow, ← pow_mul]
          ring
      _ = _ := by rw [h1, h3, ← mul_assoc, h6]; ring
  rw [map_sum, map_sum, Finset.sum_congr rfl L, Finset.sum_congr rfl R, ← Finset.mul_sum,
    ← Finset.mul_sum, ← map_sum, ← map_sum, hc]

theorem coeff_term (n p j : ℕ) (cj : ℝ) (hp : 1 ≤ p) (hpn : p ≤ n / 4) (hj : j ≤ n / 4) :
    (Polynomial.C cj * ((4 * Polynomial.X) ^ (n - 4 * j) *
      (-4 * (1 - Polynomial.X ^ 4) ^ 2 : Polynomial ℝ) ^ j)).coeff (n - 4 * p) =
    if p ≤ j then (-1 : ℝ) ^ p * ((4 : ℝ) ^ (n - 3 * j) * ((2 * j).choose (j - p) : ℝ) * cj) else 0 := by
  have hj4 : 4 * j ≤ n := by omega
  have hp4 : 4 * p ≤ n := by omega
  have e : (Polynomial.C cj * ((4 * Polynomial.X) ^ (n - 4 * j) *
      (-4 * (1 - Polynomial.X ^ 4) ^ 2 : Polynomial ℝ) ^ j)) =
      Polynomial.C (cj * 4 ^ (n - 4 * j) * (-4) ^ j) *
        (Polynomial.X ^ (n - 4 * j) * Polynomial.expand ℝ 4 ((1 - Polynomial.X) ^ (2 * j))) := by
    simp only [map_pow, map_sub, map_one, Polynomial.expand_X, pow_mul, mul_pow, Polynomial.C_mul,
      Polynomial.C_pow]
    have h4 : (Polynomial.C (4 : ℝ)) = 4 := map_ofNat Polynomial.C 4
    have h4' : (Polynomial.C (-4 : ℝ)) = -4 := by rw [map_neg, map_ofNat]
    rw [h4, h4']
    ring
  rw [e, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_expand (by norm_num)]
  by_cases h : p ≤ j
  · have h1 : n - 4 * j ≤ n - 4 * p := by omega
    have h2 : n - 4 * p - (n - 4 * j) = 4 * (j - p) := by omega
    rw [if_pos h1, h2, if_pos (Dvd.intro _ rfl), if_pos h, Nat.mul_div_cancel_left _ (by norm_num),
      coeff_one_sub_X_pow15]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have e3 : n - 3 * (p + m) = (n - 4 * (p + m)) + (p + m) := by omega
    rw [e3, pow_add]
    rw [show p + m - p = m by omega, pow_add, neg_pow, pow_add]
    have h44 : (-4 : ℝ) ^ m = (-1) ^ m * 4 ^ m := by rw [← mul_pow]; norm_num
    have hm : ((-1 : ℝ) ^ m) * ((-1) ^ m) = 1 := by rw [← mul_pow]; norm_num
    rw [h44]
    linear_combination (cj * 4 ^ (n - 4 * (p + m)) * ((-1) ^ p * 4 ^ p * 4 ^ m) *
      ((2 * (p + m)).choose m : ℝ)) * hm
  · have h1 : ¬ n - 4 * j ≤ n - 4 * p := by omega
    rw [if_neg h1, if_neg h]; simp

theorem main (n : ℕ) (hn : 4 ≤ n) (ψ : Op n) (hψ : IsFixedParityPure n ψ) (c : ℕ → ℝ)
    (hc0 : c 0 = 1) (hc : genB n ψ = ∑ j ∈ Finset.range (n / 4 + 1), Polynomial.C (c j) *
        (1 + Polynomial.X) ^ (n - 4 * j) * (Polynomial.X * (1 - Polynomial.X) ^ 2) ^ j) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n / 4) :
    sFun n (n - 4 * p) ψ = (-1 : ℝ) ^ p * ∑ j ∈ Finset.Icc p (n / 4),
      (4 : ℝ) ^ (n - 3 * j) * ((2 * j).choose (j - p) : ℝ) * c j := by
  have hc' : ∑ ℓ ∈ Finset.range (n + 1), Polynomial.C (sectorPurity n ℓ ψ) * Polynomial.X ^ ℓ =
      ∑ j ∈ Finset.range (n / 4 + 1), Polynomial.C (c j) *
        (1 + Polynomial.X) ^ (n - 4 * j) * (Polynomial.X * (1 - Polynomial.X) ^ 2) ^ j := by
    unfold genB at hc; exact hc
  have hcore := core_identity n (fun ℓ => sectorPurity n ℓ ψ) c hc'
  have h1 : sFun n (n - 4 * p) ψ = (∑ ℓ ∈ Finset.range (n + 1), Polynomial.C (sectorPurity n ℓ ψ) *
        (((-(1 - Polynomial.X) ^ 2 : Polynomial ℝ) ^ ℓ) * (((1 + Polynomial.X) ^ 2 : Polynomial ℝ) ^ (n - ℓ)))).coeff (n - 4 * p) := by
    rw [Polynomial.finset_sum_coeff]
    unfold sFun
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hl : ℓ ≤ n := by simpa [Nat.lt_succ_iff] using hℓ
    rw [Polynomial.coeff_C_mul, ← kraw_coeff _ _ _ hl]
    ring
  rw [h1, hcore, Polynomial.finset_sum_coeff]
  have h2 : ∀ j ∈ Finset.range (n / 4 + 1), (Polynomial.C (c j) *
      ((4 * Polynomial.X) ^ (n - 4 * j) * (-4 * (1 - Polynomial.X ^ 4) ^ 2 : Polynomial ℝ) ^ j)).coeff (n - 4 * p) =
      if p ≤ j then (-1 : ℝ) ^ p * ((4 : ℝ) ^ (n - 3 * j) * ((2 * j).choose (j - p) : ℝ) * c j) else 0 :=
    fun j hj => coeff_term n p j (c j) hp1 hpn (by simpa [Nat.lt_succ_iff] using hj)
  rw [Finset.sum_congr rfl h2, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega


def Tpoly (n : ℕ) (ψ : Op n) : Polynomial ℝ :=
  ∑ ℓ ∈ Finset.range (n + 1), Polynomial.C (sectorPurity n ℓ ψ) *
    (((-(1 - Polynomial.X) ^ 2 : Polynomial ℝ) ^ ℓ) * (((1 + Polynomial.X) ^ 2 : Polynomial ℝ) ^ (n - ℓ)))

theorem Tpoly_coeff (n : ℕ) (ψ : Op n) (r : ℕ) : (Tpoly n ψ).coeff r = sFun n r ψ := by
  unfold Tpoly
  rw [Polynomial.finset_sum_coeff]
  unfold sFun
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hl : ℓ ≤ n := by simpa [Nat.lt_succ_iff] using hℓ
  rw [Polynomial.coeff_C_mul, ← kraw_coeff _ _ _ hl]
  ring

theorem Tpoly_deg (n : ℕ) (ψ : Op n) : (Tpoly n ψ).natDegree ≤ 2 * n := by
  unfold Tpoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ℓ hℓ => ?_
  have hl : ℓ ≤ n := by simpa [Nat.lt_succ_iff] using hℓ
  have h1 : (-(1 - Polynomial.X) ^ 2 : Polynomial ℝ).natDegree ≤ 2 := by
    rw [Polynomial.natDegree_neg]
    refine (Polynomial.natDegree_pow_le).trans ?_
    have : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp
    omega
  have h2 : ((1 + Polynomial.X) ^ 2 : Polynomial ℝ).natDegree ≤ 2 := by
    refine (Polynomial.natDegree_pow_le).trans ?_
    have : (1 + Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp
    omega
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  have a1 : ((-(1 - Polynomial.X) ^ 2 : Polynomial ℝ) ^ ℓ).natDegree ≤ 2 * ℓ :=
    (Polynomial.natDegree_pow_le).trans (by nlinarith)
  have a2 : ((((1 + Polynomial.X) ^ 2 : Polynomial ℝ)) ^ (n - ℓ)).natDegree ≤ 2 * (n - ℓ) :=
    (Polynomial.natDegree_pow_le).trans (by nlinarith)
  omega

theorem Tpoly_eval (n : ℕ) (ψ : Op n) (x : ℝ) :
    (Tpoly n ψ).eval x = ∑ r ∈ Finset.range (2 * n + 1), sFun n r ψ * x ^ r := by
  rw [Polynomial.eval_eq_sum_range' (n := 2 * n + 1) (by have := Tpoly_deg n ψ; omega)]
  exact Finset.sum_congr rfl fun r _ => by rw [Tpoly_coeff]

theorem Tpoly_eval' (n : ℕ) (ψ : Op n) (x : ℝ) :
    (Tpoly n ψ).eval x = ∑ ℓ ∈ Finset.range (n + 1), sectorPurity n ℓ ψ *
      ((-(1 - x) ^ 2) ^ ℓ * ((1 + x) ^ 2) ^ (n - ℓ)) := by
  unfold Tpoly
  simp [Polynomial.eval_finset_sum]

theorem Tpoly_palin (n : ℕ) (ψ : Op n) (r : ℕ) (hr : r ≤ 2 * n) :
    sFun n (2 * n - r) ψ = sFun n r ψ := by
  set Q : Polynomial ℝ := ∑ r ∈ Finset.range (2 * n + 1), Polynomial.C (sFun n r ψ) * Polynomial.X ^ (2 * n - r) with hQ
  have hEq : Q = Tpoly n ψ := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num))
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    simp only [Set.mem_setOf_eq]
    have e1 : Q.eval x = x ^ (2 * n) * (Tpoly n ψ).eval x⁻¹ := by
      rw [hQ, Tpoly_eval, Polynomial.eval_finset_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' : r ≤ 2 * n := by simpa [Nat.lt_succ_iff] using hr
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have : x ^ (2 * n) = x ^ (2 * n - r) * x ^ r := by rw [← pow_add]; congr 1; omega
      rw [inv_pow]
      field_simp
      rw [this]; ring
    have e2 : x ^ (2 * n) * (Tpoly n ψ).eval x⁻¹ = (Tpoly n ψ).eval x := by
      rw [Tpoly_eval', Tpoly_eval', Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hl : ℓ ≤ n := by simpa [Nat.lt_succ_iff] using hℓ
      have : x ^ (2 * n) = (x ^ 2) ^ ℓ * (x ^ 2) ^ (n - ℓ) := by
        rw [← pow_add, ← pow_mul]; congr 1; omega
      rw [this]
      have h3 : ((-(1 - x⁻¹) ^ 2) ^ ℓ) * (x ^ 2) ^ ℓ = (-(1 - x) ^ 2) ^ ℓ := by
        rw [← mul_pow]; congr 1; field_simp; ring
      have h4 : (((1 + x⁻¹) ^ 2) ^ (n - ℓ)) * (x ^ 2) ^ (n - ℓ) = ((1 + x) ^ 2) ^ (n - ℓ) := by
        rw [← mul_pow]; congr 1; field_simp; ring
      calc _ = sectorPurity n ℓ ψ * (((-(1 - x⁻¹) ^ 2) ^ ℓ * (x ^ 2) ^ ℓ) * (((1 + x⁻¹) ^ 2) ^ (n - ℓ) * (x ^ 2) ^ (n - ℓ))) := by ring
        _ = _ := by rw [h3, h4]
    rw [e1, e2]
  have := congrArg (fun q : Polynomial ℝ => q.coeff (2 * n - r)) hEq
  simp only [hQ, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Tpoly_coeff] at this
  rw [← this]
  rw [Finset.sum_eq_single r]
  · simp
  · intro b hb hne
    have : b ≤ 2 * n := by simpa [Nat.lt_succ_iff] using hb
    rw [if_neg (by omega)]; simp
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h


section AlgPart
open Polynomial
noncomputable def Up : ℕ → Polynomial ℝ
  | 0 => 2
  | 1 => X + 2
  | (p + 2) => (X + 2) * Up (p + 1) - Up p

theorem eval_Up (y : ℝ) (hy : y ≠ 0) (p : ℕ) :
    (Up p).eval (y + y⁻¹ - 2) = y ^ p + (y⁻¹) ^ p := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    match p, ih with
    | 0, _ => simp [Up]; norm_num
    | 1, _ => simp [Up]
    | (p + 2), ih =>
      have h1 := ih (p + 1) (by omega)
      have h0 := ih p (by omega)
      simp only [Up, eval_sub, eval_mul, eval_add, eval_X, eval_ofNat] at h1 h0 ⊢
      rw [h1, h0]
      have hyz : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
      linear_combination (y⁻¹ ^ p + y ^ p) * hyz

theorem pascal_rec (M k : ℕ) :
    (M + 3).choose (2 * k + 2) + (M + 2).choose (2 * k + 2) + (M + 1).choose (2 * k + 2) + M.choose (2 * k + 2)
      = 2 * (M + 2).choose (2 * k + 2) + 2 * (M + 1).choose (2 * k + 2) + (M + 1).choose (2 * k) + M.choose (2 * k) := by
  have a1 : (M + 3).choose (2 * k + 2) = (M + 2).choose (2 * k + 1) + (M + 2).choose (2 * k + 2) :=
    Nat.choose_succ_succ' (M + 2) (2 * k + 1)
  have a2 : (M + 2).choose (2 * k + 1) = (M + 1).choose (2 * k) + (M + 1).choose (2 * k + 1) :=
    Nat.choose_succ_succ' (M + 1) (2 * k)
  have a3 : (M + 1).choose (2 * k + 2) = M.choose (2 * k + 1) + M.choose (2 * k + 2) :=
    Nat.choose_succ_succ' M (2 * k + 1)
  have a4 : (M + 1).choose (2 * k + 1) = M.choose (2 * k) + M.choose (2 * k + 1) :=
    Nat.choose_succ_succ' M (2 * k)
  omega


theorem Up_one : Up 1 = X + 2 := rfl
theorem Up_two : Up 2 = X ^ 2 + 4 * X + 2 := by
  show (X + 2) * (X + 2) - 2 = _
  ring

theorem coeff_Up_aux (m : ℕ) : ∀ i : ℕ, ((Up (m + 1)).coeff i = (((m + 1 + i).choose (2 * i) + (m + i).choose (2 * i) : ℕ) : ℝ) ∧
    (Up (m + 2)).coeff i = (((m + 2 + i).choose (2 * i) + (m + 1 + i).choose (2 * i) : ℕ) : ℝ)) := by
  induction m with
  | zero =>
    intro i
    refine ⟨?_, ?_⟩
    · rw [Up_one]
      rcases i with _ | _ | i
      · simp
      · simp
      · have h0 : (1 + (i + 1 + 1)).choose (2 * (i + 1 + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h0' : (i + 1 + 1).choose (2 * (i + 1 + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [coeff_X, h0, h0']
    · rw [Up_two]
      rcases i with _ | _ | _ | i
      · simp
      · simp
      · simp
        exact coeff_X_of_ne_one (by norm_num)
      · have h0 : (2 + (i + 1 + 1 + 1)).choose (2 * (i + 1 + 1 + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h1 : (1 + (i + 1 + 1 + 1)).choose (2 * (i + 1 + 1 + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [coeff_X, coeff_X_pow, h0, h1]
  | succ m ih =>
    intro i
    refine ⟨(ih i).2, ?_⟩
    have hrec : Up (m + 3) = (X + 2) * Up (m + 2) - Up (m + 1) := rfl
    rw [hrec]
    rcases i with _ | k
    · have h1 := (ih 0).1
      have h2 := (ih 0).2
      rw [coeff_sub, add_mul, coeff_add, mul_coeff_zero, mul_coeff_zero, h2, h1]
      simp
      norm_num
    · have h1 := (ih k).2
      have h2 := (ih (k + 1)).2
      have h3 := (ih (k + 1)).1
      have e : ((X + 2) * Up (m + 2) - Up (m + 1)).coeff (k + 1) =
          (Up (m + 2)).coeff k + 2 * (Up (m + 2)).coeff (k + 1) - (Up (m + 1)).coeff (k + 1) := by
        rw [add_mul, coeff_sub, coeff_add, coeff_X_mul]
        simp [two_mul]
      rw [e, h1, h2, h3]
      have := pascal_rec (m + k + 1) k
      have i1 : m + 2 + k = m + k + 1 + 1 := by ring
      have i2 : m + 1 + k = m + k + 1 := by ring
      have i3 : m + 2 + (k + 1) = m + k + 1 + 2 := by ring
      have i4 : m + 1 + (k + 1) = m + k + 1 + 1 := by ring
      have i5 : m + (k + 1) = m + k + 1 := by ring
      have i6 : m + 1 + 2 + (k + 1) = m + k + 1 + 3 := by ring
      have i7 : m + 1 + 1 + (k + 1) = m + k + 1 + 2 := by ring
      have i8 : 2 * (k + 1) = 2 * k + 2 := by ring
      simp only [i1, i2, i3, i4, i5, i6, i7, i8]
      have hc := congrArg (Nat.cast : ℕ → ℝ) this
      push_cast at hc ⊢
      linarith

theorem split_center (h : ℕ → ℝ) (N : ℕ) :
    ∑ t ∈ Finset.range (2 * N + 1), h t = h N + ∑ k ∈ Finset.Icc 1 N, (h (N - k) + h (N + k)) := by
  induction N generalizing h with
  | zero => simp
  | succ N ih =>
    have e1 : ∑ t ∈ Finset.range (2 * (N + 1) + 1), h t =
        h 0 + ∑ t ∈ Finset.range (2 * N + 1), h (t + 1) + h (2 * N + 2) := by
      rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ']
      ring_nf
    rw [e1, ih (fun t => h (t + 1)), Finset.sum_Icc_succ_top (by omega)]
    have e2 : ∑ k ∈ Finset.Icc 1 N, (h (N + 1 - k) + h (N + 1 + k)) =
        ∑ k ∈ Finset.Icc 1 N, (h (N - k + 1) + h (N + k + 1)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_Icc.mp hk
      rw [show N + 1 - k = N - k + 1 by omega, show N + 1 + k = N + k + 1 by omega]
    rw [e2, show N + 1 - (N + 1) = 0 by omega, show N + 1 + (N + 1) = 2 * N + 2 by ring]
    ring

theorem K2_pt (y : ℝ) (hy : y ≠ 0) (j : ℕ) :
    (y + y⁻¹ - 2) ^ j = (-1) ^ j * ((2 * j).choose j : ℝ) +
      ∑ p ∈ Finset.Icc 1 j, (-1) ^ (j - p) * ((2 * j).choose (j - p) : ℝ) * (y ^ p + (y⁻¹) ^ p) := by
  have hyj : y ^ j ≠ 0 := pow_ne_zero _ hy
  have hyz : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
  have hs : (y + y⁻¹ - 2) * y = (y - 1) ^ 2 := by linear_combination y⁻¹ * 0 + hyz
  have h1 : (y + y⁻¹ - 2) ^ j * y ^ j = ∑ a ∈ Finset.range (2 * j + 1), y ^ a * (-1) ^ (2 * j - a) * ((2 * j).choose a : ℝ) := by
    rw [← mul_pow, hs, ← pow_mul, show 2 * j = 2 * j from rfl]
    rw [show (y - 1) ^ (2 * j) = (y + -1) ^ (2 * j) by ring, add_pow]
  refine mul_right_cancel₀ hyj ?_
  rw [h1, split_center (fun a => y ^ a * (-1) ^ (2 * j - a) * ((2 * j).choose a : ℝ)) j]
  simp only [add_mul, Finset.sum_mul]
  congr 1
  · rw [show 2 * j - j = j by omega]
    rw [show (-1 : ℝ) ^ j * ((2 * j).choose j : ℝ) * y ^ j = y ^ j * (-1) ^ j * ((2 * j).choose j : ℝ) by ring]
  · 
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Icc.mp hk
    have hc : (2 * j).choose (j + k) = (2 * j).choose (j - k) :=
      Nat.choose_symm_of_eq_add (by omega)
    have hs1 : (-1 : ℝ) ^ (2 * j - (j - k)) = (-1) ^ (j - k) := by
      rw [show 2 * j - (j - k) = (j - k) + 2 * k by omega, pow_add, pow_mul]; norm_num
    have hs2 : (-1 : ℝ) ^ (2 * j - (j + k)) = (-1) ^ (j - k) := by
      rw [show 2 * j - (j + k) = j - k by omega]
    have hy1 : y ^ (j - k) = (y⁻¹) ^ k * y ^ j := by
      have : y ^ j = y ^ (j - k) * y ^ k := by rw [← pow_add]; congr 1; omega
      rw [this, ← mul_assoc, mul_comm ((y⁻¹) ^ k), mul_assoc, ← mul_pow, inv_mul_cancel₀ hy]; simp
    simp only [hc, hs1, hs2, hy1, pow_add]
    ring

theorem coeff_Up_A (p i : ℕ) (hp : 1 ≤ p) (hi : i ≤ p) :
    (Up p).coeff i = (2 * (p : ℝ) / (p + i)) * (((p + i).choose (p - i) : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  rw [(coeff_Up_aux m i).1]
  have h1 : (m + 1 + i).choose (m + 1 - i) = (m + 1 + i).choose (2 * i) :=
    Nat.choose_symm_of_eq_add (by omega)
  have h2 : (m + i).choose (2 * i) * (m + i + 1) = (m + i + 1).choose (2 * i) * (m + i + 1 - 2 * i) :=
    Nat.choose_mul_succ_eq (m + i) (2 * i)
  rw [h1]
  have h3 : ((m + i).choose (2 * i) : ℝ) * ((m : ℝ) + i + 1) = ((m + i + 1).choose (2 * i) : ℝ) * ((m : ℝ) + 1 - i) := by
    have := congrArg (Nat.cast : ℕ → ℝ) h2
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at this
    push_cast at this
    linarith
  have hpos : ((m : ℝ) + 1 + i) ≠ 0 := by positivity
  rw [show m + i + 1 = m + 1 + i by ring] at h3
  push_cast
  field_simp
  push_cast at h3 ⊢
  nlinarith [h3]

theorem coeff_Up_zero (p i : ℕ) (hp : 1 ≤ p) (hi : p < i) : (Up p).coeff i = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  rw [(coeff_Up_aux m i).1, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  simp

theorem s_inj : Set.InjOn (fun y : ℝ => y + y⁻¹ - 2) (Set.Ioi 1) := by
  intro a ha b hb h
  have ha0 : a ≠ 0 := by have : (1 : ℝ) < a := ha; positivity
  have hb0 : b ≠ 0 := by have : (1 : ℝ) < b := hb; positivity
  have ha' : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
  have hb' : b * b⁻¹ = 1 := mul_inv_cancel₀ hb0
  have h' : a + a⁻¹ - 2 = b + b⁻¹ - 2 := h
  have : (a - b) * (a * b - 1) = 0 := by
    linear_combination (a * b) * h' - b * ha' + a * hb'
  rcases mul_eq_zero.mp this with h0 | h0
  · linarith
  · exfalso
    have : (1 : ℝ) < a := ha
    have : (1 : ℝ) < b := hb
    nlinarith

theorem K2_poly (j : ℕ) :
    (X : Polynomial ℝ) ^ j = Polynomial.C ((-1) ^ j * ((2 * j).choose j : ℝ)) +
      ∑ p ∈ Finset.Icc 1 j, Polynomial.C ((-1) ^ (j - p) * ((2 * j).choose (j - p) : ℝ)) * Up p := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.Infinite.image s_inj (Set.Ioi_infinite (1 : ℝ)))
  rintro _ ⟨y, hy, rfl⟩
  have hy0 : y ≠ 0 := by have : (1 : ℝ) < y := hy; positivity
  simp only [Set.mem_setOf_eq, eval_pow, eval_X, eval_add, eval_C, eval_finset_sum, eval_mul]
  rw [K2_pt y hy0 j]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [eval_Up y hy0 p]

theorem M_coeff (i j : ℕ) (hi : 1 ≤ i) :
    ∑ p ∈ Finset.Icc 1 j, (-1 : ℝ) ^ (j - p) * ((2 * j).choose (j - p) : ℝ) * (Up p).coeff i =
      if i = j then 1 else 0 := by
  have := congrArg (fun q : Polynomial ℝ => q.coeff i) (K2_poly j)
  simp only [coeff_X_pow, coeff_add, finset_sum_coeff, coeff_C_mul, coeff_C] at this
  rw [if_neg (show ¬ (i = 0) from by omega), zero_add] at this
  exact this.symm

theorem M_ident (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
    ∑ p ∈ Finset.Icc i j, (-1 : ℝ) ^ (i + p) * ((2 * (p : ℝ) / (p + i)) * (((p + i).choose (p - i) : ℕ) : ℝ)) *
      ((2 * j).choose (j - p) : ℝ) = if i = j then 1 else 0 := by
  have h := M_coeff i j hi
  have hsub : Finset.Icc i j ⊆ Finset.Icc 1 j := fun x hx => by
    simp only [Finset.mem_Icc] at hx ⊢; omega
  have h2 : ∑ p ∈ Finset.Icc 1 j, (-1 : ℝ) ^ (j - p) * ((2 * j).choose (j - p) : ℝ) * (Up p).coeff i =
      ∑ p ∈ Finset.Icc i j, (-1 : ℝ) ^ (j - p) * ((2 * j).choose (j - p) : ℝ) * (Up p).coeff i := by
    symm
    refine Finset.sum_subset hsub fun p hp hnp => ?_
    simp only [Finset.mem_Icc] at hp hnp
    rw [coeff_Up_zero p i hp.1 (by omega)]; simp
  rw [h2] at h
  have h3 : ∑ p ∈ Finset.Icc i j, (-1 : ℝ) ^ (i + p) * ((2 * (p : ℝ) / (p + i)) * (((p + i).choose (p - i) : ℕ) : ℝ)) *
      ((2 * j).choose (j - p) : ℝ) = (-1 : ℝ) ^ (i + j) *
      ∑ p ∈ Finset.Icc i j, (-1 : ℝ) ^ (j - p) * ((2 * j).choose (j - p) : ℝ) * (Up p).coeff i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_Icc] at hp
    rw [coeff_Up_A p i (by omega) hp.1]
    have : (-1 : ℝ) ^ (i + p) = (-1) ^ (i + j) * (-1) ^ (j - p) := by
      rw [← pow_add, show i + j + (j - p) = (i + p) + 2 * (j - p) by omega, pow_add _ (i + p), pow_mul]; norm_num
    rw [this]; ring
  rw [h3, h]
  split_ifs with hij'
  · subst hij'; rw [← two_mul, pow_mul]; norm_num
  · simp

theorem triple_swap (N : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ p ∈ Finset.Icc 1 N, ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc p N, f p i j =
      ∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.Icc 1 j, ∑ p ∈ Finset.Icc i j, f p i j := by
  have s1 : ∑ p ∈ Finset.Icc 1 N, ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc p N, f p i j =
      ∑ i ∈ Finset.Icc 1 N, ∑ p ∈ Finset.Icc i N, ∑ j ∈ Finset.Icc p N, f p i j :=
    Finset.sum_comm' (by intro p i; simp only [Finset.mem_Icc]; omega)
  have s2 : ∀ i ∈ Finset.Icc 1 N, ∑ p ∈ Finset.Icc i N, ∑ j ∈ Finset.Icc p N, f p i j =
      ∑ j ∈ Finset.Icc i N, ∑ p ∈ Finset.Icc i j, f p i j := fun i _ =>
    Finset.sum_comm' (by intro p j; simp only [Finset.mem_Icc]; omega)
  rw [s1, Finset.sum_congr rfl s2]
  exact Finset.sum_comm' (by intro i j; simp only [Finset.mem_Icc]; omega)

theorem beta_inv (n N : ℕ) (hN : 4 * N ≤ n) (c : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 N, (eCoef n j : ℝ) * c j =
      ∑ p ∈ Finset.Icc 1 N, (beta n p : ℝ) * ((-1) ^ p * ∑ j ∈ Finset.Icc p N,
        (4 : ℝ) ^ (n - 3 * j) * ((2 * j).choose (j - p) : ℝ) * c j) := by
  have hb : ∀ p, (beta n p : ℝ) = ∑ i ∈ Finset.Icc 1 p, (-1 : ℝ) ^ i * (2 * (p : ℝ) / (p + i)) *
      (((p + i).choose (p - i) : ℕ) : ℝ) * (eCoef n i : ℝ) / (4 : ℝ) ^ (n - 3 * i) := by
    intro p; unfold beta; push_cast; rfl
  have e1 : ∀ p, (beta n p : ℝ) * ((-1) ^ p * ∑ j ∈ Finset.Icc p N,
        (4 : ℝ) ^ (n - 3 * j) * ((2 * j).choose (j - p) : ℝ) * c j) =
      ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc p N,
        ((-1 : ℝ) ^ i * (2 * (p : ℝ) / (p + i)) * (((p + i).choose (p - i) : ℕ) : ℝ) * (eCoef n i : ℝ) / (4 : ℝ) ^ (n - 3 * i)) *
        ((-1) ^ p * ((4 : ℝ) ^ (n - 3 * j) * ((2 * j).choose (j - p) : ℝ) * c j)) := by
    intro p
    rw [hb, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun p _ => e1 p]
  rw [triple_swap N (fun p i j => ((-1 : ℝ) ^ i * (2 * (p : ℝ) / (p + i)) * (((p + i).choose (p - i) : ℕ) : ℝ) * (eCoef n i : ℝ) / (4 : ℝ) ^ (n - 3 * i)) *
        ((-1) ^ p * ((4 : ℝ) ^ (n - 3 * j) * ((2 * j).choose (j - p) : ℝ) * c j)))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_Icc.mp hj
  have e2 : ∀ i ∈ Finset.Icc 1 j, ∑ p ∈ Finset.Icc i j,
      ((-1 : ℝ) ^ i * (2 * (p : ℝ) / (p + i)) * (((p + i).choose (p - i) : ℕ) : ℝ) * (eCoef n i : ℝ) / (4 : ℝ) ^ (n - 3 * i)) *
        ((-1) ^ p * ((4 : ℝ) ^ (n - 3 * j) * ((2 * j).choose (j - p) : ℝ) * c j)) =
      ((eCoef n i : ℝ) * c j * (4 : ℝ) ^ (n - 3 * j) / (4 : ℝ) ^ (n - 3 * i)) * (if i = j then 1 else 0) := by
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    rw [← M_ident i j hi'.1 hi'.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pow_add]
    ring
  rw [Finset.sum_congr rfl e2, Finset.sum_eq_single j]
  · simp
  · intro i _ hne
    simp [hne]
  · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hj'.1, le_refl _⟩) h

end AlgPart

theorem reindex4 (n N : ℕ) (hN : N = n / 4) (f : ℕ → ℝ) (hf : ∀ r, r % 4 ≠ n % 4 → f r = 0) :
    ∑ r ∈ Finset.range (2 * n + 1), f r = ∑ t ∈ Finset.range (2 * N + 1), f (n - 4 * N + 4 * t) := by
  have hinj : Set.InjOn (fun t : ℕ => n - 4 * N + 4 * t) (Finset.range (2 * N + 1) : Set ℕ) := by
    intro a _ b _ h; simp only at h; omega
  rw [← Finset.sum_image (f := f) (g := fun t : ℕ => n - 4 * N + 4 * t) hinj]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro r hr
    simp only [Finset.mem_image, Finset.mem_range] at hr ⊢
    obtain ⟨t, ht, rfl⟩ := hr
    omega
  · intro r hr hnr
    apply hf
    intro hmod
    apply hnr
    simp only [Finset.mem_image, Finset.mem_range] at hr ⊢
    exact ⟨(r - (n - 4 * N)) / 4, by omega, by omega⟩

section Pipe
open Polynomial

theorem eval_Pm (n : ℕ) (hn : 4 ≤ n) (ψ : Op n) (hz : ∀ r, r % 4 ≠ n % 4 → sFun n r ψ = 0)
    (x : ℝ) (hx : 0 < x) :
    (Tpoly n ψ).eval x = x ^ n * ((C (sFun n n ψ) + ∑ k ∈ Finset.Icc 1 (n / 4), C (sFun n (n - 4 * k) ψ) * Up k).eval
      (x ^ 4 + (x ^ 4)⁻¹ - 2)) := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  rw [Tpoly_eval, reindex4 n (n / 4) rfl (fun r => sFun n r ψ * x ^ r)
    (fun r hr => by simp [hz r hr]),
    split_center (fun t => sFun n (n - 4 * (n / 4) + 4 * t) ψ * x ^ (n - 4 * (n / 4) + 4 * t)) (n / 4)]
  simp only [eval_add, eval_C, eval_finset_sum, eval_mul]
  rw [show n - 4 * (n / 4) + 4 * (n / 4) = n by omega, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Icc.mp hk
    have e1 : n - 4 * (n / 4) + 4 * (n / 4 - k) = n - 4 * k := by omega
    have e2 : n - 4 * (n / 4) + 4 * (n / 4 + k) = n + 4 * k := by omega
    have e3 : sFun n (n + 4 * k) ψ = sFun n (n - 4 * k) ψ := by
      have := Tpoly_palin n ψ (n - 4 * k) (by omega)
      rw [show 2 * n - (n - 4 * k) = n + 4 * k by omega] at this
      exact this
    rw [e1, e2, e3, eval_Up _ (by positivity) k]
    have h4 : x ^ n = x ^ (n - 4 * k) * (x ^ 4) ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have h5 : x ^ (n + 4 * k) = x ^ n * (x ^ 4) ^ k := by rw [pow_add, pow_mul]
    have h6 : x ^ (n - 4 * k) = x ^ n * ((x ^ 4)⁻¹) ^ k := by
      rw [h4, mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity)]; simp
    rw [h5, h6]
    ring
end Pipe


section Pipe2
open Polynomial

def wmap (x : ℝ) : ℝ := -((1 - x) ^ 2 / (1 + x) ^ 2)

theorem wmap_inj : Set.InjOn wmap (Set.Ioo (0 : ℝ) 1) := by
  intro a ha b hb h
  have ha1 := ha.1; have ha2 := ha.2; have hb1 := hb.1; have hb2 := hb.2
  unfold wmap at h
  have hpa : (1 + a) ^ 2 ≠ 0 := by positivity
  have hpb : (1 + b) ^ 2 ≠ 0 := by positivity
  have h2 : (1 - a) ^ 2 / (1 + a) ^ 2 = (1 - b) ^ 2 / (1 + b) ^ 2 := by linarith
  rw [div_eq_div_iff hpa hpb] at h2
  have h3 : ((1 - a) * (1 + b) - (1 - b) * (1 + a)) * ((1 - a) * (1 + b) + (1 - b) * (1 + a)) = 0 := by
    linear_combination h2
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · nlinarith [mul_pos (sub_pos.mpr ha2) (by linarith : (0:ℝ) < 1 + b), mul_pos (sub_pos.mpr hb2) (by linarith : (0:ℝ) < 1 + a)]

theorem term_eq16 (n j : ℕ) (hj : 4 * j ≤ n) (x : ℝ) (hx : 0 < x) :
    (1 + wmap x) ^ (n - 4 * j) * (wmap x * (1 - wmap x) ^ 2) ^ j * (1 + x) ^ (2 * n) =
      x ^ n * (4 : ℝ) ^ (n - 3 * j) * (-1) ^ j * (x ^ 4 + (x ^ 4)⁻¹ - 2) ^ j := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  set u : ℝ := (1 + x) ^ 2 with hu
  have hu0 : u ≠ 0 := by positivity
  clear_value u
  have h1 : 1 + wmap x = 4 * x / u := by unfold wmap; rw [hu]; field_simp; ring
  have h2 : 1 - wmap x = 2 * (1 + x ^ 2) / u := by unfold wmap; rw [hu]; field_simp; ring
  have h3 : wmap x * (1 - wmap x) ^ 2 * u ^ 3 = -4 * (1 - x) ^ 2 * (1 + x ^ 2) ^ 2 := by
    rw [h2]; unfold wmap; rw [hu]; field_simp; ring
  obtain ⟨a, ha⟩ : ∃ a, n - 4 * j = a := ⟨_, rfl⟩
  have hn : n = a + 4 * j := by omega
  have hn3 : n - 3 * j = a + j := by omega
  have e1 : (1 + wmap x) ^ a * u ^ a = (4 * x) ^ a := by
    rw [h1, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hu0)]
  have e2 : (wmap x * (1 - wmap x) ^ 2) ^ j * u ^ (3 * j) = (-4 * (1 - x) ^ 2 * (1 + x ^ 2) ^ 2) ^ j := by
    calc _ = (wmap x * (1 - wmap x) ^ 2 * u ^ 3) ^ j := by
          rw [pow_mul u 3 j, ← mul_pow]
      _ = _ := by rw [h3]
  have e3 : (1 + x) ^ (2 * n) = u ^ a * u ^ (3 * j) * u ^ j := by
    rw [hu, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have e4 : (-4 * (1 - x) ^ 2 * (1 + x ^ 2) ^ 2) ^ j * u ^ j = (-4 * (1 - x ^ 4) ^ 2) ^ j := by
    rw [← mul_pow, hu]; congr 1; ring
  have e5 : (1 - x ^ 4) ^ 2 = (x ^ 4 + (x ^ 4)⁻¹ - 2) * x ^ 4 := by
    have : x ^ 4 * (x ^ 4)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    linear_combination (-1 : ℝ) * this
  rw [ha, e3]
  calc (1 + wmap x) ^ a * (wmap x * (1 - wmap x) ^ 2) ^ j * (u ^ a * u ^ (3 * j) * u ^ j)
      = ((1 + wmap x) ^ a * u ^ a) * ((wmap x * (1 - wmap x) ^ 2) ^ j * u ^ (3 * j)) * u ^ j := by ring
    _ = (4 * x) ^ a * ((-4 * (1 - x) ^ 2 * (1 + x ^ 2) ^ 2) ^ j * u ^ j) := by rw [e1, e2]; ring
    _ = (4 * x) ^ a * (-4 * (1 - x ^ 4) ^ 2) ^ j := by rw [e4]
    _ = (4 * x) ^ a * (-4 * ((x ^ 4 + (x ^ 4)⁻¹ - 2) * x ^ 4)) ^ j := by rw [e5]
    _ = _ := by
      rw [hn3, hn, show (-4 * ((x ^ 4 + (x ^ 4)⁻¹ - 2) * x ^ 4) : ℝ) = (-1) * 4 * x ^ 4 * (x ^ 4 + (x ^ 4)⁻¹ - 2) by ring]
      simp only [mul_pow, pow_add, ← pow_mul]
      ring

end Pipe2


section Pipe3
open Polynomial

theorem main_gen (n : ℕ) (hn : 4 ≤ n) (ψ : Op n) (hz : ∀ r, r % 4 ≠ n % 4 → sFun n r ψ = 0)
    (hB0 : sectorPurity n 0 ψ = 1) :
    ∃ c : ℕ → ℝ, c 0 = 1 ∧ genB n ψ = ∑ j ∈ Finset.range (n / 4 + 1), Polynomial.C (c j) *
        (1 + Polynomial.X) ^ (n - 4 * j) * (Polynomial.X * (1 - Polynomial.X) ^ 2) ^ j := by
  set N := n / 4 with hN
  set Pm : Polynomial ℝ := C (sFun n n ψ) + ∑ k ∈ Finset.Icc 1 N, C (sFun n (n - 4 * k) ψ) * Up k with hPm
  have hdeg : Pm.natDegree < N + 1 := by
    have : Pm.natDegree ≤ N := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hPm, coeff_add, finsetSum_coeff, coeff_C, if_neg (by omega), zero_add]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := Finset.mem_Icc.mp hk
      rw [coeff_C_mul, coeff_Up_zero k j hk'.1 (by omega)]; simp
    omega
  have hcoef0 : Pm.coeff 0 = (4 : ℝ) ^ n := by
    have h1 := eval_Pm n hn ψ hz 1 one_pos
    rw [Tpoly_eval'] at h1
    have h2 : ∑ ℓ ∈ Finset.range (n + 1), sectorPurity n ℓ ψ *
        ((-(1 - (1 : ℝ)) ^ 2) ^ ℓ * ((1 + 1) ^ 2) ^ (n - ℓ)) = (4 : ℝ) ^ n := by
      rw [Finset.sum_eq_single 0]
      · simp [hB0]; norm_num
      · intro ℓ _ hℓ; simp [hℓ]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [h2] at h1
    rw [coeff_zero_eq_eval_zero]
    rw [one_pow, one_mul] at h1
    have : (1 : ℝ) ^ 4 + ((1 : ℝ) ^ 4)⁻¹ - 2 = 0 := by norm_num
    rw [this] at h1
    exact h1.symm
  refine ⟨fun j => Pm.coeff j * (-1) ^ j / (4 : ℝ) ^ (n - 3 * j), ?_, ?_⟩
  · simp [hcoef0]
  · apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.Infinite.image wmap_inj (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)))
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    simp only [Set.mem_setOf_eq]
    have hu : (1 + x) ^ (2 * n) ≠ 0 := by positivity
    refine mul_right_cancel₀ hu ?_
    -- LHS
    have eL : (genB n ψ).eval (wmap x) * (1 + x) ^ (2 * n) = (Tpoly n ψ).eval x := by
      rw [Tpoly_eval']
      unfold genB
      simp only [eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hl : ℓ ≤ n := by simpa [Nat.lt_succ_iff] using hℓ
      have : (1 + x) ^ (2 * n) = ((1 + x) ^ 2) ^ ℓ * ((1 + x) ^ 2) ^ (n - ℓ) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
      rw [this]
      unfold wmap
      have hp : ((1 + x) ^ 2) ^ ℓ ≠ 0 := by positivity
      calc sectorPurity n ℓ ψ * (-((1 - x) ^ 2 / (1 + x) ^ 2)) ^ ℓ * (((1 + x) ^ 2) ^ ℓ * ((1 + x) ^ 2) ^ (n - ℓ))
          = sectorPurity n ℓ ψ * ((-((1 - x) ^ 2 / (1 + x) ^ 2)) ^ ℓ * ((1 + x) ^ 2) ^ ℓ) * ((1 + x) ^ 2) ^ (n - ℓ) := by ring
        _ = _ := by
          rw [← mul_pow, show -((1 - x) ^ 2 / (1 + x) ^ 2) * (1 + x) ^ 2 = -(1 - x) ^ 2 by field_simp]
          ring
    have eR : (∑ j ∈ Finset.range (N + 1), Polynomial.C (Pm.coeff j * (-1) ^ j / (4 : ℝ) ^ (n - 3 * j)) *
        (1 + Polynomial.X) ^ (n - 4 * j) * (Polynomial.X * (1 - Polynomial.X) ^ 2) ^ j).eval (wmap x) *
        (1 + x) ^ (2 * n) = (Tpoly n ψ).eval x := by
      rw [eval_Pm n hn ψ hz x hx0, eval_eq_sum_range' hdeg]
      simp only [eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one, eval_sub, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : 4 * j ≤ n := by have := Finset.mem_range.mp hj; omega
      have := term_eq16 n j hj' x hx0
      have h4 : (4 : ℝ) ^ (n - 3 * j) ≠ 0 := by positivity
      calc Pm.coeff j * (-1) ^ j / (4 : ℝ) ^ (n - 3 * j) * (1 + wmap x) ^ (n - 4 * j) * (wmap x * (1 - wmap x) ^ 2) ^ j * (1 + x) ^ (2 * n)
          = Pm.coeff j * (-1) ^ j / (4 : ℝ) ^ (n - 3 * j) * ((1 + wmap x) ^ (n - 4 * j) * (wmap x * (1 - wmap x) ^ 2) ^ j * (1 + x) ^ (2 * n)) := by ring
        _ = _ := by
          rw [this]
          have hm : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
          have hd : (4 : ℝ) ^ (n - 3 * j) / (4 : ℝ) ^ (n - 3 * j) = 1 := div_self h4
          calc _ = (Pm.coeff j * (x ^ 4 + (x ^ 4)⁻¹ - 2) ^ j * x ^ n) * ((-1 : ℝ) ^ j * (-1) ^ j) *
                ((4 : ℝ) ^ (n - 3 * j) / (4 : ℝ) ^ (n - 3 * j)) := by ring
            _ = _ := by rw [hm, hd]; ring
    rw [eL, ← eR]
end Pipe3


section Final
open Polynomial

theorem ecoef_real (n j : ℕ) : ((eCoef n j : ℤ) : ℝ) =
    (((1 + X) ^ (n - 4 * j) * (1 - X) ^ (2 * j) : ℝ[X])).coeff (n / 2 - j) := by
  unfold eCoef
  have : (((1 + X) ^ (n - 4 * j) * (1 - X) ^ (2 * j) : ℤ[X])).map (Int.castRingHom ℝ) =
      ((1 + X) ^ (n - 4 * j) * (1 - X) ^ (2 * j) : ℝ[X]) := by
    simp [Polynomial.map_mul, Polynomial.map_pow]
  rw [← this, coeff_map]; rfl

theorem sectorPurity_zero (n : ℕ) (ψ : Op n) (hψ : IsFixedParityPure n ψ) : sectorPurity n 0 ψ = 1 := by
  obtain ⟨⟨v, hv, rfl⟩, _⟩ := hψ
  have h := sectorPurity_phase n 0 v
  have hv' : star v ⬝ᵥ v = 1 := hv
  have : ((sectorPurity n 0 (proj v) : ℝ) : ℂ) = 1 := by
    rw [pow_zero, one_mul] at h
    rw [h]
    simp [majProd, hv']
  exact_mod_cast this

theorem main16 (n : ℕ) (hn : 4 ≤ n) (ψ : Op n) (hψ : IsFixedParityPure n ψ) :
    sectorPurity n (n / 2) ψ - (n.choose (n / 2) : ℝ) =
      ∑ p ∈ Finset.Icc 1 (n / 4), (beta n p : ℝ) * sFun n (n - 4 * p) ψ := by
  obtain ⟨c, hc0, hc⟩ := main_gen n hn ψ (fun r hr => sFun_zero n r hr ψ hψ) (sectorPurity_zero n ψ hψ)
  have hm : n / 2 ≤ n := Nat.div_le_self _ _
  have hB : (genB n ψ).coeff (n / 2) = sectorPurity n (n / 2) ψ := by
    unfold genB
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single (n / 2)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hGc : (genB n ψ).coeff (n / 2) = ∑ j ∈ Finset.range (n / 4 + 1), (eCoef n j : ℝ) * c j := by
    rw [hc, finsetSum_coeff]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have e : (C (c j) * (1 + X) ^ (n - 4 * j) * (X * (1 - X) ^ 2) ^ j : ℝ[X]) =
        C (c j) * (X ^ j * ((1 + X) ^ (n - 4 * j) * (1 - X) ^ (2 * j))) := by
      rw [mul_pow, ← pow_mul]; ring
    rw [e, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), ecoef_real]
    ring
  have hsplit : ∑ j ∈ Finset.range (n / 4 + 1), (eCoef n j : ℝ) * c j =
      (n.choose (n / 2) : ℝ) + ∑ j ∈ Finset.Icc 1 (n / 4), (eCoef n j : ℝ) * c j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), hc0]
    have : (eCoef n 0 : ℝ) = (n.choose (n / 2) : ℝ) := by
      rw [ecoef_real]; simp [coeff_one_add_X_pow]
    rw [this, mul_one]
    congr 1
  have hS : ∀ p ∈ Finset.Icc 1 (n / 4), sFun n (n - 4 * p) ψ = (-1 : ℝ) ^ p * ∑ j ∈ Finset.Icc p (n / 4),
      (4 : ℝ) ^ (n - 3 * j) * ((2 * j).choose (j - p) : ℝ) * c j := fun p hp =>
    main n hn ψ hψ c hc0 hc p (Finset.mem_Icc.mp hp).1 (Finset.mem_Icc.mp hp).2
  rw [Finset.sum_congr rfl fun p hp => by rw [hS p hp], ← beta_inv n (n / 4) (by omega) c, ← hB, hGc, hsplit]
  ring
end Final

end WitnessExpansion

theorem solution (n : ℕ) (hn : 4 ≤ n) (ψ : FermiCap.Gaussian.Op n) (hψ : WitnessExpansion.IsFixedParityPure n ψ) :
    WitnessExpansion.sectorPurity n (n / 2) ψ - (n.choose (n / 2) : ℝ) =
      ∑ p ∈ Finset.Icc 1 (n / 4), (WitnessExpansion.beta n p : ℝ) * WitnessExpansion.sFun n (n - 4 * p) ψ :=
  WitnessExpansion.main16 n hn ψ hψ
