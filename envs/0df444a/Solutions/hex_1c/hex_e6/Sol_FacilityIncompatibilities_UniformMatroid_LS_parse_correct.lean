-- Prove2me | solution 1 for FacilityIncompatibilities.UniformMatroid.LS.parse_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:00:37.113316+00:00
-- url     : https://prove2.me/submissions/46ec924b-9538-468b-adc4-f863cf8d9169

import Definitions.hex_14.hex_3e.Def_FacilityIncompatibilities_UniformMatroid_LSAlgo
set_option autoImplicit false
namespace FacilityIncompatibilities.UniformMatroid.LS.ParseP
open QuantumHMMR
theorem natCode_zero : natCode 0 = [false] := by rw [natCode]
theorem natCode_succ (k : ℕ) : natCode (k+1) = true :: ((k + 1) % 2 == 1) :: natCode ((k + 1) / 2) := by
  rw [natCode]
theorem readNat_natCode (k : ℕ) (rest : List Bool) : readNat (natCode k ++ rest) = (k, rest) := by
  induction k using Nat.strong_induction_on generalizing rest with
  | _ k ih =>
    cases k with
    | zero => rw [natCode_zero]; rfl
    | succ k =>
      rw [natCode_succ]
      simp only [List.cons_append, readNat]
      rw [ih ((k+1)/2) (by omega) rest]
      simp only [Prod.mk.injEq, and_true]
      by_cases h : (k+1) % 2 = 1
      · simp [h]; omega
      · have h0 : (k+1) % 2 = 0 := by omega
        simp [h0]; omega
theorem natCode_length_pos (k : ℕ) : 1 ≤ (natCode k).length := by
  cases k with
  | zero => rw [natCode_zero]; simp
  | succ k => rw [natCode_succ]; simp
theorem ratCode_length (q : ℚ) : 3 ≤ (ratCode q).length := by
  unfold ratCode
  have := natCode_length_pos q.num.natAbs
  have := natCode_length_pos q.den
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega
theorem readRat_ratCode (q : ℚ) (rest : List Bool) :
    readRat (ratCode q ++ rest) = ((decide (q < 0), q.num.natAbs, q.den), rest) := by
  unfold readRat ratCode
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.headD_cons, List.tail_cons]
  rw [readNat_natCode, readNat_natCode]
def rtrip (q : ℚ) : Bool × ℕ × ℕ := (decide (q < 0), q.num.natAbs, q.den)
theorem iter_rats (qs : List ℚ) (acc : List (Bool × ℕ × ℕ)) (rest : List Bool) :
    (fun (st : List (Bool × ℕ × ℕ) × List Bool) =>
      let r := readRat st.2
      (st.1 ++ [r.1], r.2))^[qs.length] (acc, qs.flatMap ratCode ++ rest) =
      (acc ++ qs.map rtrip, rest) := by
  induction qs generalizing acc with
  | nil => simp
  | cons q qs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [List.flatMap_cons, List.append_assoc]
    rw [readRat_ratCode]
    rw [ih]
    simp [rtrip]
theorem readRats_eq (qs : List ℚ) (rest : List Bool) :
    readRats qs.length (qs.flatMap ratCode ++ rest) = (qs.map rtrip, rest) := by
  unfold readRats
  rw [iter_rats]; simp
theorem flatMap_const_len {α β : Type*} (l : List α) (f : α → List β) (N : ℕ)
    (hf : ∀ a, (f a).length = N) : (l.flatMap f).length = l.length * N := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, hf, ih]; ring
theorem flatMap_getElem?_const {α β : Type*} (l : List α) (f : α → List β) (N : ℕ)
    (hf : ∀ a, (f a).length = N) (a b : ℕ) (ha : a < l.length) (hb : b < N) :
    (l.flatMap f)[a * N + b]? = (f l[a])[b]? := by
  induction l generalizing a with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.flatMap_cons]
    cases a with
    | zero =>
      simp only [zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [hf]; exact hb)]
    | succ a =>
      rw [List.getElem?_append_right (by rw [hf]; nlinarith)]
      simp only [List.getElem_cons_succ, hf]
      have : (a + 1) * N + b - N = a * N + b := by rw [Nat.succ_mul]; omega
      rw [this]
      exact ih a (by simpa using ha)
theorem flatMap_len_ge {α β : Type*} (l : List α) (f : α → List β)
    (hf : ∀ a, 1 ≤ (f a).length) : l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; have := hf x; omega
def qsOf (E : EncodedInstance) : List ℚ :=
  (List.finRange (E.n + E.m)).flatMap fun a => (List.finRange (E.n + E.m)).map fun b =>
    E.d (finSumFinEquiv.symm a) (finSumFinEquiv.symm b)
theorem qsOf_length (E : EncodedInstance) : (qsOf E).length = (E.n + E.m) * (E.n + E.m) := by
  unfold qsOf; rw [flatMap_const_len _ _ (E.n + E.m) (by intro a; simp)]; simp
theorem encode_eq (E : EncodedInstance) : encode E =
    QuantumHMMR.natCode E.n ++ (QuantumHMMR.natCode E.m ++ ((qsOf E).flatMap ratCode ++ ratCode E.f)) := by
  unfold encode qsOf
  simp only [List.append_assoc, List.flatMap_assoc, List.flatMap_map]
theorem qsOf_entry (E : EncodedInstance) (j : Fin E.n) (i : Fin E.m) :
    (qsOf E)[j.val * (E.n + E.m) + (E.n + i.val)]? = some (E.d (Sum.inl j) (Sum.inr i)) := by
  unfold qsOf
  rw [flatMap_getElem?_const _ _ (E.n + E.m) (by intro a; simp) _ _ (by simp; omega) (by omega)]
  simp only [List.getElem_finRange, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simp)]
  simp only [List.getElem_finRange, Option.map_some]
  have hA : ∀ x : Fin (E.n + E.m), (x : ℕ) = j → finSumFinEquiv.symm x = Sum.inl j := by
    intro x hx; rw [show x = Fin.castAdd E.m j from Fin.ext hx]; simp
  have hB : ∀ x : Fin (E.n + E.m), (x : ℕ) = E.n + i → finSumFinEquiv.symm x = Sum.inr i := by
    intro x hx; rw [show x = Fin.natAdd E.n i from Fin.ext hx]; simp
  rw [hA _ (by simp), hB _ (by simp)]
def LF (E : EncodedInstance) : ℕ := (((qsOf E).map rtrip).map (fun q => q.2.2)).prod * E.f.den
def distF (E : EncodedInstance) : List ℕ :=
  (List.range E.n).flatMap fun j => (List.range E.m).map fun i =>
    (((qsOf E).map rtrip).getD (j * (E.n + E.m) + (E.n + i)) (false, 0, 1)).2.1 *
      (LF E / (((qsOf E).map rtrip).getD (j * (E.n + E.m) + (E.n + i)) (false, 0, 1)).2.2)
theorem parse_eq (E : EncodedInstance) :
    parseInput (encode E) = (E.n, E.m, distF E, E.f.num.natAbs * (LF E / E.f.den)) := by
  have hw := encode_eq E
  have hq : (qsOf E).length ≤ ((qsOf E).flatMap ratCode).length :=
    flatMap_len_ge _ _ (fun q => le_trans (by norm_num) (ratCode_length q))
  have hlen : (E.n + E.m) * (E.n + E.m) ≤ (encode E).length := by
    rw [hw]; simp only [List.length_append]; rw [qsOf_length] at hq; omega
  have hN : E.n + E.m ≤ (E.n + E.m) * (E.n + E.m) := Nat.le_mul_self _
  have h1 : min E.n (encode E).length = E.n := by omega
  have h2 : min E.m (encode E).length = E.m := by omega
  have h3 : min ((E.n + E.m) * (E.n + E.m)) (encode E).length = (qsOf E).length := by
    rw [qsOf_length]; omega
  unfold parseInput
  simp only []
  rw [hw] at h1 h2 h3
  rw [hw, readNat_natCode, readNat_natCode]
  simp only []
  rw [h1, h2, h3, readRats_eq]
  simp only []
  rw [show ratCode E.f = ratCode E.f ++ [] by simp, readRat_ratCode]
  rfl
theorem LF_pos (E : EncodedInstance) : 0 < LF E := by
  unfold LF
  apply Nat.mul_pos _ E.f.den_pos
  apply List.prod_pos
  intro a ha
  simp only [List.map_map, List.mem_map, Function.comp_apply, rtrip] at ha
  obtain ⟨q, -, rfl⟩ := ha
  exact q.den_pos
theorem den_dvd_LF (E : EncodedInstance) (q : ℚ) (hq : q ∈ qsOf E) : q.den ∣ LF E := by
  unfold LF
  apply Dvd.dvd.mul_right
  apply List.dvd_prod
  simp only [List.map_map, List.mem_map, Function.comp_apply, rtrip]
  exact ⟨q, hq, rfl⟩
theorem cast_scaled (q : ℚ) (L : ℕ) (h : q.den ∣ L) :
    ((q.num.natAbs * (L / q.den) : ℕ) : ℚ) = L * |q| := by
  rw [Nat.cast_mul, Nat.cast_div h (by exact_mod_cast q.den_ne_zero)]
  conv_rhs => rw [← Rat.num_div_den q]
  rw [abs_div]
  simp only [Nat.cast_natAbs, Int.cast_abs]
  rw [abs_of_pos (by exact_mod_cast q.den_pos : (0:ℚ) < q.den)]
  field_simp
end FacilityIncompatibilities.UniformMatroid.LS.ParseP
namespace FacilityIncompatibilities.UniformMatroid.LS
open ParseP in
theorem parse_correct (E : EncodedInstance) :
    ∃ L : ℕ, 0 < L ∧
      (parseInput (encode E)).1 = E.n ∧ (parseInput (encode E)).2.1 = E.m ∧
      (parseInput (encode E)).2.2.1.length = E.n * E.m ∧
      (∀ (j : Fin E.n) (i : Fin E.m),
        ((parseInput (encode E)).2.2.1.getD (j.val * E.m + i.val) 0 : ℚ) =
          L * |E.d (Sum.inl j) (Sum.inr i)|) ∧
      ((parseInput (encode E)).2.2.2 : ℚ) = L * |E.f| := by
  refine ⟨LF E, LF_pos E, ?_⟩
  rw [parse_eq]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · unfold distF
    rw [flatMap_const_len _ _ E.m (by intro a; simp)]
    simp
  · intro j i
    unfold distF
    rw [List.getD_eq_getElem?_getD,
      flatMap_getElem?_const _ _ E.m (by intro a; simp) _ _ (by simp) i.isLt]
    simp only [List.getElem_range, List.getElem?_map, List.getElem?_range i.isLt, Option.map_some,
      Option.getD_some]
    have he : ((qsOf E).map rtrip).getD (j.val * (E.n + E.m) + (E.n + i.val)) (false, 0, 1) =
        rtrip (E.d (Sum.inl j) (Sum.inr i)) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, qsOf_entry]
      rfl
    rw [he]
    apply cast_scaled
    apply den_dvd_LF
    exact List.mem_of_getElem? (qsOf_entry E j i)
  · exact cast_scaled E.f (LF E) (dvd_mul_left _ _)
end FacilityIncompatibilities.UniformMatroid.LS
open FacilityIncompatibilities.UniformMatroid FacilityIncompatibilities.UniformMatroid.LS
theorem solution (E : EncodedInstance) :
    ∃ L : ℕ, 0 < L ∧
      (parseInput (encode E)).1 = E.n ∧ (parseInput (encode E)).2.1 = E.m ∧
      (parseInput (encode E)).2.2.1.length = E.n * E.m ∧
      (∀ (j : Fin E.n) (i : Fin E.m),
        ((parseInput (encode E)).2.2.1.getD (j.val * E.m + i.val) 0 : ℚ) =
          L * |E.d (Sum.inl j) (Sum.inr i)|) ∧
      ((parseInput (encode E)).2.2.2 : ℚ) = L * |E.f| := by
  apply FacilityIncompatibilities.UniformMatroid.LS.parse_correct <;> assumption
