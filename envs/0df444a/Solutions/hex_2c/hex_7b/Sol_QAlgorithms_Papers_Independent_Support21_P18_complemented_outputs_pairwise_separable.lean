-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support21.P18.complemented_outputs_pairwise_separable
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T14:57:16.523227+00:00
-- url     : https://prove2.me/submissions/333b561b-2725-4d81-a715-3c566e78cf8c

import Definitions.hex_13.hex_19.Def_QAlgorithms_Papers_Independent_Support21_P18
noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Support21.P18

open MeasureTheory Filter

open scoped ComplexConjugate Matrix ComplexOrder Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

namespace Anti
open Finset Matrix
abbrev Ket := EuclideanSpace ℂ (Fin 2)
variable {L : ℕ}
def orth (u v : Ket) : Prop :=
  ∀ p q : Bool, (∑ b : Bool, (if p then v else u) (bitIndex b) *
    conj ((if q then v else u) (bitIndex b))) = if p = q then 1 else 0

lemma basis (u : Ket) (hu : IsState u) : orth u (theta u) ∧ orth (theta u) u := by
  have h : u 0 * conj (u 0) + u 1 * conj (u 1) = 1 := by
    have m := EuclideanSpace.norm_sq_eq u
    rw [show ‖u‖ = 1 from hu,one_pow,Fin.sum_univ_two] at m
    rw [Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add,
        Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,← m,Complex.ofReal_one]
  constructor <;> intro p q <;> cases p <;> cases q <;>
    simp [theta,bitIndex] <;> first | (ring; done) | linear_combination h

def tile (u v : Ket) (S : Finset (Fin L)) (i : Fin L) := if i ∈ S then v else u
def word (u v : Ket) (S : Finset (Fin L)) (x : Qubits L) :=
  ∏ i, tile u v S i (bitIndex (x i))

lemma localInner {u v : Ket} (o : orth u v) (S T : Finset (Fin L)) (i : Fin L) :
    (∑ b, tile u v S i (bitIndex b) * conj (tile u v T i (bitIndex b))) =
      if (i ∈ S ↔ i ∈ T) then 1 else 0 := by
  simpa [tile] using o (decide (i ∈ S)) (decide (i ∈ T))

lemma innerWord {u v : Ket} (o : orth u v) (S T : Finset (Fin L)) :
    (∑ x, word u v S x * conj (word u v T x)) = if S = T then 1 else 0 := by
  simp only [word, map_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin L => Bool)
    (fun i b => tile u v S i (bitIndex b) * conj (tile u v T i (bitIndex b)))]
  simp only [localInner o]
  split_ifs with e
  · simp [e]
  · obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.ext e)
    exact prod_eq_zero (mem_univ i) (if_neg hi)

def D (L j : ℕ) := powersetCard j (univ : Finset (Fin L))
def w (L j : ℕ) : ℂ := (Real.sqrt (Nat.choose L j : ℝ) : ℂ)⁻¹

lemma expand (u v : Ket) (j : ℕ) (x : Qubits L) :
    braceKet L j u v x = w L j * ∑ S ∈ D L j, word u v S x := by
  have hf : D L j = univ.filter (fun S : Finset (Fin L) => S.card = j) := by
    ext; simp [D]
  rw [hf,sum_filter]
  have h (S : Finset (Fin L)) (i : Fin L) : tile u v S i (bitIndex (x i)) = if i ∈ S then v (bitIndex (x i)) else u (bitIndex (x i)) := by unfold tile; split <;> rfl
  simp only [braceKet,word,w,h]

lemma normw (j : ℕ) (hj : j ≤ L) : w L j * conj (w L j) * (D L j).card = 1 := by
  have hp : 0 < (L.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  simp only [D,card_powersetCard,card_univ,Fintype.card_fin,w,map_inv₀,Complex.conj_ofReal]
  rw [← mul_inv,← sq,← Complex.ofReal_pow,Real.sq_sqrt hp.le,Complex.ofReal_natCast,
    inv_mul_cancel₀ (by exact_mod_cast Nat.choose_pos hj |>.ne')]
lemma con {I J X : Type} [Fintype X] (s : Finset I) (t : Finset J)
    (a b : ℂ) (f : I → X → ℂ) (g : J → X → ℂ) :
    (∑ x, (a * ∑ i ∈ s, f i x) * conj (b * ∑ j ∈ t, g j x)) =
    a * conj b * ∑ i ∈ s, ∑ j ∈ t, ∑ x, f i x * conj (g j x) := by
  simp only [map_mul,map_sum]
  rw [show (∑ x, a * (∑ i ∈ s, f i x) * (conj b * ∑ j ∈ t, conj (g j x))) =
    a * conj b * ∑ x, (∑ i ∈ s, f i x) * (∑ j ∈ t, conj (g j x)) by
      rw [Finset.mul_sum]; exact sum_congr rfl fun x _ => by ring]
  congr 1
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]

lemma braket {u v : Ket} (o : orth u v) {j k : ℕ} (hj : j ≤ L) :
    (∑ x, braceKet L j u v x * conj (braceKet L k u v x)) = if j = k then 1 else 0 := by
  simp only [expand]
  rw [con (D L j) (D L k) _ _ (word u v) (word u v)]
  simp only [innerWord o]
  split_ifs with e
  · subst k
    rw [show (∑ i ∈ D L j, ∑ t ∈ D L j, if i = t then (1:ℂ) else 0) = (D L j).card by
      simp [sum_ite_eq]]
    exact normw j hj
  · have hd : ∀ i ∈ D L j, i ∉ D L k := by simp [D]; grind
    simp [sum_ite_eq]
    exact Or.inr (Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_left.mpr hd))

def outer (a b : Ket) (S : Finset (Fin L)) (i j : Fin L) (x : Fin 2 × Fin 2) :=
    tile a b S i x.1 * tile a b S j x.2

def away (S : Finset (Fin L)) (i j : Fin L) := (S.erase i).erase j

lemma twoSite {u v : Ket} (o : orth u v) (S T : Finset (Fin L)) (i j : Fin L)
    (hij : i ≠ j) (a b : Fin 2 × Fin 2) :
    (∑ x, if bitIndex (x i) = a.1 ∧ bitIndex (x j) = a.2 then word u v S x *
      conj (word u v T (Function.update (Function.update x i (decide (b.1 = 1))) j
         (decide (b.2 = 1)))) else 0) =
    if away S i j = away T i j then outer u v S i j a * conj (outer u v T i j b) else 0 := by
  let g := fun k r s d => if bitIndex d = r then
      tile u v S k r * conj (tile u v T k s) else 0
  let f := fun k d => if k = i then g i a.1 b.1 d else if k = j then g j a.2 b.2 d
    else tile u v S k (bitIndex d) * conj (tile u v T k (bitIndex d))
  have hb (c : Fin 2) : bitIndex (decide (c = 1)) = c := by fin_cases c <;> decide
  have hx (x : Qubits L) : (if bitIndex (x i) = a.1 ∧ bitIndex (x j) = a.2 then word u v S x *
      conj (word u v T (Function.update (Function.update x i (decide (b.1 = 1))) j
         (decide (b.2 = 1)))) else 0) = ∏ k, f k (x k) := by
    by_cases ha : bitIndex (x i) = a.1
    · by_cases he : bitIndex (x j) = a.2
      · rw [if_pos ⟨ha,he⟩,word,word,map_prod,← prod_mul_distrib]
        refine prod_congr rfl fun k _ => ?_
        by_cases hk : k = i
        · subst k; simp [f,g,hb,ha,hij]
        by_cases hl : k = j
        · subst k; simp [f,g,hb,he,hij.symm]
        · simp [f,hk,hl]
      · rw [if_neg (by simp [he])]
        exact (prod_eq_zero (mem_univ j) (by simp [f,g,he,hij.symm])).symm
    · rw [if_neg (by simp [ha])]
      exact (prod_eq_zero (mem_univ i) (by simp [f,g,ha])).symm
  simp_rw [hx]
  rw [← Fintype.prod_sum (κ := fun _ : Fin L => Bool) f]
  have hg (k : Fin L) (r s : Fin 2) : (∑ d, g k r s d) =
      tile u v S k r * conj (tile u v T k s) := by fin_cases r <;> simp [g,bitIndex]
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (show j ∈ univ.erase i by simp [hij.symm])]
  have hp (k : Fin L) (hk : k ∈ (univ.erase i).erase j) :
      (∑ d, f k d) = if k ∈ S ↔ k ∈ T then 1 else 0 := by
    simp only [mem_erase] at hk
    simp only [f,if_neg hk.1,if_neg hk.2.1,localInner o]
  rw [prod_congr rfl hp]
  split_ifs with he
  · have hv : ∀ k ∈ (univ.erase i).erase j, (k ∈ S ↔ k ∈ T) := by
      intro k hk
      simp only [mem_erase] at hk
      simpa [away,hk.1,hk.2.1] using show k ∈ away S i j ↔ k ∈ away T i j by rw [he]
    rw [prod_eq_one (fun k hk => if_pos (hv k hk))]
    simp only [f, if_true,if_neg hij.symm,hg,outer,map_mul]
    ring
  · obtain ⟨k,hk⟩ := not_forall.mp (mt Finset.ext he)
    simp only [away,mem_erase] at hk
    have hm : k ∈ (univ.erase i).erase j := by simp; tauto
    have hd : ¬ (k ∈ S ↔ k ∈ T) := by tauto
    rw [prod_eq_zero hm (if_neg hd),mul_zero,mul_zero]

def sector (u v : Ket) (p q : Bool) (a b : Fin 2 × Fin 2) : ℂ :=
  let r := if p then v else u
  let s := if q then v else u
  r a.1 * s a.2 * conj (r b.1 * s b.2 + if p = q then 0 else s b.1 * r b.2)

lemma fiber (u v : Ket) (i j : Fin L) (h : i ≠ j) (a b : Fin 2 × Fin 2) {k : ℕ}
    (S : Finset (Fin L)) (hs : S ∈ D L k) :
    (∑ T ∈ D L k, if away S i j = away T i j then outer u v S i j a * conj (outer u v T i j b) else 0) =
      sector u v (decide (i ∈ S)) (decide (j ∈ S)) a b := by
  let U := away S i j
  have hi : i ∉ U := by simp [U,away]
  have hj : j ∉ U := by simp [U,away]
  have hc := (mem_powersetCard.mp hs).2
  have e (T : Finset (Fin L)) :
      T = (if i ∈ T then {i} else ∅) ∪ (if j ∈ T then {j} else ∅) ∪ away T i j := by
    ext x
    by_cases xi : x = i <;> by_cases xj : x = j <;> simp [away,xi,xj] <;> split_ifs <;> grind
  have cls (T : Finset (Fin L)) (he : U = away T i j) :
      T = U ∨ T = insert i U ∨ T = insert j U ∨ T = insert i (insert j U) := by
    have z := e T
    rw [← he] at z
    split_ifs at z <;> simp at z <;> tauto
  rw [← sum_filter]
  have desc : ∀ T, T ∈ (D L k).filter (fun T => away S i j = away T i j) ↔
      (T = U ∨ T = insert i U ∨ T = insert j U ∨ T = insert i (insert j U)) ∧ T.card = k := by
    intro T
    constructor
    · intro ht
      obtain ⟨ha,hb⟩ := mem_filter.mp ht
      exact ⟨cls T hb,(mem_powersetCard.mp ha).2⟩
    · rintro ⟨ht,hc'⟩
      apply mem_filter.mpr
      refine ⟨by simp [D,hc'],?_⟩
      change U = _
      rcases ht with rfl|rfl|rfl|rfl <;> simp [away,hi,hj,h,
        erase_eq_of_notMem]
  have self := cls S rfl
  have hn : insert i U ≠ insert j U := by
    intro eq; have hi' : i ∈ insert j U := eq ▸ mem_insert_self i U
    simp [h,hi] at hi'
  have h1 := card_insert_of_notMem hi
  have h2 := card_insert_of_notMem hj
  have h3 := card_insert_of_notMem (show i ∉ insert j U by simp [hi,h])
  rcases self with H|H|H|H
  · have ht : (D L k).filter (fun T => away S i j = away T i j) = {U} := by
      ext T; rw [desc,mem_singleton]; grind only
    rw [ht,sum_singleton,H]
    simp [sector,outer,tile,hi,hj]
  · have ht : (D L k).filter (fun T => away S i j = away T i j) = {insert i U, insert j U} := by
      ext T; rw [desc,mem_insert,mem_singleton]; grind only
    rw [ht,sum_pair hn,H]
    simp [sector,outer,tile,hi,hj,h,h.symm]; ring
  · have ht : (D L k).filter (fun T => away S i j = away T i j) = {insert i U, insert j U} := by
      ext T; rw [desc,mem_insert,mem_singleton]; grind only
    rw [ht,sum_pair hn,H]
    simp [sector,outer,tile,hi,hj,h,h.symm]; ring
  · have ht : (D L k).filter (fun T => away S i j = away T i j) = {insert i (insert j U)} := by
      ext T; rw [desc,mem_singleton]; grind only
    rw [ht,sum_singleton,H]
    simp [sector,outer,tile]
lemma firstCount (i : Fin L) {j : ℕ} (hj : j ≤ L) :
    w L j * conj (w L j) * ((D L j).filter (fun S => i ∉ S)).card = ((L:ℂ)-j)/L := by
  have hL : 0 < L := Nat.zero_lt_of_lt i.isLt
  have hf : (D L j).filter (fun S => i ∉ S) = (univ.erase i).powersetCard j := by
    ext S
    simp [D,Finset.subset_iff]
    grind
  have ec : ((D L j).filter (fun S => i ∉ S)).card = (L-1).choose j := by
    rw [hf,card_powersetCard,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have hh : ((L-1).choose j : ℂ) * L = ((D L j).card:ℂ) * ((L:ℂ) - j) := by
    simp only [D,card_powersetCard,card_univ,Fintype.card_fin,← Nat.cast_sub hj]
    exact_mod_cast (show (L-1).choose j * L = L.choose j * (L-j) by
      simpa [Nat.sub_add_cancel hL] using Nat.choose_mul_succ_eq (L-1) j)
  have hq : w L j * conj (w L j) * ((L-1).choose j : ℂ) = ((L:ℂ)-j)/L := by
    apply (eq_div_iff (by exact_mod_cast hL.ne' : (L:ℂ) ≠ 0)).mpr
    rw [mul_assoc,hh,← mul_assoc,normw _ hj,one_mul]
  rw [ec,hq]

lemma pairCount (i j : Fin L) (hne : i ≠ j) (hl : 2 ≤ L) {k : ℕ} (hk : k ≤ L) :
    w L k * conj (w L k) * ((D L k).filter (fun S => i ∉ S ∧ j ∉ S)).card =
      ((L:ℂ)-k)*((L:ℂ)-k-1)/(L*(L-1:ℂ)) := by
  have hf : (D L k).filter (fun S => i ∉ S ∧ j ∉ S) = ((univ.erase i).erase j).powersetCard k := by
    ext S; simp [D,Finset.subset_iff]; grind
  rw [hf,card_powersetCard,card_erase_of_mem (by simp [hne.symm]),card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin]
  have H : (((L-1-1).choose k):ℂ) * (L*(L-1:ℂ)) =
      ((D L k).card:ℂ) * (((L:ℂ)-k)*((L:ℂ)-k-1)) := by
    simp only [D,card_powersetCard,card_univ,Fintype.card_fin]
    by_cases he : k = L
    · subst k; simp [Nat.choose_eq_zero_of_lt (show L-1-1<L by omega)]
    rw [← Nat.cast_one (R := ℂ),← Nat.cast_sub hk,← Nat.cast_sub (show 1 ≤ L by omega),
      ← Nat.cast_sub (show 1 ≤ L-k by omega)]
    exact_mod_cast (show (L-1-1).choose k * (L*(L-1)) = L.choose k*((L-k)*(L-k-1)) by
      have h1 := Nat.choose_mul_succ_eq (L-1-1) k
      have h2 := Nat.choose_mul_succ_eq (L-1) k
      rw [show L-1-1+1=L-1 by omega] at h1
      rw [show L-1+1=L by omega] at h2
      rw [mul_comm L (L-1),← mul_assoc,h1,mul_right_comm,h2,show L-1-k=L-k-1 by omega,mul_assoc])
  have h0 : (L:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show L ≠ 1 by omega))
  apply (eq_div_iff (mul_ne_zero (by exact_mod_cast (show 0<L by omega).ne') h0)).mpr
  rw [mul_assoc,H,← mul_assoc,normw _ hk,one_mul]

def lin (u v : Ket) (a b : Fin 2 × Fin 2) (r t : ℂ) : ℂ :=
    let F := fun p q => sector u v p q a b
    F true true + r*(F false true - F true true) + r*(F true false - F true true) +
      t*(F false false - F false true - F true false + F true true)

lemma avg (u v : Ket) (i j : Fin L) (hne : i ≠ j) (hl : 2 ≤ L)
    (a b : Fin 2 × Fin 2) {k : ℕ} (hk : k ≤ L) :
    w L k * conj (w L k) *
      ∑ S ∈ D L k, sector u v (decide (i ∈ S)) (decide (j ∈ S)) a b =
      lin u v a b (((L:ℂ)-k)/L) (((L:ℂ)-k)*((L:ℂ)-k-1)/(L*(L-1:ℂ))) := by
  let F := fun p q => sector u v p q a b
  have H (S : Finset (Fin L)) : sector u v (decide (i ∈ S)) (decide (j ∈ S)) a b =
      F true true + (if i ∉ S then F false true - F true true else 0) +
      (if j ∉ S then F true false - F true true else 0) +
      (if i ∉ S ∧ j ∉ S then F false false - F false true - F true false + F true true else 0) := by
    by_cases x : i ∈ S <;> by_cases y : j ∈ S <;> simp [x,y,F]; ring
  simp_rw [H]
  simp only [Finset.sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  simp only [mul_add,← mul_assoc,normw _ hk,firstCount _ hk,pairCount i j hne hl hk,one_mul]
  simp only [lin,mul_add,F]

variable {N M : ℕ}
def d (N M : ℕ) : ℂ := ((N+M+1).choose M : ℂ)
def wt (N M : ℕ) (j : Fin (M+1)) : ℂ := ((N+M-j.val).choose N : ℂ) / d N M
lemma dpos (N M : ℕ) : d N M ≠ 0 := by
  unfold d
  exact_mod_cast (Nat.choose_pos (show M ≤ N+M+1 by omega)).ne'

lemma squares (N M : ℕ) (j : Fin (M+1)) :
    (notAmplitude N M j.val : ℂ) * conj (notAmplitude N M j.val : ℂ) = wt N M j := by
  rw [Complex.conj_ofReal,← sq,← Complex.ofReal_pow]
  unfold notAmplitude
  rw [mul_pow,mul_pow,← pow_mul,mul_comm j.val,pow_mul,neg_sq,one_pow,one_pow,
    one_mul,inv_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  simp [wt,d,div_eq_mul_inv]

lemma traceOut (u : Ket) (hu : IsState u) (x y : Qubits M) :
    quantumComplements N M u x y =
    ∑ j : Fin (M+1), wt N M j * pureDensity (braceKet M j.val (theta u) u) x y := by
  let A := fun j : Fin (M+1) => braceKet (N+M) j.val u (theta u)
  let B := fun j : Fin (M+1) => braceKet M j.val (theta u) u
  let c := fun j : Fin (M+1) => (notAmplitude N M j.val : ℂ)
  have he (z : Qubits (N+M)) (r : Qubits M) :
      quantumOutput N M u (z,r) = ∑ j, c j * B j r * A j z := by
    simp [quantumOutput,c,B,A,tensorVec,mul_assoc,mul_comm]
  simp only [quantumComplements,traceLeft,pureDensity,Matrix.of_apply,he,map_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have step (k : Fin (M+1)) :
      (∑ z, c j * B j x * A j z * conj (c k * B k y * A k z)) =
      c j * conj (c k) * (B j x * conj (B k y)) * (if j = k then 1 else 0) := by
    simp only [← Fin.val_inj]
    rw [← braket (k := k.val) (basis u hu).1 (show j.val ≤ N+M by omega),Finset.mul_sum]
    exact sum_congr rfl fun z _ => by simp only [A,map_mul]; ring
  simp only [step, mul_ite,mul_one,mul_zero, sum_ite_eq,mem_univ,if_true,c,B,squares]

lemma hockey (N M k : ℕ) (hk : N ≤ k) :
    (∑ j : Fin (M+1), ((N+M-j.val).choose k : ℂ)) = ((N+M+1).choose (k+1) : ℂ) := by
  have h : (∑ j : Fin (M+1), (N+M-j.val).choose k) = (N+M+1).choose (k+1) := by
    rw [← Nat.sum_Icc_choose]
    trans ∑ i ∈ Icc N (N+M), i.choose k
    · apply sum_bij (fun j _ => N+M-j.val)
      · intro j _; rw [mem_Icc]; omega
      · intro j _ i _ he; apply Fin.ext; omega
      · intro i hi
        rw [mem_Icc] at hi
        exact ⟨⟨N+M-i, by omega⟩,mem_univ _,by simp; omega⟩
      · intros; rfl
    · symm
      apply sum_subset (Icc_subset_Icc hk le_rfl)
      intro i hi h
      simp only [mem_Icc] at *
      exact Nat.choose_eq_zero_of_lt (by omega)
  exact_mod_cast h

lemma mass (N M : ℕ) : (∑ j, wt N M j) = 1 := by
  unfold wt
  rw [← Finset.sum_div,hockey N M N le_rfl]
  have eq : (N+M+1).choose (N+1) = (N+M+1).choose M :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [eq]
  exact div_self (dpos N M)

lemma mean (N M : ℕ) (hM : 1 ≤ M) :
    (∑ j, wt N M j * (((M:ℂ) - j.val)/M)) = ((N:ℂ)+1)/(N+2) := by
  have step (j : Fin (M+1)) : wt N M j * (((M:ℂ) - j.val)/M) =
      ((N:ℂ)+1) * ((N+M-j.val).choose (N+1) : ℂ) / (d N M * M) := by
    unfold wt
    rw [div_mul_div_comm]
    congr 1
    rw [mul_comm ((N:ℂ)+1),← Nat.cast_sub (show j.val ≤ M by omega)]
    exact_mod_cast (show (N+M-j.val).choose N * (M-j.val) =
        (N+M-j.val).choose (N+1) * (N+1) by rw [Nat.choose_succ_right_eq]; congr 1; omega)
  simp_rw [step]
  rw [← sum_div,← Finset.mul_sum,hockey N M (N+1) (by omega)]
  have H : ((N+M+1).choose (N+1+1):ℂ) * ((N:ℂ)+2) = d N M * M := by
    unfold d
    exact_mod_cast (show (N+M+1).choose (N+1+1) * (N+2) = (N+M+1).choose M * M by
      rw [Nat.choose_succ_right_eq,show (N+M+1).choose (N+1) = (N+M+1).choose M from
        Nat.choose_symm_of_eq_add (by omega), show N+M+1-(N+1)=M by omega])
  apply (div_eq_div_iff (mul_ne_zero (dpos N M) (by exact_mod_cast (show 0 < M by omega).ne'))
    (by exact_mod_cast (show 0 < N+2 by omega).ne' : (N:ℂ)+2 ≠ 0)).mpr
  rw [mul_assoc,H]

/-- The probability that a fixed pair avoids the j-subset, averaged over
    the universal NOT amplitudes. This is the second factorial moment. -/
theorem second (N M : ℕ) (hm : 2 ≤ M) :
    (∑ j : Fin (M+1), wt N M j *
      (((M:ℂ)-j.val)*((M:ℂ)-j.val-1)/(M*(M-1:ℂ)))) = ((N:ℂ)+1)/(N+3) := by
  have step (j : Fin (M+1)) :
      wt N M j * (((M:ℂ)-j.val)*((M:ℂ)-j.val-1)/(M*(M-1:ℂ))) =
      ((N:ℂ)+1)*(N+2)*((N+M-j.val).choose (N+2):ℂ)/(d N M * (M*(M-1:ℂ))) := by
    unfold wt
    rw [div_mul_div_comm]
    congr 1
    by_cases he : j.val = M
    · rw [he,sub_self,zero_mul,mul_zero,show N+M-M=N by omega,
        Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]
    have h : (N+M-j.val).choose N * ((M-j.val)*(M-j.val-1)) =
        (N+1)*(N+2)*(N+M-j.val).choose (N+2) := by
      rw [mul_comm ((N+1)*(N+2)),mul_comm (N+1),← mul_assoc _ (N+2) (N+1),
        Nat.choose_succ_right_eq, mul_right_comm _ _ (N+1), Nat.choose_succ_right_eq,
        show N+M-j.val-N=M-j.val by omega,show N+M-j.val-(N+1)=M-j.val-1 by omega,
        mul_assoc]
    rw [← Nat.cast_sub (show j.val ≤ M by omega), ← Nat.cast_one (R := ℂ),
      ← Nat.cast_sub (show 1 ≤ M-j.val by omega)]
    exact_mod_cast h
  simp_rw [step]
  rw [← sum_div,← Finset.mul_sum,hockey N M (N+2) (by omega)]
  have H : ((N+M+1).choose (N+2+1):ℂ) * ((N:ℂ)+3) * ((N:ℂ)+2) =
      d N M * (M*(M-1:ℂ)) := by
    unfold d
    rw [← Nat.cast_one (R := ℂ),← Nat.cast_sub (show 1 ≤ M by omega)]
    exact_mod_cast (show (N+M+1).choose (N+2+1)*(N+3)*(N+2) = (N+M+1).choose M * (M*(M-1)) by
      rw [Nat.choose_succ_right_eq,mul_right_comm,Nat.choose_succ_right_eq,
        show (N+M+1).choose (N+1) = (N+M+1).choose M from Nat.choose_symm_of_eq_add (by omega),
        show N+M+1-(N+1)=M by omega,show N+M+1-(N+2)=M-1 by omega,mul_assoc])
  have z : (M:ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show M ≠ 1 by omega))
  apply (div_eq_div_iff (mul_ne_zero (dpos N M) (mul_ne_zero (by exact_mod_cast
    (show 0 < M by omega).ne') z)) (by exact_mod_cast (show 0 < N+3 by omega).ne' : (N:ℂ)+3 ≠ 0)).mpr
  rw [← H]
  ring
namespace PhaseAverage
open Matrix
abbrev V := EuclideanSpace ℂ (Fin 2)
abbrev Op := Matrix (Fin 2) (Fin 2) ℂ
def cross (a b : V) : Op := Matrix.of fun i j => a i * conj (b j)
def phase : Fin 4 → ℂ := ![1,-1,Complex.I,-Complex.I]

lemma phaseUnit (j : Fin 4) : phase j * conj (phase j) = 1 := by
  fin_cases j <;> simp [phase]

def blend (a b : V) (s t : ℝ) (z : ℂ) : V := (s:ℂ) • a + ((t:ℂ)*z) • b

lemma splitD (a b : V) (s t : ℝ) (z : ℂ) (hz : z * conj z = 1) :
    pureDensity (blend a b s t z) =
      ((s:ℂ)^2 • pureDensity a + (t:ℂ)^2 • pureDensity b) +
      z • (((s:ℂ)*t) • cross b a) + conj z • (((s:ℂ)*t) • cross a b) := by
  ext i j
  simp [blend,pureDensity,cross]
  linear_combination ((t:ℂ)^2 * b i * conj (b j)) * hz

lemma normalized (a b : V) (s t : ℝ) (ha : (pureDensity a).trace = 1)
    (hb : (pureDensity b).trace = 1) (hab : (cross a b).trace = 0)
    (hba : (cross b a).trace = 0) (hst : s^2+t^2=1) (j : Fin 4) :
    IsDensityMatrix (pureDensity (blend a b s t (phase j))) := by
  refine ⟨posSemidef_vecMulVec_self_star (blend a b s t (phase j)).ofLp,?_⟩
  rw [splitD _ _ _ _ _ (phaseUnit j)]
  simp only [trace_add,trace_smul,ha,hb,hab,hba,mul_zero,add_zero,smul_eq_mul,mul_one]
  exact_mod_cast hst

lemma fourth (A B C : Op) :
    (∑ j, kronecker (A + phase j • B + conj (phase j) • C)
      (A + phase j • B + conj (phase j) • C)) =
    (4:ℂ) • (kronecker A A + kronecker B C + kronecker C B) := by
  ext i j
  simp [Fin.sum_univ_succ,phase,kronecker]
  linear_combination (2 * (B i.1 j.1 - C i.1 j.1) * (B i.2 j.2 - C i.2 j.2)) * Complex.I_sq

def target (a b : V) (r s t : ℝ) :=
  let A := (s:ℂ)^2 • pureDensity a + (t:ℂ)^2 • pureDensity b
  let B := ((s:ℂ)*t) • cross b a
  let C := ((s:ℂ)*t) • cross a b
  (1-(r:ℂ)) • kronecker (pureDensity a) (pureDensity a) +
  (r:ℂ) • (kronecker A A + kronecker B C + kronecker C B)

lemma separable (a b : V) (r s t : ℝ) (ha : (pureDensity a).trace = 1)
    (hb : (pureDensity b).trace = 1) (hab : (cross a b).trace = 0)
    (hba : (cross b a).trace = 0) (hst : s^2+t^2=1) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Entanglement.IsSeparableDensity (target a b r s t) := by
  let P : Fin 5 → Op := Fin.cons (pureDensity a) (fun j : Fin 4 => pureDensity (blend a b s t (phase j)))
  let w : Fin 5 → ℝ := Fin.cons (1-r) (fun _ : Fin 4 => r/4)
  have hp (j : Fin 5) : IsDensityMatrix (P j) := by
    cases j using Fin.cases with
    | zero => exact ⟨posSemidef_vecMulVec_self_star a.ofLp,ha⟩
    | succ j => simpa only [P,Fin.cons_succ] using normalized a b s t ha hb hab hba hst j
  refine ⟨5,w,P,P,?_,?_,fun j => ⟨hp j,hp j⟩,?_⟩
  · intro j
    cases j using Fin.cases <;> simp [w] <;> linarith [hr.1,hr.2]
  · rw [Fin.sum_univ_succ]
    simp [w]
    ring
  · rw [Fin.sum_univ_succ]
    simp only [P,w,Fin.cons_zero,Fin.cons_succ,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,
      Complex.ofReal_ofNat,← Finset.smul_sum]
    simp_rw [fun j => splitD a b s t _ (phaseUnit j)]
    rw [fourth,smul_smul,div_mul_cancel₀ _ (by norm_num : (4:ℂ) ≠ 0)]
    rfl
end PhaseAverage

lemma two {u v : Ket} (o : orth u v) (i j : Fin L) (hne : i ≠ j) (hl : 2 ≤ L)
    (a b : Fin 2 × Fin 2) {k : ℕ} (hk : k ≤ L) :
    pairReduction (pureDensity (braceKet L k u v)) i j a b =
      lin u v a b (((L:ℂ)-k)/L) (((L:ℂ)-k)*((L:ℂ)-k-1)/(L*(L-1:ℂ))) := by
  rw [← avg u v i j hne hl a b hk]
  let g := fun (T : Finset (Fin L)) (x : Qubits L) =>
    word u v T (Function.update (Function.update x i (decide (b.1 = 1))) j (decide (b.2 = 1)))
  let f := fun (S : Finset (Fin L)) (x : Qubits L) =>
    if bitIndex (x i) = a.1 ∧ bitIndex (x j) = a.2 then word u v S x else 0
  have h := con (D L k) (D L k) (w L k) (w L k) f g
  refine Eq.trans ?_ (h.trans ?_)
  · apply sum_congr rfl
    intro x _
    by_cases he : bitIndex (x i) = a.1 ∧ bitIndex (x j) = a.2
    · simp [f,g,pureDensity,expand,he]
    · simp only [f,if_neg he,sum_const_zero,mul_zero,zero_mul]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  rw [← fiber u v i j hne a b S hS]
  refine sum_congr rfl fun T _ => ?_
  simpa only [f,g,ite_mul,zero_mul] using twoSite o S T i j hne a b

lemma pairOut (N M : ℕ) (hm : 2 ≤ M) (u : Ket) (hu : IsState u) (i j : Fin M)
    (hne : i ≠ j) (a b : Fin 2 × Fin 2) :
    pairReduction (quantumComplements N M u) i j a b =
      lin (theta u) u a b (((N:ℂ)+1)/(N+2)) (((N:ℂ)+1)/(N+3)) := by
  have ht : pairReduction (quantumComplements N M u) i j a b =
      ∑ k : Fin (M+1), wt N M k *
        pairReduction (pureDensity (braceKet M k.val (theta u) u)) i j a b := by
    unfold pairReduction
    simp only [traceOut u hu, Finset.mul_sum]
    rw [Finset.sum_comm (s := (univ : Finset (Fin (M+1))))]
    refine sum_congr rfl fun x _ => ?_
    split <;> simp
  rw [ht]
  have he (k : Fin (M+1)) := two (basis u hu).2 i j hne hm a b (show k.val ≤ M by omega)
  simp_rw [he]
  unfold lin
  dsimp only
  simp only [mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul,mass,
    mean N M (by omega),second N M hm,one_mul]

open PhaseAverage
set_option maxHeartbeats 1000000

lemma coeffs (u v : Ket) (r s t : ℝ) (hst : s^2+t^2=1) (a b : Fin 2 × Fin 2) :
    target u v r s t a b = lin u v a b (1-(r:ℂ)*(t:ℂ)^2)
      (1-2*(r:ℂ)*(t:ℂ)^2+(r:ℂ)*(t:ℂ)^4) := by
  have hh : (s:ℂ)^2 = 1 - (t:ℂ)^2 := by exact_mod_cast (show s^2=1-t^2 by linarith)
  simp [target,lin,sector,PhaseAverage.cross,pureDensity,Matrix.kronecker,hh]
  ring_nf
  simp only [hh]
  ring

lemma pick (N : ℕ) (u : Ket) (hu : IsState u) (M : ℕ) (hm : 2 ≤ M)
    (i j : Fin M) (hne : i ≠ j) :
    Entanglement.IsSeparableDensity (pairReduction (quantumComplements N M u) i j) := by
  let r := ((N:ℝ)+3)/(2*(N+2))
  let s := Real.sqrt (((N:ℝ)+1)/(N+3))
  let t := Real.sqrt (2/((N:ℝ)+3))
  have hr : r ∈ Set.Icc (0:ℝ) 1 := by
    unfold r
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg (α := ℝ) N)])⟩
  have hs : s^2 + t^2 = 1 := by
    unfold s t
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),← add_div]
    field_simp
    ring
  have ht : (t:ℂ)^2 = 2/((N:ℂ)+3) := by
    rw [← Complex.ofReal_pow,show t^2 = 2/((N:ℝ)+3) from Real.sq_sqrt (by positivity)]
    push_cast; rfl
  have hp : pairReduction (quantumComplements N M u) i j = target (theta u) u r s t := by
    ext a b
    rw [pairOut N M hm u hu i j hne,coeffs _ _ r s t hs,show (t:ℂ)^4=((t:ℂ)^2)^2 by ring,ht]
    have h2 : (N:ℂ)+2 ≠ 0 := by exact_mod_cast (show 0 < N+2 by omega).ne'
    have h3 : (N:ℂ)+3 ≠ 0 := by exact_mod_cast (show 0 < N+3 by omega).ne'
    unfold r
    push_cast
    congr 1 <;> field_simp <;> ring
  rw [hp]
  have e := (basis u hu).1
  apply separable _ _ _ _ _ _ _ _ _ hs hr
  · simpa [pureDensity,trace,bitIndex,Fin.sum_univ_two,add_comm] using e true true
  · simpa [pureDensity,trace,bitIndex,Fin.sum_univ_two,add_comm] using e false false
  · simpa [PhaseAverage.cross,trace,bitIndex,Fin.sum_univ_two,add_comm] using e true false
  · simpa [PhaseAverage.cross,trace,bitIndex,Fin.sum_univ_two,add_comm] using e false true
end Anti

theorem solution (N M : ℕ) (hN : 1 ≤ N) (hM : 2 ≤ M)
    (psi : EuclideanSpace ℂ (Fin 2)) (hpsi : IsState psi)
    (i j : Fin M) (hij : i ≠ j) :
    Entanglement.IsSeparableDensity (pairReduction (quantumComplements N M psi) i j) := by
  exact Anti.pick N psi hpsi M hM i j hij

end
