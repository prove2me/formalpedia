-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support21.P18.clone_marginals
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T14:43:25.904868+00:00
-- url     : https://prove2.me/submissions/4eed2746-f655-4899-9278-de21ba843ef2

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

lemma oneSite {u v : Ket} (o : orth u v) (S T : Finset (Fin L)) (h : S.card = T.card)
    (i : Fin L) (a b : Fin 2) :
    (∑ x, if bitIndex (x i) = a then word u v S x *
        conj (word u v T (Function.update x i (decide (b = 1)))) else 0) =
    if S = T then pureDensity (tile u v S i) a b else 0 := by
  let f := fun k d => if k = i then
      (if bitIndex d = a then tile u v S i a * conj (tile u v T i b) else 0)
    else tile u v S k (bitIndex d) * conj (tile u v T k (bitIndex d))
  have hb : bitIndex (decide (b = 1)) = b := by fin_cases b <;> decide
  have hx (x : Qubits L) : (if bitIndex (x i) = a then word u v S x *
      conj (word u v T (Function.update x i (decide (b = 1)))) else 0) = ∏ k, f k (x k) := by
    by_cases ha : bitIndex (x i) = a
    · rw [if_pos ha,word,word,map_prod,← prod_mul_distrib]
      refine prod_congr rfl fun k _ => ?_
      by_cases hk : k = i
      · subst k; simp [f,hb,ha]
      · simp [f,hk]
    · rw [if_neg ha]
      exact (prod_eq_zero (mem_univ i) (by simp [f,ha])).symm
  simp_rw [hx]
  rw [← Fintype.prod_sum (κ := fun _ : Fin L => Bool) f]
  by_cases he : S = T
  · subst T
    rw [if_pos rfl,prod_eq_single i]
    · fin_cases a <;> simp [f,bitIndex,pureDensity]
    · intro k _ hk
      simpa [f,hk] using localInner o S S k
    · simp
  · rw [if_neg he]
    have hw : ∃ k, k ≠ i ∧ ¬ (k ∈ S ↔ k ∈ T) := by
      by_contra! H
      apply he
      by_cases hi : i ∈ T
      · apply Finset.eq_of_subset_of_card_le _ h.ge
        intro k hk
        by_cases hki : k = i
        · exact hki.symm ▸ hi
        · exact (H k hki).mp hk
      · symm
        apply Finset.eq_of_subset_of_card_le _ h.le
        intro k hk
        exact (H k (by rintro rfl; contradiction)).mpr hk
    obtain ⟨k,hk,hn⟩ := hw
    apply prod_eq_zero (mem_univ k)
    simpa only [f,if_neg hk,if_neg hn] using localInner o S T k

lemma average (u v : Ket) (i : Fin L) (a b : Fin 2) {j : ℕ} (hj : j ≤ L) :
    w L j * conj (w L j) * ∑ S ∈ D L j, pureDensity (tile u v S i) a b =
      pureDensity v a b + ((L:ℂ) - j) / L * (pureDensity u a b - pureDensity v a b) := by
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
  have hp (S : Finset (Fin L)) : pureDensity (tile u v S i) a b =
      pureDensity v a b + if i ∉ S then pureDensity u a b - pureDensity v a b else 0 := by
    by_cases e : i ∈ S <;> simp [tile,e]
  simp_rw [hp]
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,ec,
    mul_add,← mul_assoc,normw _ hj,one_mul,← mul_assoc,hq]

lemma single {u v : Ket} (o : orth u v) (i : Fin L) (a b : Fin 2) {j : ℕ} (hj : j ≤ L) :
    siteReduction (pureDensity (braceKet L j u v)) i a b =
      pureDensity v a b + ((L:ℂ) - j) / L * (pureDensity u a b - pureDensity v a b) := by
  rw [← average u v i a b hj]
  let g := fun (T : Finset (Fin L)) (x : Qubits L) =>
    word u v T (Function.update x i (decide (b = 1)))
  let f := fun (S : Finset (Fin L)) (x : Qubits L) =>
    if bitIndex (x i) = a then word u v S x else 0
  have h := con (D L j) (D L j) (w L j) (w L j) f g
  refine Eq.trans ?_ (h.trans ?_)
  · apply sum_congr rfl
    intro x _
    by_cases he : bitIndex (x i) = a <;> simp [f,g,pureDensity,expand,he]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  rw [sum_eq_single_of_mem S hS]
  · simpa [f,g,ite_mul] using oneSite o S S rfl i a b
  · intro T hT hne
    have he : S.card = T.card := (mem_powersetCard.mp hS).2.trans (mem_powersetCard.mp hT).2.symm
    simpa [f,g,ite_mul,Ne.symm hne] using oneSite o S T he i a b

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

lemma perp (u : Ket) (hu : IsState u) : pureDensity (theta u) = orthogonalDensity u := by
  have h := (basis u hu).1 false false
  simp [bitIndex] at h
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pureDensity,theta,orthogonalDensity] <;>
    first | (ring; done) | linear_combination h

lemma cloneTrace (u : Ket) (hu : IsState u) (x y : Qubits (N+M)) :
    quantumClones N M u x y =
    ∑ j : Fin (M+1), wt N M j * pureDensity (braceKet (N+M) j.val u (theta u)) x y := by
  let A := fun j : Fin (M+1) => braceKet (N+M) j.val u (theta u)
  let B := fun j : Fin (M+1) => braceKet M j.val (theta u) u
  let c := fun j : Fin (M+1) => (notAmplitude N M j.val : ℂ)
  have he (z : Qubits M) (r : Qubits (N+M)) :
      quantumOutput N M u (r,z) = ∑ j, c j * A j r * B j z := by
    simp [quantumOutput,c,B,A,tensorVec,mul_assoc]
  simp only [quantumClones,traceRight,pureDensity,Matrix.of_apply,he,map_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have step (k : Fin (M+1)) :
      (∑ z, c j * A j x * B j z * conj (c k * A k y * B k z)) =
      c j * conj (c k) * (A j x * conj (A k y)) * (if j = k then 1 else 0) := by
    simp only [← Fin.val_inj]
    rw [← braket (k := k.val) (basis u hu).2 (show j.val ≤ M by omega),Finset.mul_sum]
    exact sum_congr rfl fun z _ => by simp only [B,map_mul]; ring
  simp only [step, mul_ite,mul_one,mul_zero, sum_ite_eq,mem_univ,if_true,c,A,squares]


lemma avgClone (N M : ℕ) (hM : 1 ≤ M) :
    (∑ j, wt N M j * (((↑(N+M : ℕ):ℂ) - j.val)/(↑(N+M : ℕ):ℂ))) =
    ((N:ℂ) + M * (((N:ℂ)+1)/(N+2)))/(N+M) := by
  have ne : (M:ℂ) ≠ 0 := by exact_mod_cast (show 0 < M by omega).ne'
  rw [← mean N M hM,Finset.mul_sum]
  simp only [Nat.cast_add, ← mul_div_assoc, ← sum_div]
  congr 1
  simp_rw [show ∀ j : Fin (M+1), wt N M j * ((N:ℂ)+M - j.val) =
    N * wt N M j + M * (wt N M j * (M - (j.val:ℂ)) / M) from fun j => by field_simp; ring]
  rw [sum_add_distrib,← Finset.mul_sum,mass,mul_one]
  simp only [← mul_div_assoc,← sum_div]

theorem clone (N M : ℕ) (hM : 1 ≤ M) (u : Ket) (hu : IsState u) (i : Fin (N+M)) :
    siteReduction (quantumClones N M u) i = cloneOutput N M u := by
  ext a b
  have ht : siteReduction (quantumClones N M u) i a b =
      ∑ j : Fin (M+1), wt N M j *
        siteReduction (pureDensity (braceKet (N+M) j.val u (theta u))) i a b := by
    unfold siteReduction
    simp only [cloneTrace u hu, Finset.mul_sum]
    rw [Finset.sum_comm (s := (univ : Finset (Fin (M+1))))]
    refine sum_congr rfl fun x _ => ?_
    split <;> simp
  rw [ht]
  have he (j : Fin (M+1)) := single (basis u hu).1 i a b (show j.val ≤ N+M by omega)
  simp_rw [he,mul_add,← mul_assoc]
  rw [sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,mass,avgClone N M hM,perp u hu]
  simp only [cloneOutput,orthogonalDensity,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul]
  have ne : (N:ℂ)+2 ≠ 0 := by exact_mod_cast (show 0 < N+2 by omega).ne'
  have nn : (N:ℂ)+M ≠ 0 := by exact_mod_cast (show 0 < N+M by omega).ne'
  unfold cloneShrink
  push_cast
  field_simp
  ring


lemma cloneScore (N M : ℕ) (u : Ket) (hu : IsState u) :
    effectProb (pureDensity u) (cloneOutput N M u) = (1+cloneShrink N M)/2 := by
  have e := (basis u hu).1 false false
  have hv : ∑ k, u k * conj (u k) = 1 := by simpa [Fin.sum_univ_two,bitIndex,add_comm] using e
  have hh : pureDensity u * pureDensity u = pureDensity u := by
    ext a b
    simp only [pureDensity,Matrix.mul_apply,Matrix.of_apply]
    calc
      _ = u a * conj (u b) * ∑ k, u k * conj (u k) := by
        rw [Finset.mul_sum]; exact sum_congr rfl fun k _ => by ring
      _ = _ := by rw [hv,mul_one]
  have htr : (pureDensity u).trace = 1 := hv
  rw [effectProb,cloneOutput,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_one,hh,trace_add,trace_smul,trace_smul,htr,smul_eq_mul,smul_eq_mul,mul_one,mul_one]
  apply_fun Complex.ofReal
  · rw [show (↑(cloneShrink N M) + (1 - ↑(cloneShrink N M))/2 : ℂ) =
      ↑((1+cloneShrink N M)/2 : ℝ) by push_cast; ring,Complex.ofReal_re]
  · exact Complex.ofReal_injective

lemma gap (N M : ℕ) (hN : 1 ≤ N) :
    (1+cloneShrink N M)/2 = ((N:ℝ)+1)/(N+2) + (N:ℝ)/(N+2)/((N:ℝ)+M) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  unfold cloneShrink
  field_simp
  ring

end Anti

theorem solution (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (psi : EuclideanSpace ℂ (Fin 2)) (hpsi : IsState psi) :
    (∀ i : Fin (N + M),
      siteReduction (quantumClones N M psi) i = cloneOutput N M psi ∧
      effectProb (pureDensity psi) (siteReduction (quantumClones N M psi) i) =
        (1 + cloneShrink N M) / 2) ∧
    ((N : ℝ) + 1) / (N + 2) < (1 + cloneShrink N M) / 2 ∧
    Tendsto (fun m : ℕ => (1 + cloneShrink N m) / 2) atTop
      (nhds (((N : ℝ) + 1) / (N + 2))) := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [Anti.clone N M hM psi hpsi, Anti.cloneScore N M psi hpsi]
    exact ⟨rfl,rfl⟩
  · rw [Anti.gap N M hN]
    have hn : 0 < (N:ℝ) := by exact_mod_cast hN
    exact lt_add_of_pos_right _ (by positivity)
  · simp_rw [Anti.gap N _ hN]
    have h : Tendsto (fun m : ℕ => (N:ℝ)+m) atTop atTop :=
      tendsto_atTop_mono (fun m => le_add_of_nonneg_left (Nat.cast_nonneg N)) tendsto_natCast_atTop_atTop
    simpa only [add_zero] using (tendsto_const_nhds (x := ((N:ℝ)+1)/(N+2))).add
      (tendsto_const_nhds (x := (N:ℝ)/(N+2)) |>.div_atTop h)

end
