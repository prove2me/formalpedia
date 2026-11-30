-- Prove2me | solution 1 for SharpPauliEntanglement.Exact.inclusion_exclusion_pauli_norm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:19:31.430931+00:00
-- url     : https://prove2.me/submissions/d236ff83-5777-43fa-9637-920c13460be6

import Definitions.hex_1a.hex_a1.Def_SharpPauliEntanglement_Exact_PauliLib2
import Theorems.hex_f3.hex_75.Thm_SharpPauliEntanglement_Exact_symmetrized_product_cancellation
import Theorems.hex_0b.hex_dd.Thm_SharpPauliEntanglement_Exact_threshold_params
set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators Nat
namespace SPE_NB
open SharpPauliEntanglement.Exact
lemma sup_sum {m : ℕ} {Rg : Type} [CommRing Rg] (U R0 : Finset (Fin m)) (h : R0 ⊆ U)
    (y v : Fin m → Rg) :
    ∑ B ∈ U.powerset.filter (fun B => R0 ⊆ B), (∏ i ∈ B, y i) * ∏ i ∈ U \ B, v i =
      (∏ i ∈ R0, y i) * ∏ i ∈ U \ R0, (y i + v i) := by
  rw [Finset.prod_add, Finset.mul_sum]
  refine Finset.sum_nbij' (fun B => B \ R0) (fun T => R0 ∪ T) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_powerset] at hB ⊢
    exact Finset.sdiff_subset_sdiff hB.1 le_rfl
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
    refine ⟨Finset.union_subset h (hT.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_powerset] at hB
    exact Finset.union_sdiff_of_subset hB.2
  · intro T hT
    simp only [Finset.mem_powerset] at hT
    apply Finset.union_sdiff_cancel_left
    exact Finset.disjoint_of_subset_right hT Finset.disjoint_sdiff
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_powerset] at hB
    rw [← Finset.prod_sdiff hB.2]
    have : (U \ R0) \ (B \ R0) = U \ B := by
      ext x; simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun hx => h3 ⟨hx, h2⟩⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun hx => h2 (hB.2 hx)⟩, fun hx => h2 hx.1⟩
    rw [this]; ring
lemma sum_pow_words {A : Type} [Semiring A] {m : ℕ} (B : Finset (Fin m)) (X : Fin m → A) :
    ∀ k : ℕ, (∑ i ∈ B, X i) ^ k =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin k => B), (List.ofFn (fun j => X (w j))).prod
  | 0 => by
      simp
  | k + 1 => by
      rw [pow_succ', sum_pow_words B X k, Finset.sum_mul_sum]
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_nbij' (fun w => (w 0, Fin.tail w)) (fun p => Fin.cons p.1 p.2)
        ?_ ?_ ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_product, Fintype.mem_piFinset] at hw ⊢
        exact ⟨hw 0, fun j => hw j.succ⟩
      · intro p hp
        simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
        intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using hp.1
        · simpa using hp.2 j
      · intro w _; simp
      · intro p _; simp
      · intro w _
        simp [List.ofFn_succ, Fin.tail]
lemma list_prod_ofFn_smul {k n : ℕ} (c : Fin k → ℂ) (M : Fin k → Op (Fin n)) :
    (List.ofFn (fun j => c j • M j)).prod = (∏ j, c j) • (List.ofFn M).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.ofFn_succ, List.prod_cons, ih (fun j => c j.succ) (fun j => M j.succ),
        List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, smul_mul_smul_comm]
lemma swap_sum {M : Type} [AddCommMonoid M] {k m : ℕ} (R U : Finset (Fin m)) (hRU : R ⊆ U)
    (G : Finset (Fin m) → (Fin k → Fin m) → M) :
    ∑ B ∈ R.powerset, ∑ w ∈ Fintype.piFinset (fun _ : Fin k => B), G B w =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin k => U),
        ∑ B ∈ R.powerset.filter (fun B => ∀ j, w j ∈ B), G B w := by
  have h1 : ∀ B ∈ R.powerset, Fintype.piFinset (fun _ : Fin k => B) =
      (Fintype.piFinset (fun _ : Fin k => U)).filter (fun w => ∀ j, w j ∈ B) := by
    intro B hB
    rw [Finset.mem_powerset] at hB
    ext w
    simp only [Fintype.mem_piFinset, Finset.mem_filter]
    exact ⟨fun h => ⟨fun j => hRU (hB (h j)), h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl (fun B hB => by rw [h1 B hB, Finset.sum_filter])]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Finset.sum_filter]
lemma surj_words_eq {k m : ℕ} (U R : Finset (Fin m)) (hRU : R ⊆ U) (z : Fin m → ℝ) :
    ∑ w ∈ (Fintype.piFinset (fun _ : Fin k => U)).filter (fun w => Finset.univ.image w = R),
        ∏ j, z (w j) =
      ∑ B ∈ R.powerset, (-1 : ℝ) ^ (R.card - B.card) * (∑ i ∈ B, z i) ^ k := by
  have hind : ∀ w : Fin k → Fin m,
      (if Finset.univ.image w = R then (1 : ℝ) else 0) =
        ∑ B ∈ R.powerset.filter (fun B => ∀ j, w j ∈ B), (-1 : ℝ) ^ (R.card - B.card) := by
    intro w
    by_cases hw : Finset.univ.image w ⊆ R
    · have hfilt : R.powerset.filter (fun B => ∀ j, w j ∈ B) =
          R.powerset.filter (fun B => Finset.univ.image w ⊆ B) := by
        ext B; simp [Finset.image_subset_iff]
      rw [hfilt]
      have := sup_sum R (Finset.univ.image w) hw (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ))
      simp only [Finset.prod_const_one, one_mul, Finset.prod_const, add_neg_cancel] at this
      have e2 : ∀ B ∈ R.powerset.filter (fun B => Finset.univ.image w ⊆ B),
          (-1 : ℝ) ^ (R.card - B.card) = (-1 : ℝ) ^ (R \ B).card := by
        intro B hB
        simp only [Finset.mem_filter, Finset.mem_powerset] at hB
        rw [Finset.card_sdiff_of_subset hB.1]
      rw [Finset.sum_congr rfl e2, this]
      by_cases he : Finset.univ.image w = R
      · rw [if_pos he, he, Finset.sdiff_self, Finset.card_empty, pow_zero]
      · rw [if_neg he, zero_pow]
        intro h0
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
        exact he (le_antisymm hw h0)
    · have hfilt : R.powerset.filter (fun B => ∀ j, w j ∈ B) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro B hB hall
        rw [Finset.mem_powerset] at hB
        exact hw (Finset.image_subset_iff.2 (fun j _ => hB (hall j)))
      rw [hfilt, Finset.sum_empty, if_neg]
      rintro rfl; exact hw le_rfl
  calc ∑ w ∈ (Fintype.piFinset (fun _ : Fin k => U)).filter (fun w => Finset.univ.image w = R),
        ∏ j, z (w j)
      = ∑ w ∈ Fintype.piFinset (fun _ : Fin k => U),
          (if Finset.univ.image w = R then (1 : ℝ) else 0) * ∏ j, z (w j) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun w _ => ?_); split_ifs <;> simp
    _ = ∑ w ∈ Fintype.piFinset (fun _ : Fin k => U),
          ∑ B ∈ R.powerset.filter (fun B => ∀ j, w j ∈ B),
            (-1 : ℝ) ^ (R.card - B.card) * ∏ j, z (w j) := by
        refine Finset.sum_congr rfl (fun w _ => ?_); rw [hind, Finset.sum_mul]
    _ = ∑ B ∈ R.powerset, ∑ w ∈ Fintype.piFinset (fun _ : Fin k => B),
          (-1 : ℝ) ^ (R.card - B.card) * ∏ j, z (w j) :=
        (swap_sum R U hRU (fun B w => (-1 : ℝ) ^ (R.card - B.card) * ∏ j, z (w j))).symm
    _ = ∑ B ∈ R.powerset, (-1 : ℝ) ^ (R.card - B.card) * (∑ i ∈ B, z i) ^ k := by
        refine Finset.sum_congr rfl (fun B _ => ?_)
        rw [← Finset.mul_sum, Finset.sum_pow']
lemma surj_words_hasSum (m : ℕ) (U R : Finset (Fin m)) (hRU : R ⊆ U) (z : Fin m → ℝ) :
    HasSum (fun k : ℕ => (k ! : ℝ)⁻¹ *
      ∑ w ∈ (Fintype.piFinset (fun _ : Fin k => U)).filter (fun w => Finset.univ.image w = R),
        ∏ j, z (w j)) (∏ i ∈ R, (Real.exp (z i) - 1)) := by
  have hval : ∏ i ∈ R, (Real.exp (z i) - 1) =
      ∑ B ∈ R.powerset, (-1 : ℝ) ^ (R.card - B.card) * Real.exp (∑ i ∈ B, z i) := by
    have := sup_sum R ∅ (Finset.empty_subset _) (fun i => Real.exp (z i)) (fun _ => (-1 : ℝ))
    rw [Finset.filter_true_of_mem (fun B _ => Finset.empty_subset B)] at this
    simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty, Finset.prod_const] at this
    simp_rw [sub_eq_add_neg]
    rw [← this]
    refine Finset.sum_congr rfl (fun B hB => ?_)
    rw [Finset.mem_powerset] at hB
    rw [Real.exp_sum, Finset.card_sdiff_of_subset hB, mul_comm]
  rw [hval]
  have : (fun k : ℕ => (k ! : ℝ)⁻¹ *
      ∑ w ∈ (Fintype.piFinset (fun _ : Fin k => U)).filter (fun w => Finset.univ.image w = R),
        ∏ j, z (w j)) = fun k => ∑ B ∈ R.powerset,
          (-1 : ℝ) ^ (R.card - B.card) * ((∑ i ∈ B, z i) ^ k / (k ! : ℝ)) := by
    funext k
    rw [surj_words_eq U R hRU z, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    ring
  rw [this]
  refine hasSum_sum (fun B _ => ?_)
  refine HasSum.mul_left _ ?_
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _
end SPE_NB
namespace SPE_NB
open SharpPauliEntanglement.Exact
lemma pnlp {n : ℕ} (l : List (Op (Fin n))) : pauliNorm l.prod ≤ (l.map pauliNorm).prod := by
  convert pauliNorm_list_prod_le l
section Matrix
variable {n m : ℕ} (H : PauliHamiltonian (Fin n) (Fin m)) (β : ℝ)
lemma X_eq (i : Fin m) : (-β * H.coeff i : ℂ) • pauliOp (H.term i) =
    ((termZ H β i : ℝ) : ℂ) • signedOp (termS H i) := by
  unfold termZ termS signedOp
  rcases lt_or_gt_of_ne (H.nonzero i) with h | h
  · have h' : ¬ (0 < H.coeff i) := not_lt.2 h.le
    simp only [h', decide_false, Bool.false_eq_true, if_false, one_smul, abs_of_neg h]
    congr 1; push_cast; ring
  · simp only [h, decide_true, if_true, abs_of_pos h, smul_smul]
    congr 1; push_cast; ring
def fk (C : Finset (Fin m)) (k : ℕ) : Op (Fin n) :=
  ∑ B ∈ C.powerset, ((-1 : ℂ) ^ (C.card - B.card)) •
    ((∏ i ∈ B, (Real.cosh (termZ H β i) : ℂ))⁻¹ •
      (((k ! : ℂ)⁻¹) • (∑ i ∈ B, (-β * H.coeff i : ℂ) • pauliOp (H.term i)) ^ k))
lemma ie_hasSum (C : Finset (Fin m)) : HasSum (fk H β C) (inclusionExclusion H β C) := by
  unfold inclusionExclusion normalizedExp fk
  refine hasSum_sum (fun B _ => ?_)
  refine HasSum.const_smul _ (HasSum.const_smul _ ?_)
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) _
def Kr (C R : Finset (Fin m)) : ℝ :=
  ∑ B ∈ C.powerset.filter (fun B => R ⊆ B),
    (-1 : ℝ) ^ (C.card - B.card) * (∏ i ∈ B, Real.cosh (termZ H β i))⁻¹
lemma fk_eq (C : Finset (Fin m)) (k : ℕ) :
    fk H β C k = ((k ! : ℂ)⁻¹) • ∑ w ∈ Fintype.piFinset (fun _ : Fin k => C),
      ((Kr H β C (Finset.univ.image w) * ∏ j, termZ H β (w j) : ℝ) : ℂ) •
        (List.ofFn (fun j => signedOp (termS H (w j)))).prod := by
  have step1 : ∀ B : Finset (Fin m),
      (∑ i ∈ B, (-β * H.coeff i : ℂ) • pauliOp (H.term i)) ^ k =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin k => B), ((∏ j, termZ H β (w j) : ℝ) : ℂ) •
        (List.ofFn (fun j => signedOp (termS H (w j)))).prod := by
    intro B
    rw [sum_pow_words B (fun i => (-β * H.coeff i : ℂ) • pauliOp (H.term i)) k]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    simp_rw [X_eq H β]
    rw [list_prod_ofFn_smul]
    push_cast; rfl
  set κ : Finset (Fin m) → ℝ := fun B =>
    (-1 : ℝ) ^ (C.card - B.card) * (∏ i ∈ B, Real.cosh (termZ H β i))⁻¹ with hκ
  have lhs : fk H β C k = ((k ! : ℂ)⁻¹) • ∑ B ∈ C.powerset,
      ∑ w ∈ Fintype.piFinset (fun _ : Fin k => B),
        ((κ B * ∏ j, termZ H β (w j) : ℝ) : ℂ) •
          (List.ofFn (fun j => signedOp (termS H (w j)))).prod := by
    unfold fk
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [step1, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    simp only [smul_smul, hκ]
    congr 1
    push_cast
    ring
  rw [lhs, swap_sum C C le_rfl]
  congr 1
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [← Finset.sum_smul]
  congr 1
  have hf : C.powerset.filter (fun B => ∀ j, w j ∈ B) =
      C.powerset.filter (fun B => Finset.univ.image w ⊆ B) := by
    ext B; simp [Finset.image_subset_iff]
  rw [hf, ← Complex.ofReal_sum]
  congr 1
  unfold Kr
  exact (Finset.sum_mul _ _ _).symm
lemma sym_sum {k : ℕ} (C : Finset (Fin m)) (g : (Fin k → Fin m) → ℂ)
    (hg : ∀ (w : Fin k → Fin m) (π : Equiv.Perm (Fin k)), g (w ∘ π) = g w)
    (T : Fin m → SignedPauli (Fin n)) :
    ∑ w ∈ Fintype.piFinset (fun _ : Fin k => C),
        g w • (List.ofFn (fun j => signedOp (T (w j)))).prod =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin k => C),
        g w • symmetrizedProduct (fun j => T (w j)) := by
  unfold symmetrizedProduct
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hre : ∀ π : Equiv.Perm (Fin k),
      ∑ w ∈ Fintype.piFinset (fun _ : Fin k => C),
        (g w * ((k ! : ℂ)⁻¹)) • (List.ofFn (fun i => signedOp (T (w (π i))))).prod =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin k => C),
        (g w * ((k ! : ℂ)⁻¹)) • (List.ofFn (fun i => signedOp (T (w i)))).prod := by
    intro π
    refine Finset.sum_nbij' (fun w => w ∘ π) (fun w => w ∘ π.symm) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, Fintype.mem_piFinset] at hw ⊢
      exact fun j => hw _
    · intro w hw
      simp only [Finset.mem_coe, Fintype.mem_piFinset] at hw ⊢
      exact fun j => hw _
    · intro w _; funext j; simp
    · intro w _; funext j; simp
    · intro w _
      simp only [Function.comp_apply, hg]
  rw [Finset.sum_congr rfl (fun π _ => hre π), Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have : (k ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  field_simp
lemma pauliNorm_sym_le_one {k : ℕ} (S : Fin k → SignedPauli (Fin n)) :
    pauliNorm (symmetrizedProduct S) ≤ 1 := by
  unfold symmetrizedProduct
  rw [pauliNorm_smul]
  have h1 : ∀ π : Equiv.Perm (Fin k),
      pauliNorm (List.ofFn (fun i => signedOp (S (π i)))).prod ≤ 1 := by
    intro π
    have hl := pnlp (List.ofFn (fun i => signedOp (S (π i))))
    refine hl.trans (le_of_eq ?_)
    rw [List.map_ofFn, List.prod_ofFn]
    have he : ∀ i : Fin k, (pauliNorm ∘ fun i => signedOp (S (π i))) i = 1 :=
      fun i => pauliNorm_signedOp _
    rw [Finset.prod_congr rfl (fun i _ => he i), Finset.prod_const_one]
  have h2 := pauliNorm_sum_le (Finset.univ : Finset (Equiv.Perm (Fin k)))
    (fun π => (List.ofFn (fun i => signedOp (S (π i)))).prod)
  have h3 : ∑ π : Equiv.Perm (Fin k), pauliNorm (List.ofFn (fun i => signedOp (S (π i)))).prod
      ≤ (k ! : ℝ) := by
    calc _ ≤ ∑ _π : Equiv.Perm (Fin k), (1 : ℝ) := Finset.sum_le_sum (fun π _ => h1 π)
      _ = (k ! : ℝ) := by simp [Fintype.card_perm]
  have hk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have hn : ‖((k ! : ℂ)⁻¹)‖ = ((k ! : ℝ))⁻¹ := by
    rw [norm_inv]; congr 1; exact_mod_cast Complex.norm_natCast _
  rw [hn]
  calc (k ! : ℝ)⁻¹ * pauliNorm (∑ π : Equiv.Perm (Fin k),
        (List.ofFn (fun i => signedOp (S (π i)))).prod) ≤ (k ! : ℝ)⁻¹ * (k ! : ℝ) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (inv_nonneg.2 hk.le)
    _ = 1 := inv_mul_cancel₀ hk.ne'
lemma signedOp_anticomm {p q : Fin m} (hpq : (antiGraph H).Adj p q) :
    signedOp (termS H p) * signedOp (termS H q) =
      -(signedOp (termS H q) * signedOp (termS H p)) := by
  have h2 : pauliOp (termS H p).word * pauliOp (termS H q).word =
      -(pauliOp (termS H q).word * pauliOp (termS H p).word) := by convert hpq.2 <;> rfl
  unfold signedOp
  rw [smul_mul_smul_comm, smul_mul_smul_comm, h2, smul_neg,
    mul_comm (if (termS H p).negative = true then (-1 : ℂ) else 1)]
def lam (p q : Fin m) (R : Finset (Fin m)) : ℝ := if p ∈ R ∧ q ∈ R then 1 / 3 else 1
lemma sym_bound {k : ℕ} {p q : Fin m} (hpq : (antiGraph H).Adj p q) (w : Fin k → Fin m) :
    pauliNorm (symmetrizedProduct (fun j => termS H (w j))) ≤
      lam p q (Finset.univ.image w) := by
  unfold lam
  split_ifs with h
  · obtain ⟨hp, hq⟩ := h
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp hq
    obtain ⟨i, hi⟩ := hp
    obtain ⟨j, hj⟩ := hq
    have hij : i ≠ j := by
      rintro rfl; exact hpq.1 (hi.symm.trans hj)
    have := symmetrized_product_cancellation (fun j => termS H (w j))
      ⟨i, j, hij, by simp only [hi, hj]; exact signedOp_anticomm H hpq⟩
    simpa using this
  · exact pauliNorm_sym_le_one _
lemma image_comp_perm {k : ℕ} (w : Fin k → Fin m) (π : Equiv.Perm (Fin k)) :
    Finset.univ.image (w ∘ π) = Finset.univ.image w := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨π j, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨π.symm j, by simp⟩
lemma fk_norm_le (C : Finset (Fin m)) {p q : Fin m} (hpq : (antiGraph H).Adj p q)
    (hz : ∀ i, 0 ≤ termZ H β i) (k : ℕ) :
    pauliNorm (fk H β C k) ≤ (k ! : ℝ)⁻¹ * ∑ w ∈ Fintype.piFinset (fun _ : Fin k => C),
      (|Kr H β C (Finset.univ.image w)| * lam p q (Finset.univ.image w)) *
        ∏ j, termZ H β (w j) := by
  rw [fk_eq, sym_sum C (fun w => ((Kr H β C (Finset.univ.image w) *
      ∏ j, termZ H β (w j) : ℝ) : ℂ))]
  · rw [pauliNorm_smul]
    have hk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    have hn : ‖((k ! : ℂ)⁻¹)‖ = ((k ! : ℝ))⁻¹ := by
      rw [norm_inv]; congr 1; exact_mod_cast Complex.norm_natCast _
    rw [hn]
    refine mul_le_mul_of_nonneg_left ((pauliNorm_sum_le _ _).trans
      (Finset.sum_le_sum (fun w _ => ?_))) (inv_nonneg.2 hk.le)
    rw [pauliNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Finset.prod_nonneg (fun j _ => hz (w j)))]
    have hb := sym_bound H hpq w
    have h0 : 0 ≤ |Kr H β C (Finset.univ.image w)| * ∏ j, termZ H β (w j) :=
      mul_nonneg (abs_nonneg _) (Finset.prod_nonneg (fun j _ => hz (w j)))
    calc |Kr H β C (Finset.univ.image w)| * (∏ j, termZ H β (w j)) *
          pauliNorm (symmetrizedProduct (fun j => termS H (w j)))
        ≤ |Kr H β C (Finset.univ.image w)| * (∏ j, termZ H β (w j)) *
          lam p q (Finset.univ.image w) := mul_le_mul_of_nonneg_left hb h0
      _ = _ := by ring
  · intro w π
    simp only [image_comp_perm, Function.comp_apply]
    congr 2
    exact Equiv.prod_comp π (fun j => termZ H β (w j))
end Matrix
lemma partial_le {m : ℕ} (C : Finset (Fin m)) (G : Finset (Fin m) → ℝ) (hG : ∀ R, 0 ≤ G R)
    (z : Fin m → ℝ) (hz : ∀ i, 0 ≤ z i) (N : ℕ) :
    ∑ k ∈ Finset.range N, (k ! : ℝ)⁻¹ * ∑ w ∈ Fintype.piFinset (fun _ : Fin k => C),
        G (Finset.univ.image w) * ∏ j, z (w j) ≤
      ∑ R ∈ C.powerset, G R * ∏ i ∈ R, (Real.exp (z i) - 1) := by
  have hfib : ∀ k : ℕ, ∑ w ∈ Fintype.piFinset (fun _ : Fin k => C),
      G (Finset.univ.image w) * ∏ j, z (w j) =
      ∑ R ∈ C.powerset, G R * ∑ w ∈ (Fintype.piFinset (fun _ : Fin k => C)).filter
        (fun w => Finset.univ.image w = R), ∏ j, z (w j) := by
    intro k
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : Fin k → Fin m => Finset.univ.image w)
      (t := C.powerset)]
    · refine Finset.sum_congr rfl (fun R _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w hw => ?_)
      rw [(Finset.mem_filter.1 hw).2]
    · intro w hw
      rw [Finset.mem_powerset, Finset.image_subset_iff]
      exact fun j _ => Fintype.mem_piFinset.1 hw j
  simp_rw [hfib, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun R hR => ?_)
  rw [Finset.mem_powerset] at hR
  simp_rw [mul_left_comm _ (G R), ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hG R)
  refine sum_le_hasSum (Finset.range N) (fun k _ => ?_) (surj_words_hasSum m C R hR z)
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg (fun w _ => Finset.prod_nonneg (fun j _ => hz _)))
section Matrix2
variable {n m : ℕ} (H : PauliHamiltonian (Fin n) (Fin m)) (β : ℝ)
lemma ie_norm_le_series (C : Finset (Fin m)) {p q : Fin m} (hpq : (antiGraph H).Adj p q)
    (hz : ∀ i, 0 ≤ termZ H β i) :
    pauliNorm (inclusionExclusion H β C) ≤
      ∑ R ∈ C.powerset, (|Kr H β C R| * lam p q R) *
        ∏ i ∈ R, (Real.exp (termZ H β i) - 1) := by
  have ht := ((continuous_pauliNorm (Q := Fin n)).tendsto _).comp
    (ie_hasSum H β C).tendsto_sum_nat
  refine le_of_tendsto' ht (fun N => ?_)
  simp only [Function.comp_apply]
  refine (pauliNorm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun k _ => fk_norm_le H β C hpq hz k)).trans ?_
  refine partial_le C (fun R => |Kr H β C R| * lam p q R) (fun R => ?_) _ hz N
  refine mul_nonneg (abs_nonneg _) ?_
  unfold lam; split_ifs <;> norm_num
end Matrix2
end SPE_NB
namespace SPE_NB
open SharpPauliEntanglement.Exact
lemma tanh_eq_u (z : ℝ) :
    Real.tanh z = (Real.exp z ^ 2 - 1) / (Real.exp z ^ 2 + 1) := by
  rw [Real.tanh_eq, Real.exp_neg]
  have hu : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
  field_simp
lemma tanh_mono {a b : ℝ} (h : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  rw [tanh_eq_u, tanh_eq_u]
  have ha := Real.exp_pos a
  have hb := Real.exp_pos b
  have hab : Real.exp a ≤ Real.exp b := Real.exp_le_exp.2 h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul hab hab ha.le hb.le]
lemma tanh_nonneg' {z : ℝ} (hz : 0 ≤ z) : 0 ≤ Real.tanh z := by
  have := tanh_mono hz
  simpa using this
lemma per_i (z x : ℝ) (hz : 0 ≤ z) (hx : 0 < x) (hT : Real.tanh z ≤ x / (2 + x)) :
    ∃ A : ℝ, 1 ≤ A ∧ A ≤ 1 + x / 2 ∧
      (Real.cosh z)⁻¹ * (Real.exp z - 1) = Real.tanh z * ((A + 1) / 2) ∧
      (Real.cosh z)⁻¹ * (Real.exp z - 1) + (1 - (Real.cosh z)⁻¹) = Real.tanh z * A := by
  set u := Real.exp z with hu
  have hu1 : 1 ≤ u := Real.one_le_exp hz
  have hu0 : 0 < u := by linarith
  have hT' : u ^ 2 ≤ 1 + x := by
    rw [tanh_eq_u, ← hu, div_le_div_iff₀ (by positivity) (by positivity)] at hT
    nlinarith
  refine ⟨(3 * u - 1) / (u + 1), ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]
    have h1 : (u - 1) * (u + 1) ≤ x := by nlinarith
    have h2 : 4 * (u - 1) ≤ (u - 1) * (u + 1) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hu1))
        (by linarith : (0 : ℝ) ≤ u + 3)]
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ u + 1)]
  · rw [Real.cosh_eq, tanh_eq_u, ← hu, Real.exp_neg, ← hu]
    field_simp
    ring
  · rw [Real.cosh_eq, tanh_eq_u, ← hu, Real.exp_neg, ← hu]
    field_simp
    ring
lemma final_alg {m : ℕ} (C : Finset (Fin m)) {p q : Fin m} (hp : p ∈ C) (hq : q ∈ C)
    (hpq : p ≠ q) (a b : Fin m → ℝ) (K P : ℝ)
    (hab : ∀ i ∈ C, 0 ≤ a i + b i ∧ a i + b i ≤ K)
    (hpair : (a p + b p) * (a q + b q) - (2 / 3) * (a p * a q) ≤ P) (hP : 0 ≤ P) :
    ∑ R ∈ C.powerset, lam p q R * ((∏ i ∈ R, a i) * ∏ i ∈ C \ R, b i) ≤
      P * K ^ (C.card - 2) := by
  have hsub : ({p, q} : Finset (Fin m)) ⊆ C := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hp, hq⟩
  have hlam : ∀ R : Finset (Fin m), lam p q R =
      1 - (2 / 3) * (if ({p, q} : Finset (Fin m)) ⊆ R then 1 else 0) := by
    intro R
    unfold lam
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    split_ifs <;> norm_num
  have hall : ∑ R ∈ C.powerset, (∏ i ∈ R, a i) * ∏ i ∈ C \ R, b i = ∏ i ∈ C, (a i + b i) := by
    have := sup_sum C ∅ (Finset.empty_subset _) a b
    rw [Finset.filter_true_of_mem (fun B _ => Finset.empty_subset B)] at this
    simpa using this
  have hpart : ∑ R ∈ C.powerset, (if ({p, q} : Finset (Fin m)) ⊆ R then (1 : ℝ) else 0) *
      ((∏ i ∈ R, a i) * ∏ i ∈ C \ R, b i) =
      (a p * a q) * ∏ i ∈ C \ {p, q}, (a i + b i) := by
    have := sup_sum C {p, q} hsub a b
    rw [Finset.prod_pair hpq] at this
    rw [← this, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun R _ => ?_)
    split_ifs <;> simp
  have hsplit : ∏ i ∈ C, (a i + b i) =
      (∏ i ∈ C \ {p, q}, (a i + b i)) * ((a p + b p) * (a q + b q)) := by
    rw [← Finset.prod_pair hpq (f := fun i => a i + b i), Finset.prod_sdiff hsub]
  have hrw : ∑ R ∈ C.powerset, lam p q R * ((∏ i ∈ R, a i) * ∏ i ∈ C \ R, b i) =
      ((a p + b p) * (a q + b q) - (2 / 3) * (a p * a q)) *
        ∏ i ∈ C \ {p, q}, (a i + b i) := by
    simp_rw [hlam, sub_mul, one_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hall, hpart, hsplit]
    ring
  rw [hrw]
  have hnn : 0 ≤ ∏ i ∈ C \ {p, q}, (a i + b i) :=
    Finset.prod_nonneg (fun i hi => (hab i (Finset.mem_sdiff.1 hi).1).1)
  have hle : ∏ i ∈ C \ {p, q}, (a i + b i) ≤ K ^ (C.card - 2) := by
    have hc : (C \ {p, q}).card = C.card - 2 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hpq]
    rw [← hc, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun i hi => (hab i (Finset.mem_sdiff.1 hi).1).1)
      (fun i hi => (hab i (Finset.mem_sdiff.1 hi).1).2)
  calc ((a p + b p) * (a q + b q) - (2 / 3) * (a p * a q)) * ∏ i ∈ C \ {p, q}, (a i + b i)
      ≤ P * ∏ i ∈ C \ {p, q}, (a i + b i) := mul_le_mul_of_nonneg_right hpair hnn
    _ ≤ P * K ^ (C.card - 2) := mul_le_mul_of_nonneg_left hle hP
lemma pair_bound (τp τq Ap Aq x t : ℝ) (hx : 0 ≤ x) (hτp0 : 0 ≤ τp) (hτq0 : 0 ≤ τq)
    (hτp : τp ≤ t) (hτq : τq ≤ t) (h1p : 1 ≤ Ap) (h2p : Ap ≤ 1 + x / 2) (h1q : 1 ≤ Aq)
    (h2q : Aq ≤ 1 + x / 2) :
    (τp * Ap) * (τq * Aq) - (2 / 3) * ((τp * ((Ap + 1) / 2)) * (τq * ((Aq + 1) / 2))) ≤
      ((1 / 3 + x / 2) * (1 + x / 2)) * t ^ 2 := by
  have hB0 : 0 ≤ Ap * Aq - (Ap + 1) * (Aq + 1) / 6 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1p) (by linarith : (0 : ℝ) ≤ 5 * Aq - 1)]
  have hB1 : Ap * Aq - (Ap + 1) * (Aq + 1) / 6 ≤ (1 / 3 + x / 2) * (1 + x / 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h2q) (by linarith : (0 : ℝ) ≤ 5 * (1 + x / 2) - 1),
      mul_nonneg (sub_nonneg.2 h2p) (by linarith : (0 : ℝ) ≤ 5 * Aq - 1), sq_nonneg (x / 2)]
  have hττ : τp * τq ≤ t ^ 2 := by
    rw [sq]; exact mul_le_mul hτp hτq hτq0 (hτp0.trans hτp)
  have he : (τp * Ap) * (τq * Aq) - (2 / 3) * ((τp * ((Ap + 1) / 2)) * (τq * ((Aq + 1) / 2))) =
      (τp * τq) * (Ap * Aq - (Ap + 1) * (Aq + 1) / 6) := by ring
  rw [he]
  calc (τp * τq) * (Ap * Aq - (Ap + 1) * (Aq + 1) / 6)
      ≤ t ^ 2 * (Ap * Aq - (Ap + 1) * (Aq + 1) / 6) := mul_le_mul_of_nonneg_right hττ hB0
    _ ≤ t ^ 2 * ((1 / 3 + x / 2) * (1 + x / 2)) := mul_le_mul_of_nonneg_left hB1 (sq_nonneg t)
    _ = _ := by ring
lemma pow_fin (x t : ℝ) (c : ℕ) (hc : 2 ≤ c) :
    ((1 / 3 + x / 2) * (1 + x / 2)) * t ^ 2 * ((1 + x / 2) * t) ^ (c - 2) =
      t ^ c * ((1 / 3 + x / 2) * (1 + x / 2) ^ (c - 1)) := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 2 := ⟨c - 2, by omega⟩
  rw [show d + 2 - 2 = d by omega, show d + 2 - 1 = d + 1 by omega, mul_pow]
  ring
variable {V : Type}
def RelIn (G : SimpleGraph V) (C : Finset V) (a b : V) : Prop := a ∈ C ∧ b ∈ C ∧ G.Adj a b
theorem relIn_symm (G : SimpleGraph V) (C : Finset V) {a b : V} (h : RelIn G C a b) :
    RelIn G C b a := ⟨h.2.1, h.1, h.2.2.symm⟩
theorem rtg_symm (G : SimpleGraph V) (C : Finset V) {a b : V}
    (h : Relation.ReflTransGen (RelIn G C) a b) : Relation.ReflTransGen (RelIn G C) b a :=
  by
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (relIn_symm G C hbc) ih
theorem rtg_mono (G : SimpleGraph V) {C D : Finset V} (hCD : C ⊆ D) {a b : V}
    (h : Relation.ReflTransGen (RelIn G C) a b) : Relation.ReflTransGen (RelIn G D) a b :=
  Relation.ReflTransGen.mono (fun _ _ h => ⟨hCD h.1, hCD h.2.1, h.2.2⟩) _ _ h
theorem preconnected_iff (G : SimpleGraph V) (C : Finset V) :
    (G.induce (C : Set V)).Preconnected ↔
      ∀ v ∈ C, ∀ w ∈ C, Relation.ReflTransGen (RelIn G C) v w := by
  constructor
  · intro h v hv w hw
    have hr := h ⟨v, hv⟩ ⟨w, hw⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have := Relation.ReflTransGen.lift (fun x : (C : Set V) => (x : V))
      (p := RelIn G C) (fun a b hab => ⟨a.2, b.2, by simpa using hab⟩) _ _ hr
    simpa using this
  · intro h x y
    have hr := h x.1 x.2 y.1 y.2
    have key : ∀ w, Relation.ReflTransGen (RelIn G C) x.1 w → ∀ hw : w ∈ C,
        (G.induce (C : Set V)).Reachable x ⟨w, hw⟩ := by
      intro w hxw
      induction hxw with
      | refl => intro hw; exact SimpleGraph.Reachable.refl _
      | tail _ hbc ih =>
        intro hw
        refine (ih hbc.1).trans ?_
        exact SimpleGraph.Adj.reachable (by simpa using hbc.2.2)
    exact key y.1 hr y.2
theorem mem_components_iff (G : SimpleGraph V) [DecidableEq V] (U C : Finset V) :
    C ∈ components G U ↔ C ⊆ U ∧ C.Nonempty ∧
      (∀ v ∈ C, ∀ w ∈ C, Relation.ReflTransGen (RelIn G C) v w) ∧
      (∀ i ∈ C, ∀ j ∈ U, G.Adj i j → j ∈ C) := by
  unfold components ConnectedSet
  simp only [Finset.mem_filter, Finset.mem_powerset, preconnected_iff]
  tauto
def compOf (G : SimpleGraph V) [DecidableEq V] (U : Finset V) (v : V) : Finset V :=
  U.filter (fun w => Relation.ReflTransGen (RelIn G U) v w)
theorem rtg_in_comp (G : SimpleGraph V) [DecidableEq V] (U : Finset V) (v : V) (w : V)
    (h : Relation.ReflTransGen (RelIn G U) v w) (hv : v ∈ U) :
    Relation.ReflTransGen (RelIn G (compOf G U v)) v w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hvb hbc ih =>
    refine Relation.ReflTransGen.tail ih ⟨?_, ?_, hbc.2.2⟩
    · exact Finset.mem_filter.2 ⟨hbc.1, hvb⟩
    · exact Finset.mem_filter.2 ⟨hbc.2.1, hvb.tail hbc⟩
theorem compOf_mem (G : SimpleGraph V) [DecidableEq V] (U : Finset V) (v : V) (hv : v ∈ U) :
    compOf G U v ∈ components G U := by
  rw [mem_components_iff]
  refine ⟨Finset.filter_subset _ _, ⟨v, Finset.mem_filter.2 ⟨hv, .refl⟩⟩, ?_, ?_⟩
  · intro a ha b hb
    have ha' := rtg_in_comp G U v a (Finset.mem_filter.1 ha).2 hv
    have hb' := rtg_in_comp G U v b (Finset.mem_filter.1 hb).2 hv
    exact (rtg_symm G _ ha').trans hb'
  · intro i hi j hj hij
    have hi' := Finset.mem_filter.1 hi
    exact Finset.mem_filter.2 ⟨hj, hi'.2.tail ⟨hi'.1, hj, hij⟩⟩
theorem eq_compOf (G : SimpleGraph V) [DecidableEq V] (U C : Finset V) (hC : C ∈ components G U)
    (v : V) (hv : v ∈ C) : C = compOf G U v := by
  rw [mem_components_iff] at hC
  obtain ⟨hCU, -, hconn, hclosed⟩ := hC
  ext w
  constructor
  · intro hw
    exact Finset.mem_filter.2 ⟨hCU hw, rtg_mono G hCU (hconn v hv w hw)⟩
  · intro hw
    have key : ∀ x, Relation.ReflTransGen (RelIn G U) v x → x ∈ C := by
      intro x hx
      induction hx with
      | refl => exact hv
      | tail _ hbc ih => exact hclosed _ ih _ hbc.2.1 hbc.2.2
    exact key w (Finset.mem_filter.1 hw).2
theorem comp_eq_of_mem (G : SimpleGraph V) [DecidableEq V] (U C D : Finset V)
    (hC : C ∈ components G U) (hD : D ∈ components G U) (v : V) (hvC : v ∈ C) (hvD : v ∈ D) :
    C = D := by
  rw [eq_compOf G U C hC v hvC, eq_compOf G U D hD v hvD]
theorem comp_subset (G : SimpleGraph V) [DecidableEq V] {U C : Finset V}
    (hC : C ∈ components G U) : C ⊆ U := ((mem_components_iff G U C).1 hC).1
theorem comp_nonempty (G : SimpleGraph V) [DecidableEq V] {U C : Finset V}
    (hC : C ∈ components G U) : C.Nonempty := ((mem_components_iff G U C).1 hC).2.1
theorem biUnion_components (G : SimpleGraph V) [DecidableEq V] (U : Finset V) :
    (components G U).biUnion id = U := by
  ext v
  simp only [Finset.mem_biUnion, id]
  constructor
  · rintro ⟨C, hC, hv⟩; exact comp_subset G hC hv
  · intro hv
    exact ⟨compOf G U v, compOf_mem G U v hv, Finset.mem_filter.2 ⟨hv, .refl⟩⟩
theorem components_pairwiseDisjoint (G : SimpleGraph V) [DecidableEq V] (U : Finset V) :
    ((components G U : Set (Finset V))).PairwiseDisjoint id := by
  intro C hC D hD hne
  rw [Function.onFun, id, id, Finset.disjoint_left]
  intro v hvC hvD
  exact hne (comp_eq_of_mem G U C D hC hD v hvC hvD)
lemma comp_edge {V : Type} [DecidableEq V] (G : SimpleGraph V) {U C : Finset V}
    (hC : C ∈ components G U) (h2 : 2 ≤ C.card) : ∃ p ∈ C, ∃ q ∈ C, G.Adj p q := by
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.1 h2
  have hconn := ((mem_components_iff G U C).1 hC).2.2.1 v hv w hw
  rcases Relation.ReflTransGen.cases_head hconn with h | ⟨c, hvc, _⟩
  · exact absurd h hvw
  · exact ⟨v, hvc.1, c, hvc.2.1, hvc.2.2⟩
section Mat
variable {n m : ℕ} (H : PauliHamiltonian (Fin n) (Fin m)) (β : ℝ)
lemma Kr_eq (C R : Finset (Fin m)) (hR : R ⊆ C) :
    Kr H β C R = (∏ i ∈ R, (Real.cosh (termZ H β i))⁻¹) *
      ∏ i ∈ C \ R, ((Real.cosh (termZ H β i))⁻¹ - 1) := by
  unfold Kr
  have := sup_sum C R hR (fun i => (Real.cosh (termZ H β i))⁻¹) (fun _ => (-1 : ℝ))
  simp_rw [← sub_eq_add_neg] at this
  rw [← this]
  refine Finset.sum_congr rfl (fun B hB => ?_)
  simp only [Finset.mem_filter, Finset.mem_powerset] at hB
  rw [Finset.prod_const, Finset.card_sdiff_of_subset hB.1, Finset.prod_inv_distrib, mul_comm]
lemma abs_Kr_mul (C R : Finset (Fin m)) (hR : R ⊆ C) :
    |Kr H β C R| * ∏ i ∈ R, (Real.exp (termZ H β i) - 1) =
      (∏ i ∈ R, (Real.cosh (termZ H β i))⁻¹ * (Real.exp (termZ H β i) - 1)) *
        ∏ i ∈ C \ R, (1 - (Real.cosh (termZ H β i))⁻¹) := by
  rw [Kr_eq H β C R hR, abs_mul, Finset.abs_prod, Finset.abs_prod, Finset.prod_mul_distrib]
  have h1 : ∀ i, |(Real.cosh (termZ H β i))⁻¹| = (Real.cosh (termZ H β i))⁻¹ :=
    fun i => abs_of_pos (inv_pos.2 (Real.cosh_pos _))
  have h2 : ∀ i, |(Real.cosh (termZ H β i))⁻¹ - 1| = 1 - (Real.cosh (termZ H β i))⁻¹ := by
    intro i
    rw [abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ (Real.one_le_cosh _)))
  simp_rw [h1, h2]
  ring
lemma comm_of_not_adj {i j : Fin m} (h : ¬ (antiGraph H).Adj i j) :
    Commute (pauliOp (H.term i)) (pauliOp (H.term j)) := by
  rcases pauliOp_commute_or_anticommute (H.term i) (H.term j) with hc | ha
  · convert hc
  · by_cases hij : i = j
    · subst hij; exact Commute.refl _
    · exact absurd ⟨hij, ha⟩ h
lemma ne_union (B1 B2 : Finset (Fin m)) (hd : Disjoint B1 B2)
    (hc : ∀ i ∈ B1, ∀ j ∈ B2, Commute (pauliOp (H.term i)) (pauliOp (H.term j))) :
    normalizedExp H β (B1 ∪ B2) = normalizedExp H β B1 * normalizedExp H β B2 := by
  unfold normalizedExp
  have hcomm : Commute (∑ i ∈ B1, (-β * H.coeff i : ℂ) • pauliOp (H.term i))
      (∑ j ∈ B2, (-β * H.coeff j : ℂ) • pauliOp (H.term j)) := by
    refine Commute.sum_left _ _ _ (fun i hi => Commute.sum_right _ _ _ (fun j hj => ?_))
    exact ((hc i hi j hj).smul_left _).smul_right _
  rw [Finset.prod_union hd, Finset.sum_union hd, Matrix.exp_add_of_commute _ _ hcomm,
    smul_mul_smul_comm, mul_inv]
lemma ie_union (C D : Finset (Fin m)) (hd : Disjoint C D)
    (hc : ∀ i ∈ C, ∀ j ∈ D, Commute (pauliOp (H.term i)) (pauliOp (H.term j))) :
    inclusionExclusion H β (C ∪ D) = inclusionExclusion H β C * inclusionExclusion H β D := by
  unfold inclusionExclusion
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun B => (B ∩ C, B ∩ D)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    simp only [Finset.mem_powerset, Finset.mem_product] at hB ⊢
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · intro p hp
    simp only [Finset.mem_powerset, Finset.mem_product] at hp ⊢
    exact Finset.union_subset_union hp.1 hp.2
  · intro B hB
    simp only [Finset.mem_powerset] at hB
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hB]
  · intro p hp
    simp only [Finset.mem_powerset, Finset.mem_product] at hp
    have h1 : (p.1 ∪ p.2) ∩ C = p.1 := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxC⟩
        · exact hx
        · exact absurd hxC (Finset.disjoint_right.1 hd (hp.2 hx))
      · intro hx; exact ⟨Or.inl hx, hp.1 hx⟩
    have h2 : (p.1 ∪ p.2) ∩ D = p.2 := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxD⟩
        · exact absurd hxD (Finset.disjoint_left.1 hd (hp.1 hx))
        · exact hx
      · intro hx; exact ⟨Or.inr hx, hp.2 hx⟩
    rw [h1, h2]
  · intro B hB
    simp only [Finset.mem_powerset] at hB
    have hBe : (B ∩ C) ∪ (B ∩ D) = B := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hB]
    have hdisj : Disjoint (B ∩ C) (B ∩ D) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hd)
    have hcard : B.card = (B ∩ C).card + (B ∩ D).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hBe]
    have hc1 := Finset.card_le_card (Finset.inter_subset_right : B ∩ C ⊆ C)
    have hc2 := Finset.card_le_card (Finset.inter_subset_right : B ∩ D ⊆ D)
    have hNE := ne_union H β (B ∩ C) (B ∩ D) hdisj
      (fun i hi j hj => hc i (Finset.mem_inter.1 hi).2 j (Finset.mem_inter.1 hj).2)
    rw [hBe] at hNE
    rw [Finset.card_union_of_disjoint hd, hNE,
      show C.card + D.card - B.card = (C.card - (B ∩ C).card) + (D.card - (B ∩ D).card) by omega,
      pow_add, smul_mul_smul_comm]
lemma pn1 : pauliNorm (1 : Op (Fin n)) = 1 := by
  convert pauliNorm_one (Q := Fin n)
lemma pnml (M N : Op (Fin n)) : pauliNorm (M * N) ≤ pauliNorm M * pauliNorm N := by
  convert pauliNorm_mul_le M N
lemma esi (M : Op (Fin n)) (hM : M * M = 1) (c : ℂ) :
    NormedSpace.exp (c • M) = Complex.cosh c • (1 : Op (Fin n)) + Complex.sinh c • M := by
  have := exp_smul_involution M (by convert hM) c
  convert this
lemma soms (S : SignedPauli (Fin n)) : signedOp S * signedOp S = 1 := by
  convert signedOp_mul_self S
lemma ie_empty : inclusionExclusion H β (∅ : Finset (Fin m)) = 1 := by
  simp [inclusionExclusion, normalizedExp]
lemma ie_single (i : Fin m) :
    inclusionExclusion H β {i} =
      (((Real.cosh (termZ H β i))⁻¹ * Real.sinh (termZ H β i) : ℝ) : ℂ) •
        signedOp (termS H i) := by
  have hc : (Real.cosh (termZ H β i) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.cosh_pos _).ne'
  have hNE1 : normalizedExp H β {i} = ((Real.cosh (termZ H β i) : ℂ))⁻¹ •
      ((Real.cosh (termZ H β i) : ℂ) • (1 : Op (Fin n)) +
        (Real.sinh (termZ H β i) : ℂ) • signedOp (termS H i)) := by
    unfold normalizedExp
    rw [Finset.prod_singleton, Finset.sum_singleton, X_eq H β i, esi _ (soms _),
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  have hNE0 : normalizedExp H β (∅ : Finset (Fin m)) = 1 := by
    simp [normalizedExp]
  unfold inclusionExclusion
  have hps : ({i} : Finset (Fin m)).powerset = {∅, {i}} := by
    ext B; simp [Finset.subset_singleton_iff]
  rw [hps, Finset.sum_pair (Finset.singleton_ne_empty i).symm, hNE0, hNE1,
    smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, smul_smul]
  simp only [Finset.card_singleton, Finset.card_empty, Nat.sub_zero, Nat.sub_self, pow_one,
    pow_zero, one_smul, neg_one_smul]
  push_cast
  abel
lemma ie_single_norm (i : Fin m) (hz : 0 ≤ termZ H β i) :
    pauliNorm (inclusionExclusion H β {i}) = Real.tanh (termZ H β i) := by
  rw [ie_single, pauliNorm_smul, pauliNorm_signedOp, mul_one, Complex.norm_real,
    Real.norm_eq_abs, Real.tanh_eq_sinh_div_cosh, div_eq_inv_mul]
  exact abs_of_nonneg (mul_nonneg (inv_nonneg.2 (Real.cosh_pos _).le) (Real.sinh_nonneg_iff.2 hz))
lemma ie_biUnion (𝒞 : Finset (Finset (Fin m)))
    (hd : (𝒞 : Set (Finset (Fin m))).PairwiseDisjoint id)
    (hc : ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, C ≠ D → ∀ i ∈ C, ∀ j ∈ D,
      Commute (pauliOp (H.term i)) (pauliOp (H.term j))) :
    pauliNorm (inclusionExclusion H β (𝒞.biUnion id)) ≤
      ∏ C ∈ 𝒞, pauliNorm (inclusionExclusion H β C) := by
  induction 𝒞 using Finset.induction_on with
  | empty => simp [ie_empty, pn1]
  | insert C 𝒞 hC ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert hC]
    have hne : ∀ D ∈ 𝒞, C ≠ D := fun D hD h => hC (h ▸ hD)
    have hdisj : Disjoint (id C) (𝒞.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      intro D hD
      have := hd (Finset.mem_coe.2 (Finset.mem_insert_self C 𝒞))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hD)) (hne D hD)
      simpa [Function.onFun] using this
    rw [ie_union H β (id C) (𝒞.biUnion id) hdisj]
    · refine (pnml _ _).trans (mul_le_mul_of_nonneg_left (ih ?_ ?_) (pauliNorm_nonneg _))
      · exact hd.subset (Finset.coe_subset.2 (Finset.subset_insert _ _))
      · intro C' hC' D hD h
        exact hc C' (Finset.mem_insert_of_mem hC') D (Finset.mem_insert_of_mem hD) h
    · intro i hi j hj
      obtain ⟨D, hD, hjD⟩ := Finset.mem_biUnion.1 hj
      exact hc C (Finset.mem_insert_self C 𝒞) D (Finset.mem_insert_of_mem hD) (hne D hD)
        i hi j hjD
lemma comp_bound (C : Finset (Fin m)) {p q : Fin m} (hp : p ∈ C) (hq : q ∈ C)
    (hpq : (antiGraph H).Adj p q) (x t : ℝ) (hx : 0 < x) (ht0 : 0 ≤ t)
    (htx : t ≤ x / (2 + x)) (hz : ∀ i, 0 ≤ termZ H β i)
    (hτ : ∀ i, Real.tanh (termZ H β i) ≤ t) :
    pauliNorm (inclusionExclusion H β C) ≤
      t ^ C.card * ((1 / 3 + x / 2) * (1 + x / 2) ^ (C.card - 1)) := by
  have hper := fun i => per_i (termZ H β i) x (hz i) hx ((hτ i).trans htx)
  choose A hA1 hA2 hAa hAs using hper
  have h2 : 2 ≤ C.card := Finset.one_lt_card.2 ⟨p, hp, q, hq, hpq.1⟩
  have step2 : ∑ R ∈ C.powerset, (|Kr H β C R| * lam p q R) *
      ∏ i ∈ R, (Real.exp (termZ H β i) - 1) =
      ∑ R ∈ C.powerset, lam p q R *
        ((∏ i ∈ R, (Real.cosh (termZ H β i))⁻¹ * (Real.exp (termZ H β i) - 1)) *
          ∏ i ∈ C \ R, (1 - (Real.cosh (termZ H β i))⁻¹)) := by
    refine Finset.sum_congr rfl (fun R hR => ?_)
    rw [mul_comm |Kr H β C R| (lam p q R), mul_assoc,
      abs_Kr_mul H β C R (Finset.mem_powerset.1 hR)]
  have hfa := final_alg C hp hq hpq.1
    (fun i => (Real.cosh (termZ H β i))⁻¹ * (Real.exp (termZ H β i) - 1))
    (fun i => 1 - (Real.cosh (termZ H β i))⁻¹) ((1 + x / 2) * t)
    (((1 / 3 + x / 2) * (1 + x / 2)) * t ^ 2) ?_ ?_ (by positivity)
  · refine (ie_norm_le_series H β C hpq hz).trans ?_
    rw [step2]
    refine hfa.trans (le_of_eq ?_)
    exact pow_fin x t C.card h2
  · intro i _
    rw [hAs i]
    have hτ0 := tanh_nonneg' (hz i)
    refine ⟨mul_nonneg hτ0 (by linarith [hA1 i]), ?_⟩
    rw [mul_comm (1 + x / 2) t]
    exact mul_le_mul (hτ i) (hA2 i) (by linarith [hA1 i]) ht0
  · rw [hAs p, hAs q, hAa p, hAa q]
    exact pair_bound _ _ _ _ x t hx.le (tanh_nonneg' (hz p)) (tanh_nonneg' (hz q)) (hτ p) (hτ q)
      (hA1 p) (hA2 p) (hA1 q) (hA2 q)
end Mat
end SPE_NB
namespace SPE_NB
open SharpPauliEntanglement.Exact
theorem main_bound {n m : ℕ} (H : PauliHamiltonian (Fin n) (Fin m))
    (Δ : ℕ) (hΔ : 2 ≤ Δ) (J β : ℝ) (hβ : 0 < β)
    (hcoeff : ∀ i, |H.coeff i| ≤ J)
    (htemp : β * J ≤ criticalZ Δ) (U : Finset (Fin m)) :
    pauliNorm (inclusionExclusion H β U) ≤
      criticalT Δ ^ U.card * redWeight (antiGraph H) Δ U := by
  obtain ⟨hx0, -, -, ht0, htx, -, -, htanh⟩ := threshold_params Δ hΔ
  have hz : ∀ i, 0 ≤ termZ H β i := fun i => mul_nonneg hβ.le (abs_nonneg _)
  have hτ : ∀ i, Real.tanh (termZ H β i) ≤ criticalT Δ := by
    intro i
    rw [← htanh]
    apply tanh_mono
    unfold termZ
    exact (mul_le_mul_of_nonneg_left (hcoeff i) hβ.le).trans htemp
  have hcomp : ∀ C ∈ components (antiGraph H) U,
      pauliNorm (inclusionExclusion H β C) ≤ criticalT Δ ^ C.card *
        (if C.card ≥ 2 then eta Δ * alpha Δ ^ (C.card - 1) else 1) := by
    intro C hC
    split_ifs with h2
    · obtain ⟨p, hp, q, hq, hpq⟩ := comp_edge _ hC h2
      have := comp_bound H β C hp hq hpq (criticalX Δ) (criticalT Δ) hx0 ht0.le htx hz hτ
      unfold eta alpha
      exact this
    · have h1 : C.card = 1 := by
        have := (comp_nonempty _ hC).card_pos
        omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
      rw [ie_single_norm H β i (hz i), Finset.card_singleton, pow_one, mul_one]
      exact hτ i
  have hcm : ∀ C ∈ components (antiGraph H) U, ∀ D ∈ components (antiGraph H) U, C ≠ D →
      ∀ i ∈ C, ∀ j ∈ D, Commute (pauliOp (H.term i)) (pauliOp (H.term j)) := by
    intro C hC D hD hne i hi j hj
    apply comm_of_not_adj
    intro hij
    have hclosed := ((mem_components_iff _ U C).1 hC).2.2.2
    have hjC := hclosed i hi j (comp_subset _ hD hj) hij
    exact hne (comp_eq_of_mem _ U C D hC hD j hjC hj)
  have hU := biUnion_components (antiGraph H) U
  calc pauliNorm (inclusionExclusion H β U)
      = pauliNorm (inclusionExclusion H β ((components (antiGraph H) U).biUnion id)) := by
        rw [hU]
    _ ≤ ∏ C ∈ components (antiGraph H) U, pauliNorm (inclusionExclusion H β C) :=
        ie_biUnion H β _ (components_pairwiseDisjoint _ U) hcm
    _ ≤ ∏ C ∈ components (antiGraph H) U, (criticalT Δ ^ C.card *
          (if C.card ≥ 2 then eta Δ * alpha Δ ^ (C.card - 1) else 1)) :=
        Finset.prod_le_prod (fun _ _ => pauliNorm_nonneg _) hcomp
    _ = criticalT Δ ^ (∑ C ∈ components (antiGraph H) U, C.card) *
          redWeight (antiGraph H) Δ U := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        rfl
    _ = criticalT Δ ^ U.card * redWeight (antiGraph H) Δ U := by
        congr 2
        conv_rhs => rw [← hU]
        rw [Finset.card_biUnion (components_pairwiseDisjoint _ U)]
        rfl
end SPE_NB
open SharpPauliEntanglement.Exact
theorem solution {n m : ℕ} (H : PauliHamiltonian (Fin n) (Fin m))
    (Δ : ℕ) (hΔ : 2 ≤ Δ) (hm : 0 < m) (J β : ℝ) (hJ : 0 ≤ J) (hβ : 0 < β)
    (hcoeff : ∀ i, |H.coeff i| ≤ J) (hdegree : DegreeBound (overlapGraph H) Δ)
    (htemp : β * J ≤ criticalZ Δ) (U : Finset (Fin m)) :
    pauliNorm (inclusionExclusion H β U) ≤
      criticalT Δ ^ U.card * redWeight (antiGraph H) Δ U :=
  SPE_NB.main_bound H Δ hΔ J β hβ hcoeff htemp U
