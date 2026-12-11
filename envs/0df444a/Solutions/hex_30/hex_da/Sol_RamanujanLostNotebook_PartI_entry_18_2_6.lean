-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_6
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T04:23:25.806995+00:00
-- url     : https://prove2.me/submissions/12cc90a7-12cc-4015-b518-6570a673006f

import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Theorems.hex_74.hex_17.Thm_RamanujanLostNotebook_PartI_entry_18_2_2

set_option autoImplicit false

open RamanujanLostNotebook.PartI

section Entry1826Helpers

/-! ### Step 1: Equivalences and integer/natural exponent arithmetic -/

private lemma two_mul_tri_nat (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
  rcases Nat.even_or_odd' k with ⟨c, rfl | rfl⟩
  · have h : 2 * c * (2 * c + 1) = (c * (2 * c + 1)) * 2 := by ring
    rw [h, Nat.mul_div_cancel _ (by norm_num)]
    ring
  · have h : (2 * c + 1) * (2 * c + 1 + 1) = ((2 * c + 1) * (c + 1)) * 2 := by ring
    rw [h, Nat.mul_div_cancel _ (by norm_num)]
    ring

private lemma le_tri_nat (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  have h2 := two_mul_tri_nat k
  rcases k with _ | m
  · simp
  · have hmul : 2 * (m + 1) ≤ (m + 1) * (m + 1 + 1) := by nlinarith
    omega

private def eInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl n => (n : ℤ)
    | Sum.inr n => -((n : ℤ) + 1)
  invFun m := if 0 ≤ m then Sum.inl m.natAbs else Sum.inr (m.natAbs - 1)
  left_inv x := by
    cases x with
    | inl n =>
      dsimp
    | inr n =>
      dsimp
      have h : ¬ ((0 : ℤ) ≤ -((n : ℤ) + 1)) := by omega
      rw [if_neg h]
      have ha : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
      rw [ha]
      simp
  right_inv m := by
    dsimp
    by_cases h : 0 ≤ m
    · rw [if_pos h]
      dsimp
      omega
    · rw [if_neg h]
      dsimp
      omega

private def triInt (m : ℤ) : ℕ :=
  if 0 ≤ m then m.natAbs * (m.natAbs + 1) / 2
  else (m.natAbs - 1) * m.natAbs / 2

private lemma triInt_inl (n : ℕ) : triInt (eInt (Sum.inl n)) = n * (n + 1) / 2 := by
  dsimp [eInt, triInt]

private lemma triInt_inr (n : ℕ) : triInt (eInt (Sum.inr n)) = n * (n + 1) / 2 := by
  dsimp [eInt, triInt]
  have h : ¬ ((0 : ℤ) ≤ -((n : ℤ) + 1)) := by omega
  rw [if_neg h]
  have ha : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
  rw [ha]
  simp

private lemma eight_mul_triInt_eInt (x : ℕ ⊕ ℕ) :
    (8 : ℤ) * (triInt (eInt x) : ℤ) + 1 = (2 * eInt x + 1) ^ 2 := by
  cases x with
  | inl n =>
    rw [triInt_inl]
    dsimp [eInt]
    have h2 : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, two_mul_tri_nat]; push_cast; ring
    calc (8 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) + 1
        = 4 * ((2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ)) + 1 := by ring
      _ = 4 * ((n : ℤ) * ((n : ℤ) + 1)) + 1 := by rw [h2]
      _ = (2 * (n : ℤ) + 1) ^ 2 := by ring
  | inr n =>
    rw [triInt_inr]
    dsimp [eInt]
    have h2 : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, two_mul_tri_nat]; push_cast; ring
    calc (8 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) + 1
        = 4 * ((2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ)) + 1 := by ring
      _ = 4 * ((n : ℤ) * ((n : ℤ) + 1)) + 1 := by rw [h2]
      _ = (2 * -((n : ℤ) + 1) + 1) ^ 2 := by ring

private lemma eight_mul_triInt_add_one (m : ℤ) :
    (8 : ℤ) * (triInt m : ℤ) + 1 = (2 * m + 1) ^ 2 := by
  simpa using eight_mul_triInt_eInt (eInt.symm m)

private def ePair : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl p => (p.1 + p.2, p.1 - p.2)
    | Sum.inr p => (p.1 + p.2 + 1, p.1 - p.2)
  invFun q :=
    if (q.1 + q.2) % 2 = 0 then Sum.inl ((q.1 + q.2) / 2, (q.1 - q.2) / 2)
    else Sum.inr ((q.1 + q.2 - 1) / 2, (q.1 - q.2 - 1) / 2)
  left_inv x := by
    cases x with
    | inl p =>
      rcases p with ⟨a, b⟩
      dsimp
      have h : (a + b + (a - b)) % 2 = 0 := by omega
      rw [if_pos h]
      congr 1
      exact Prod.ext (by omega) (by omega)
    | inr p =>
      rcases p with ⟨a, b⟩
      dsimp
      have h : ¬ ((a + b + 1 + (a - b)) % 2 = 0) := by omega
      rw [if_neg h]
      congr 1
      exact Prod.ext (by omega) (by omega)
  right_inv q := by
    rcases q with ⟨u, v⟩
    dsimp
    by_cases h : (u + v) % 2 = 0
    · rw [if_pos h]
      dsimp
      exact Prod.ext (by omega) (by omega)
    · rw [if_neg h]
      dsimp
      exact Prod.ext (by omega) (by omega)

private lemma int_cast_natAbs_sq (x : ℤ) : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by
  cases x with
  | ofNat n => simp
  | negSucc n =>
    push_cast
    simp

private lemma even_pair_sq (a b : ℤ) :
    (a + b).natAbs ^ 2 + (a - b).natAbs ^ 2 = 2 * a.natAbs ^ 2 + 2 * b.natAbs ^ 2 := by
  have hz : (((a + b).natAbs ^ 2 + (a - b).natAbs ^ 2 : ℕ) : ℤ) =
      ((2 * a.natAbs ^ 2 + 2 * b.natAbs ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      int_cast_natAbs_sq, int_cast_natAbs_sq, int_cast_natAbs_sq, int_cast_natAbs_sq]
    push_cast
    ring
  exact Int.ofNat.inj hz

private lemma odd_pair_sq (a b : ℤ) :
    (a + b + 1).natAbs ^ 2 + (a - b).natAbs ^ 2 =
      4 * triInt a + 4 * triInt b + 1 := by
  have ha := eight_mul_triInt_add_one a
  have hb := eight_mul_triInt_add_one b
  have hz : (2 : ℤ) * (((a + b + 1).natAbs ^ 2 + (a - b).natAbs ^ 2 : ℕ) : ℤ) =
      (2 : ℤ) * ((4 * triInt a + 4 * triInt b + 1 : ℕ) : ℤ) := by
    rw [Nat.cast_add, int_cast_natAbs_sq, int_cast_natAbs_sq]
    push_cast
    linarith
  have hz' : (((a + b + 1).natAbs ^ 2 + (a - b).natAbs ^ 2 : ℕ) : ℤ) =
      ((4 * triInt a + 4 * triInt b + 1 : ℕ) : ℤ) := by
    linarith
  exact Int.ofNat.inj hz'

/-! ### Step 2: Summability and `tsum` over `Sum` and `Prod` -/

private lemma summable_sum_compl {α β : Type*} {f : α ⊕ β → ℂ}
    (h1 : Summable (fun a => f (Sum.inl a))) (h2 : Summable (fun b => f (Sum.inr b))) :
    Summable f ∧ (∑' x, f x) = (∑' a, f (Sum.inl a)) + (∑' b, f (Sum.inr b)) := by
  have hs := h1.hasSum.sum h2.hasSum
  exact ⟨hs.summable, hs.tsum_eq⟩

private lemma summable_pow_of_le {q : ℂ} (hq : ‖q‖ < 1) {e : ℕ → ℕ} (he : ∀ n, n ≤ e n) :
    Summable (fun n : ℕ => q ^ (e n)) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg q) hq) (fun n => ?_)
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (he n)

private lemma summable_thetaPsi_term {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ (n * (n + 1) / 2)) :=
  summable_pow_of_le hq le_tri_nat

private lemma summable_thetaPhi_term {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun m : ℤ => q ^ (m.natAbs ^ 2)) := by
  let f : ℤ → ℂ := fun m => q ^ (m.natAbs ^ 2)
  rw [← eInt.summable_iff (f := f)]
  have h1 : Summable (fun n : ℕ => (f ∘ eInt) (Sum.inl n)) := by
    have heq : (fun n : ℕ => (f ∘ eInt) (Sum.inl n)) = (fun n : ℕ => q ^ (n ^ 2)) := by
      ext n; dsimp [f, eInt]
    rw [heq]
    exact summable_pow_of_le hq (fun n => by nlinarith)
  have h2 : Summable (fun n : ℕ => (f ∘ eInt) (Sum.inr n)) := by
    have heq : (fun n : ℕ => (f ∘ eInt) (Sum.inr n)) = (fun n : ℕ => q ^ ((n + 1) ^ 2)) := by
      ext n
      dsimp [f, eInt]
      have ha : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
      rw [ha]
    rw [heq]
    exact summable_pow_of_le hq (fun n => by nlinarith)
  exact (summable_sum_compl h1 h2).1

private lemma summable_triInt_term {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun m : ℤ => w ^ (triInt m)) ∧
      (∑' m : ℤ, w ^ (triInt m)) = 2 * thetaPsi w := by
  let f : ℤ → ℂ := fun m => w ^ (triInt m)
  have h1 : Summable (fun n : ℕ => (f ∘ eInt) (Sum.inl n)) := by
    dsimp [f]; simp_rw [triInt_inl]; exact summable_thetaPsi_term hw
  have h2 : Summable (fun n : ℕ => (f ∘ eInt) (Sum.inr n)) := by
    dsimp [f]; simp_rw [triInt_inr]; exact summable_thetaPsi_term hw
  obtain ⟨hsum_comp, htsum_comp⟩ := summable_sum_compl (f := f ∘ eInt) h1 h2
  have hsum : Summable f := (eInt.summable_iff (f := f)).mp hsum_comp
  refine ⟨hsum, ?_⟩
  change (∑' m : ℤ, f m) = 2 * thetaPsi w
  rw [← eInt.tsum_eq f]
  change (∑' x : ℕ ⊕ ℕ, (f ∘ eInt) x) = 2 * thetaPsi w
  rw [htsum_comp]
  dsimp [f, thetaPsi]
  simp_rw [triInt_inl, triInt_inr]
  ring

private lemma tsum_prod_mul {ι κ : Type*} {f : ι → ℂ} {g : κ → ℂ}
    (hf : Summable f) (hg : Summable g) :
    Summable (fun p : ι × κ => f p.1 * g p.2) ∧
      (∑' x, f x) * (∑' y, g y) = ∑' p : ι × κ, f p.1 * g p.2 := by
  have hnorm : Summable (fun p : ι × κ => ‖f p.1 * g p.2‖) := by
    simp_rw [norm_mul]
    exact Summable.mul_of_nonneg hf.norm hg.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hfg : Summable (fun p : ι × κ => f p.1 * g p.2) := summable_norm_iff.mp hnorm
  exact ⟨hfg, tsum_mul_tsum_of_summable_norm hf.norm hg.norm⟩

/-! ### Step 3: Gauss-Jacobi quadratic and quartic theta identities -/

private lemma thetaPhi_sq_decomp {q : ℂ} (hq : ‖q‖ < 1) :
    thetaPhi q ^ 2 = thetaPhi (q ^ 2) ^ 2 + 4 * q * thetaPsi (q ^ 4) ^ 2 := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hs_phi := summable_thetaPhi_term hq
  obtain ⟨hs_prod, h_prod_eq⟩ := tsum_prod_mul hs_phi hs_phi
  dsimp [thetaPhi]
  let F : ℤ × ℤ → ℂ := fun p => q ^ (p.1.natAbs ^ 2) * q ^ (p.2.natAbs ^ 2)
  have hs_F : Summable F := hs_prod
  have hs_comp : Summable (F ∘ ePair) := (ePair.summable_iff (f := F)).mpr hs_F
  have hs_inl : Summable ((F ∘ ePair) ∘ Sum.inl) :=
    hs_comp.comp_injective (f := F ∘ ePair) Sum.inl_injective
  have hs_inr : Summable ((F ∘ ePair) ∘ Sum.inr) :=
    hs_comp.comp_injective (f := F ∘ ePair) Sum.inr_injective
  rw [sq (∑' n : ℤ, q ^ (n.natAbs ^ 2)), h_prod_eq]
  change (∑' p : ℤ × ℤ, F p) = _
  rw [← ePair.tsum_eq F]
  change (∑' x : (ℤ × ℤ) ⊕ (ℤ × ℤ), (F ∘ ePair) x) = _
  rw [(summable_sum_compl (f := F ∘ ePair) hs_inl hs_inr).2]
  have h_even_term : ∀ p : ℤ × ℤ,
      (F ∘ ePair) (Sum.inl p) = (q ^ 2) ^ (p.1.natAbs ^ 2) * (q ^ 2) ^ (p.2.natAbs ^ 2) := by
    rintro ⟨a, b⟩
    dsimp [F, ePair]
    rw [← pow_add, even_pair_sq a b, pow_add, pow_mul, pow_mul]
  have h_odd_term : ∀ p : ℤ × ℤ,
      (F ∘ ePair) (Sum.inr p) = q * ((q ^ 4) ^ (triInt p.1) * (q ^ 4) ^ (triInt p.2)) := by
    rintro ⟨a, b⟩
    dsimp [F, ePair]
    rw [← pow_add, odd_pair_sq a b, pow_add, pow_add, pow_one, pow_mul, pow_mul]
    ring
  simp_rw [h_even_term, h_odd_term]
  have hs_phi2 := summable_thetaPhi_term hq2
  have h_even_sum : (∑' p : ℤ × ℤ, (q ^ 2) ^ (p.1.natAbs ^ 2) * (q ^ 2) ^ (p.2.natAbs ^ 2)) =
      (∑' n : ℤ, (q ^ 2) ^ (n.natAbs ^ 2)) ^ 2 := by
    rw [sq (∑' n : ℤ, (q ^ 2) ^ (n.natAbs ^ 2)), (tsum_prod_mul hs_phi2 hs_phi2).2]
  obtain ⟨hs_tri4, h_tri4_eq⟩ := summable_triInt_term hq4
  have h_odd_sum : (∑' p : ℤ × ℤ, q * ((q ^ 4) ^ (triInt p.1) * (q ^ 4) ^ (triInt p.2))) =
      4 * q * thetaPsi (q ^ 4) ^ 2 := by
    rw [tsum_mul_left, ← (tsum_prod_mul hs_tri4 hs_tri4).2, h_tri4_eq]
    ring
  rw [h_even_sum, h_odd_sum]

private lemma neg_one_pow_sq_nat (k : ℕ) : (-1 : ℂ) ^ (k ^ 2) = (-1 : ℂ) ^ k := by
  rcases Nat.even_or_odd' k with ⟨c, rfl | rfl⟩
  · have h1 : (2 * c) ^ 2 = 2 * (2 * c ^ 2) := by ring
    rw [h1, pow_mul, pow_mul]; norm_num
  · have h1 : (2 * c + 1) ^ 2 = 2 * (2 * c ^ 2 + 2 * c) + 1 := by ring
    rw [h1, pow_add, pow_add, pow_mul, pow_mul]; norm_num

private lemma neg_one_pow_even_pair (a b : ℤ) :
    (-1 : ℂ) ^ ((a - b).natAbs) = (-1 : ℂ) ^ (a.natAbs) * (-1 : ℂ) ^ (b.natAbs) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (a - b).natAbs + a.natAbs + b.natAbs = 2 * k :=
    ⟨((a - b).natAbs + a.natAbs + b.natAbs) / 2, by omega⟩
  have hprod : (-1 : ℂ) ^ ((a - b).natAbs) * ((-1 : ℂ) ^ (a - b).natAbs *
      (-1 : ℂ) ^ a.natAbs * (-1 : ℂ) ^ b.natAbs) = (-1 : ℂ) ^ ((a - b).natAbs) := by
    have hsum : (-1 : ℂ) ^ (a - b).natAbs * (-1 : ℂ) ^ a.natAbs * (-1 : ℂ) ^ b.natAbs =
        (-1 : ℂ) ^ ((a - b).natAbs + a.natAbs + b.natAbs) := by
      rw [← pow_add, ← pow_add]
    rw [hsum, hk, pow_mul]
    norm_num
  have hsq : (-1 : ℂ) ^ ((a - b).natAbs) * (-1 : ℂ) ^ ((a - b).natAbs) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℂ) ^ ((a - b).natAbs)
      = ((-1 : ℂ) ^ ((a - b).natAbs) * (-1 : ℂ) ^ ((a - b).natAbs)) *
          ((-1 : ℂ) ^ a.natAbs * (-1 : ℂ) ^ b.natAbs) := by linear_combination -hprod
    _ = (-1 : ℂ) ^ a.natAbs * (-1 : ℂ) ^ b.natAbs := by rw [hsq, one_mul]

private lemma neg_one_pow_odd_pair (a b : ℤ) :
    (-1 : ℂ) ^ ((a + b + 1).natAbs) = -((-1 : ℂ) ^ ((a - b).natAbs)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (a + b + 1).natAbs + (a - b).natAbs = 2 * k + 1 :=
    ⟨((a + b + 1).natAbs + (a - b).natAbs) / 2, by omega⟩
  have hsum : (-1 : ℂ) ^ ((a + b + 1).natAbs) * (-1 : ℂ) ^ ((a - b).natAbs) = -1 := by
    rw [← pow_add, hk, pow_add, pow_mul]
    norm_num
  have hsq : (-1 : ℂ) ^ ((a - b).natAbs) * (-1 : ℂ) ^ ((a - b).natAbs) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℂ) ^ ((a + b + 1).natAbs)
      = ((-1 : ℂ) ^ ((a + b + 1).natAbs) * (-1 : ℂ) ^ ((a - b).natAbs)) *
          (-1 : ℂ) ^ ((a - b).natAbs) := by
          linear_combination -((-1 : ℂ) ^ ((a + b + 1).natAbs)) * hsq
    _ = -((-1 : ℂ) ^ ((a - b).natAbs)) := by rw [hsum]; ring

private def eOddSwap : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1, -p.2 - 1)
  invFun p := (p.1, -p.2 - 1)
  left_inv p := by rcases p with ⟨a, b⟩; exact Prod.ext rfl (by dsimp; omega)
  right_inv p := by rcases p with ⟨a, b⟩; exact Prod.ext rfl (by dsimp; omega)

private lemma thetaPhi_mul_neg {q : ℂ} (hq : ‖q‖ < 1) :
    thetaPhi q * thetaPhi (-q) = thetaPhi (-(q ^ 2)) ^ 2 := by
  have hnq : ‖-q‖ < 1 := by simpa using hq
  have hnq2 : ‖-(q ^ 2)‖ < 1 := by
    rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hs1 := summable_thetaPhi_term hq
  have hs2 := summable_thetaPhi_term hnq
  obtain ⟨hs_prod, h_prod_eq⟩ := tsum_prod_mul hs1 hs2
  dsimp [thetaPhi]
  let G : ℤ × ℤ → ℂ := fun p => q ^ (p.1.natAbs ^ 2) * (-q) ^ (p.2.natAbs ^ 2)
  have hs_G : Summable G := hs_prod
  have hs_comp : Summable (G ∘ ePair) := (ePair.summable_iff (f := G)).mpr hs_G
  have hs_inl : Summable ((G ∘ ePair) ∘ Sum.inl) :=
    hs_comp.comp_injective (f := G ∘ ePair) Sum.inl_injective
  have hs_inr : Summable ((G ∘ ePair) ∘ Sum.inr) :=
    hs_comp.comp_injective (f := G ∘ ePair) Sum.inr_injective
  rw [h_prod_eq]
  change (∑' p : ℤ × ℤ, G p) = _
  rw [← ePair.tsum_eq G]
  change (∑' x : (ℤ × ℤ) ⊕ (ℤ × ℤ), (G ∘ ePair) x) = _
  rw [(summable_sum_compl (f := G ∘ ePair) hs_inl hs_inr).2]
  have h_neg_pow : ∀ (z : ℂ) (k : ℕ), (-z) ^ (k ^ 2) = (-1 : ℂ) ^ k * z ^ (k ^ 2) := by
    intro z k
    calc (-z) ^ (k ^ 2) = ((-1 : ℂ) * z) ^ (k ^ 2) := by ring_nf
      _ = (-1 : ℂ) ^ (k ^ 2) * z ^ (k ^ 2) := mul_pow (-1) z (k ^ 2)
      _ = (-1 : ℂ) ^ k * z ^ (k ^ 2) := by rw [neg_one_pow_sq_nat]
  have h_even_term : ∀ p : ℤ × ℤ,
      (G ∘ ePair) (Sum.inl p) = (-(q ^ 2)) ^ (p.1.natAbs ^ 2) * (-(q ^ 2)) ^ (p.2.natAbs ^ 2) := by
    rintro ⟨a, b⟩
    dsimp [G, ePair]
    rw [h_neg_pow q (a - b).natAbs, h_neg_pow (q ^ 2) a.natAbs, h_neg_pow (q ^ 2) b.natAbs]
    have hexp : q ^ ((a + b).natAbs ^ 2) * q ^ ((a - b).natAbs ^ 2) =
        (q ^ 2) ^ (a.natAbs ^ 2) * (q ^ 2) ^ (b.natAbs ^ 2) := by
      rw [← pow_add, even_pair_sq a b, pow_add, pow_mul, pow_mul]
    calc q ^ ((a + b).natAbs ^ 2) * ((-1 : ℂ) ^ (a - b).natAbs * q ^ ((a - b).natAbs ^ 2))
        = (-1 : ℂ) ^ (a - b).natAbs * (q ^ ((a + b).natAbs ^ 2) * q ^ ((a - b).natAbs ^ 2)) := by
            ring
      _ = ((-1 : ℂ) ^ a.natAbs * (-1 : ℂ) ^ b.natAbs) *
            ((q ^ 2) ^ (a.natAbs ^ 2) * (q ^ 2) ^ (b.natAbs ^ 2)) := by
            rw [neg_one_pow_even_pair a b, hexp]
      _ = ((-1 : ℂ) ^ a.natAbs * (q ^ 2) ^ (a.natAbs ^ 2)) *
            ((-1 : ℂ) ^ b.natAbs * (q ^ 2) ^ (b.natAbs ^ 2)) := by ring
  simp_rw [h_even_term]
  have hs_nq2 := summable_thetaPhi_term hnq2
  have h_even_sum : (∑' p : ℤ × ℤ, (-(q ^ 2)) ^ (p.1.natAbs ^ 2) * (-(q ^ 2)) ^ (p.2.natAbs ^ 2)) =
      (∑' n : ℤ, (-(q ^ 2)) ^ (n.natAbs ^ 2)) ^ 2 := by
    rw [sq (∑' n : ℤ, (-(q ^ 2)) ^ (n.natAbs ^ 2)), (tsum_prod_mul hs_nq2 hs_nq2).2]
  let g : ℤ × ℤ → ℂ := (G ∘ ePair) ∘ Sum.inr
  have hs_g : Summable g := hs_inr
  have h_odd_zero : (∑' p : ℤ × ℤ, g p) = 0 := by
    have hg_swap : ∀ p : ℤ × ℤ, (g ∘ eOddSwap) p = -g p := by
      rintro ⟨a, b⟩
      dsimp [g, G, eOddSwap, ePair]
      have hu : a + (-b - 1) + 1 = a - b := by omega
      have hv : a - (-b - 1) = a + b + 1 := by omega
      rw [hu, hv, h_neg_pow q (a + b + 1).natAbs, h_neg_pow q (a - b).natAbs,
        neg_one_pow_odd_pair a b]
      ring
    have hs_g_swap : Summable (g ∘ eOddSwap) := (eOddSwap.summable_iff (f := g)).mpr hs_g
    have h2 : (∑' p, g p) + (∑' p, g p) = 0 := by
      nth_rw 2 [← eOddSwap.tsum_eq g]
      change (∑' p, g p) + (∑' p, (g ∘ eOddSwap) p) = 0
      rw [← Summable.tsum_add hs_g hs_g_swap]
      simp_rw [hg_swap, add_neg_cancel, tsum_zero]
    linear_combination (1 / 2 : ℂ) * h2
  change (∑' p : ℤ × ℤ, (-(q ^ 2)) ^ (p.1.natAbs ^ 2) * (-(q ^ 2)) ^ (p.2.natAbs ^ 2)) +
      (∑' p : ℤ × ℤ, g p) = _
  rw [h_even_sum, h_odd_zero, add_zero]

private lemma thetaPsi_sixth_from_thetaPhi {r : ℂ} (hr : ‖r‖ < 1) :
    640 * (r ^ 3 * thetaPsi (r ^ 4) ^ 6) =
      (thetaPhi r ^ 6 - thetaPhi (-r) ^ 6) +
        Complex.I * (thetaPhi (Complex.I * r) ^ 6 - thetaPhi (-(Complex.I * r)) ^ 6) := by
  have hnr : ‖-r‖ < 1 := by simpa using hr
  have hir : ‖Complex.I * r‖ < 1 := by simpa [norm_mul] using hr
  have hnir : ‖-(Complex.I * r)‖ < 1 := by simpa [norm_mul] using hr
  have h1 := thetaPhi_sq_decomp hr
  have h2 := thetaPhi_sq_decomp hnr
  have h3 := thetaPhi_sq_decomp hir
  have h4 := thetaPhi_sq_decomp hnir
  have hmul := thetaPhi_mul_neg hr
  have h_neg_sq : (-r) ^ 2 = r ^ 2 := by ring
  have h_neg_4 : (-r) ^ 4 = r ^ 4 := by ring
  have h_ir_sq : (Complex.I * r) ^ 2 = -(r ^ 2) := by
    rw [mul_pow, Complex.I_sq]; ring
  have h_ir_4 : (Complex.I * r) ^ 4 = r ^ 4 := by
    calc (Complex.I * r) ^ 4 = ((Complex.I * r) ^ 2) ^ 2 := by ring
      _ = (-(r ^ 2)) ^ 2 := by rw [h_ir_sq]
      _ = r ^ 4 := by ring
  have h_nir_sq : (-(Complex.I * r)) ^ 2 = -(r ^ 2) := by
    calc (-(Complex.I * r)) ^ 2 = (Complex.I * r) ^ 2 := by ring
      _ = -(r ^ 2) := h_ir_sq
  have h_nir_4 : (-(Complex.I * r)) ^ 4 = r ^ 4 := by
    calc (-(Complex.I * r)) ^ 4 = (Complex.I * r) ^ 4 := by ring
      _ = r ^ 4 := h_ir_4
  rw [h_neg_sq, h_neg_4] at h2
  rw [h_ir_sq, h_ir_4] at h3
  rw [h_nir_sq, h_nir_4] at h4
  set P : ℂ := thetaPhi (r ^ 2) ^ 2
  set M : ℂ := thetaPhi (-(r ^ 2)) ^ 2
  set T : ℂ := 4 * r * thetaPsi (r ^ 4) ^ 2
  have h1' : thetaPhi r ^ 2 = P + T := h1
  have h2' : thetaPhi (-r) ^ 2 = P - T := by
    rw [h2]; dsimp [P, T]; ring
  have h3' : thetaPhi (Complex.I * r) ^ 2 = M + Complex.I * T := by
    rw [h3]; dsimp [M, T]; ring
  have h4' : thetaPhi (-(Complex.I * r)) ^ 2 = M - Complex.I * T := by
    rw [h4]; dsimp [M, T]; ring
  have hPM : M ^ 2 = P ^ 2 - T ^ 2 := by
    calc M ^ 2 = (thetaPhi r * thetaPhi (-r)) ^ 2 := by rw [← hmul]
      _ = thetaPhi r ^ 2 * thetaPhi (-r) ^ 2 := by ring
      _ = (P + T) * (P - T) := by rw [h1', h2']
      _ = P ^ 2 - T ^ 2 := by ring
  have hc1 : thetaPhi r ^ 6 = (thetaPhi r ^ 2) ^ 3 := by ring
  have hc2 : thetaPhi (-r) ^ 6 = (thetaPhi (-r) ^ 2) ^ 3 := by ring
  have hc3 : thetaPhi (Complex.I * r) ^ 6 = (thetaPhi (Complex.I * r) ^ 2) ^ 3 := by ring
  have hc4 : thetaPhi (-(Complex.I * r)) ^ 6 = (thetaPhi (-(Complex.I * r)) ^ 2) ^ 3 := by ring
  rw [hc1, hc2, hc3, hc4, h1', h2', h3', h4']
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  have h_im_cube : (M + Complex.I * T) ^ 3 - (M - Complex.I * T) ^ 3 =
      6 * Complex.I * M ^ 2 * T - 2 * Complex.I * T ^ 3 := by
    calc (M + Complex.I * T) ^ 3 - (M - Complex.I * T) ^ 3
        = 6 * Complex.I * M ^ 2 * T + 2 * Complex.I ^ 3 * T ^ 3 := by ring
      _ = 6 * Complex.I * M ^ 2 * T - 2 * Complex.I * T ^ 3 := by rw [hI3]; ring
  have h_re_cube : (P + T) ^ 3 - (P - T) ^ 3 = 6 * P ^ 2 * T + 2 * T ^ 3 := by ring
  rw [h_re_cube, h_im_cube]
  have h_im_mul : Complex.I * (6 * Complex.I * M ^ 2 * T - 2 * Complex.I * T ^ 3) =
      -6 * M ^ 2 * T + 2 * T ^ 3 := by
    calc Complex.I * (6 * Complex.I * M ^ 2 * T - 2 * Complex.I * T ^ 3)
        = Complex.I ^ 2 * (6 * M ^ 2 * T - 2 * T ^ 3) := by ring
      _ = -6 * M ^ 2 * T + 2 * T ^ 3 := by rw [Complex.I_sq]; ring
  rw [h_im_mul, hPM]
  have hT3 : T ^ 3 = 64 * (r ^ 3 * thetaPsi (r ^ 4) ^ 6) := by dsimp [T]; ring
  linear_combination -10 * hT3

/-! ### Step 4: Even-odd index split for `ℕ` series -/

private def eNatParity : ℕ ⊕ ℕ ≃ ℕ where
  toFun
    | Sum.inl n => 2 * n
    | Sum.inr n => 2 * n + 1
  invFun m := if m % 2 = 0 then Sum.inl (m / 2) else Sum.inr (m / 2)
  left_inv x := by
    cases x with
    | inl n =>
      dsimp
      have h : (2 * n) % 2 = 0 := by omega
      rw [if_pos h]
      simp
    | inr n =>
      dsimp
      have h : ¬ ((2 * n + 1) % 2 = 0) := by omega
      rw [if_neg h]
      have hd : (2 * n + 1) / 2 = n := by omega
      rw [hd]
  right_inv m := by
    dsimp
    by_cases h : m % 2 = 0
    · rw [if_pos h]; dsimp; omega
    · rw [if_neg h]; dsimp; omega

private lemma tsum_nat_even_add_odd {f : ℕ → ℂ} (hf : Summable f) :
    (∑' m : ℕ, f m) = (∑' n : ℕ, f (2 * n)) + (∑' n : ℕ, f (2 * n + 1)) := by
  rw [← eNatParity.tsum_eq f]
  have hc : Summable (f ∘ eNatParity) := (eNatParity.summable_iff (f := f)).mpr hf
  have h1 : Summable ((f ∘ eNatParity) ∘ Sum.inl) :=
    hc.comp_injective (f := f ∘ eNatParity) Sum.inl_injective
  have h2 : Summable ((f ∘ eNatParity) ∘ Sum.inr) :=
    hc.comp_injective (f := f ∘ eNatParity) Sum.inr_injective
  exact (summable_sum_compl (f := f ∘ eNatParity) h1 h2).2

private lemma I_pow_odd (n : ℕ) :
    (Complex.I : ℂ) ^ (2 * n + 1) = Complex.I * (-1 : ℂ) ^ n := by
  rw [pow_add, pow_mul, Complex.I_sq, pow_one]
  ring

private lemma I_pow_four_add_two (n : ℕ) :
    (Complex.I : ℂ) ^ (4 * n + 2) = -1 := by
  have h : 4 * n + 2 = 2 * (2 * n + 1) := by omega
  rw [h, pow_mul, Complex.I_sq]
  have h2 : (-1 : ℂ) ^ (2 * n + 1) = -1 := by
    rw [pow_add, pow_mul]; norm_num
  exact h2

end Entry1826Helpers

theorem solution (r : ℂ) (hr : ‖r‖ < 1) :
    let s1 : ℕ → ℂ := fun n => ((2 * n + 1 : ℕ) : ℂ) ^ 2 * r ^ (2 * n + 1) / (1 + r ^ (4 * n + 2))
    let s2 : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * ((2 * n + 1 : ℕ) : ℂ) ^ 2 * r ^ (2 * n + 1) / (1 - r ^ (4 * n + 2))
    Summable s1 ∧
      Summable s2 ∧
      (∀ n : ℕ, (1 + r ^ (4 * n + 2)) ≠ 0) ∧
      (∀ n : ℕ, (1 - r ^ (4 * n + 2)) ≠ 0) ∧
      r ^ 3 * thetaPsi (r ^ 4) ^ 6 = (1 / 16 : ℂ) * (∑' n : ℕ, s1 n) - (1 / 16 : ℂ) * (∑' n : ℕ, s2 n) := by
  intro s1 s2
  have hnr : ‖-r‖ < 1 := by simpa using hr
  have hir : ‖Complex.I * r‖ < 1 := by simpa [norm_mul] using hr
  have hnir : ‖-(Complex.I * r)‖ < 1 := by simpa [norm_mul] using hr
  obtain ⟨hu1_r, hu2_r, hd1_r, hd2_r, heq_r⟩ := entry_18_2_2 r hr
  obtain ⟨hu1_nr, hu2_nr, hd1_nr, _, heq_nr⟩ := entry_18_2_2 (-r) hnr
  obtain ⟨hu1_ir, hu2_ir, hd1_ir, hd2_ir, heq_ir⟩ := entry_18_2_2 (Complex.I * r) hir
  obtain ⟨hu1_nir, hu2_nir, hd1_nir, _, heq_nir⟩ := entry_18_2_2 (-(Complex.I * r)) hnir
  have hden_plus : ∀ n : ℕ, 1 + r ^ (4 * n + 2) ≠ 0 := by
    intro n
    simpa [show 2 * (2 * n + 1) = 4 * n + 2 by omega] using hd2_r (2 * n)
  have hden_minus : ∀ n : ℕ, 1 - r ^ (4 * n + 2) ≠ 0 := by
    intro n
    have h := hd2_ir (2 * n)
    rw [show 2 * (2 * n + 1) = 4 * n + 2 by omega, mul_pow, I_pow_four_add_two n] at h
    simpa [sub_eq_add_neg] using h
  have h_neg_odd : ∀ (z : ℂ) (n : ℕ), (-z) ^ (2 * n + 1) = -(z ^ (2 * n + 1)) := by
    intro z n
    calc (-z) ^ (2 * n + 1) = ((-1 : ℂ) * z) ^ (2 * n + 1) := by ring_nf
      _ = (-1 : ℂ) ^ (2 * n + 1) * z ^ (2 * n + 1) := mul_pow (-1) z _
      _ = -(z ^ (2 * n + 1)) := by
          have : (-1 : ℂ) ^ (2 * n + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
          rw [this]; ring
  have h_neg_even : ∀ (z : ℂ) (k : ℕ), (-z) ^ (2 * k) = z ^ (2 * k) := by
    intro z k
    calc (-z) ^ (2 * k) = ((-1 : ℂ) * z) ^ (2 * k) := by ring_nf
      _ = (-1 : ℂ) ^ (2 * k) * z ^ (2 * k) := mul_pow (-1) z _
      _ = z ^ (2 * k) := by
          have : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
          rw [this, one_mul]
  have hu1_diff_r : ∀ n : ℕ,
      (-1 : ℂ) ^ n * ((2 * n + 1 : ℕ) : ℂ) ^ 2 * r ^ (2 * n + 1) / (1 - r ^ (2 * n + 1)) -
        (-1 : ℂ) ^ n * ((2 * n + 1 : ℕ) : ℂ) ^ 2 * (-r) ^ (2 * n + 1) / (1 - (-r) ^ (2 * n + 1)) =
      2 * s2 n := by
    intro n
    dsimp [s2]
    have h1 := hd1_r n
    have h2 := hd1_nr n
    have h3 := hden_minus n
    rw [h_neg_odd r n] at h2 ⊢
    have hsq : r ^ (4 * n + 2) = (r ^ (2 * n + 1)) ^ 2 := by
      rw [← pow_mul]; congr 1; omega
    rw [hsq] at h3 ⊢
    field_simp [h1, h2, h3]
    ring
  have hu1_diff_ir : ∀ n : ℕ,
      (-1 : ℂ) ^ n * ((2 * n + 1 : ℕ) : ℂ) ^ 2 * (Complex.I * r) ^ (2 * n + 1) /
          (1 - (Complex.I * r) ^ (2 * n + 1)) -
        (-1 : ℂ) ^ n * ((2 * n + 1 : ℕ) : ℂ) ^ 2 * (-(Complex.I * r)) ^ (2 * n + 1) /
          (1 - (-(Complex.I * r)) ^ (2 * n + 1)) =
      2 * Complex.I * s1 n := by
    intro n
    dsimp [s1]
    have h1 := hd1_ir n
    have h2 := hd1_nir n
    have h3 := hden_plus n
    rw [h_neg_odd (Complex.I * r) n] at h2 ⊢
    have hir_pow : (Complex.I * r) ^ (2 * n + 1) = Complex.I * (-1 : ℂ) ^ n * r ^ (2 * n + 1) := by
      rw [mul_pow, I_pow_odd n]
    have hir_sq : ((Complex.I * r) ^ (2 * n + 1)) ^ 2 = -(r ^ (4 * n + 2)) := by
      calc ((Complex.I * r) ^ (2 * n + 1)) ^ 2
          = (Complex.I * r) ^ (4 * n + 2) := by rw [← pow_mul]; congr 1; omega
        _ = -(r ^ (4 * n + 2)) := by rw [mul_pow, I_pow_four_add_two n]; ring
    have h3' : 1 - ((Complex.I * r) ^ (2 * n + 1)) ^ 2 ≠ 0 := by
      rw [hir_sq]; simpa [sub_neg_eq_add] using h3
    have hprod_eq : 1 + r ^ (4 * n + 2) = 1 - ((Complex.I * r) ^ (2 * n + 1)) ^ 2 := by
      rw [hir_sq]; ring
    rw [hprod_eq]
    field_simp [h1, h2, h3']
    rw [hir_pow]
    ring_nf
    rw [show (-1 : ℂ) ^ (n * 4) = 1 by rw [mul_comm, pow_mul]; norm_num,
      show (-1 : ℂ) ^ (n * 2) = 1 by rw [mul_comm, pow_mul]; norm_num]
    ring
  have hsum_s2 : Summable s2 := by
    have h := (hu1_r.sub hu1_nr).mul_left (1 / 2 : ℂ)
    refine h.congr (fun n => ?_)
    change (1 / 2 : ℂ) * (_ - _) = s2 n
    rw [hu1_diff_r n]
    ring
  have hsum_s1 : Summable s1 := by
    have h := (hu1_ir.sub hu1_nir).mul_left (-Complex.I / 2)
    refine h.congr (fun n => ?_)
    change (-Complex.I / 2) * (_ - _) = s1 n
    rw [hu1_diff_ir n]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (-s1 n) * hI2
  refine ⟨hsum_s1, hsum_s2, hden_plus, hden_minus, ?_⟩
  have htsum_u1_r :
      (∑' n : ℕ, (-1 : ℂ) ^ n * ((2 * n + 1 : ℕ) : ℂ) ^ 2 * r ^ (2 * n + 1) / (1 - r ^ (2 * n + 1))) -
        (∑' n : ℕ, (-1 : ℂ) ^ n * ((2 * n + 1 : ℕ) : ℂ) ^ 2 * (-r) ^ (2 * n + 1) / (1 - (-r) ^ (2 * n + 1))) =
      2 * ∑' n : ℕ, s2 n := by
    rw [← Summable.tsum_sub hu1_r hu1_nr]
    simp_rw [hu1_diff_r, tsum_mul_left]
  have htsum_u1_ir :
      (∑' n : ℕ, (-1 : ℂ) ^ n * ((2 * n + 1 : ℕ) : ℂ) ^ 2 * (Complex.I * r) ^ (2 * n + 1) /
          (1 - (Complex.I * r) ^ (2 * n + 1))) -
        (∑' n : ℕ, (-1 : ℂ) ^ n * ((2 * n + 1 : ℕ) : ℂ) ^ 2 * (-(Complex.I * r)) ^ (2 * n + 1) /
          (1 - (-(Complex.I * r)) ^ (2 * n + 1))) =
      2 * Complex.I * ∑' n : ℕ, s1 n := by
    rw [← Summable.tsum_sub hu1_ir hu1_nir]
    simp_rw [hu1_diff_ir, tsum_mul_left]
  have htsum_u2_r :
      (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ 2 * r ^ (m + 1) / (1 + r ^ (2 * (m + 1)))) -
        (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ 2 * (-r) ^ (m + 1) / (1 + (-r) ^ (2 * (m + 1)))) =
      2 * ∑' n : ℕ, s1 n := by
    rw [← Summable.tsum_sub hu2_r hu2_nr, tsum_nat_even_add_odd (hu2_r.sub hu2_nr)]
    have heven : ∀ n : ℕ,
        ((2 * n + 1 : ℕ) : ℂ) ^ 2 * r ^ (2 * n + 1) / (1 + r ^ (2 * (2 * n + 1))) -
          ((2 * n + 1 : ℕ) : ℂ) ^ 2 * (-r) ^ (2 * n + 1) / (1 + (-r) ^ (2 * (2 * n + 1))) =
        2 * s1 n := by
      intro n
      dsimp [s1]
      rw [h_neg_odd r n, h_neg_even r (2 * n + 1), show 2 * (2 * n + 1) = 4 * n + 2 by omega]
      ring
    have hodd : ∀ n : ℕ,
        ((2 * n + 1 + 1 : ℕ) : ℂ) ^ 2 * r ^ (2 * n + 1 + 1) / (1 + r ^ (2 * (2 * n + 1 + 1))) -
          ((2 * n + 1 + 1 : ℕ) : ℂ) ^ 2 * (-r) ^ (2 * n + 1 + 1) /
            (1 + (-r) ^ (2 * (2 * n + 1 + 1))) = 0 := by
      intro n
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, h_neg_even r (n + 1),
        h_neg_even r (2 * (n + 1))]
      ring
    simp_rw [heven, hodd, tsum_zero, add_zero, tsum_mul_left]
  have htsum_u2_ir :
      (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ 2 * (Complex.I * r) ^ (m + 1) /
          (1 + (Complex.I * r) ^ (2 * (m + 1)))) -
        (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ 2 * (-(Complex.I * r)) ^ (m + 1) /
          (1 + (-(Complex.I * r)) ^ (2 * (m + 1)))) =
      2 * Complex.I * ∑' n : ℕ, s2 n := by
    rw [← Summable.tsum_sub hu2_ir hu2_nir, tsum_nat_even_add_odd (hu2_ir.sub hu2_nir)]
    have heven : ∀ n : ℕ,
        ((2 * n + 1 : ℕ) : ℂ) ^ 2 * (Complex.I * r) ^ (2 * n + 1) /
            (1 + (Complex.I * r) ^ (2 * (2 * n + 1))) -
          ((2 * n + 1 : ℕ) : ℂ) ^ 2 * (-(Complex.I * r)) ^ (2 * n + 1) /
            (1 + (-(Complex.I * r)) ^ (2 * (2 * n + 1))) =
        2 * Complex.I * s2 n := by
      intro n
      dsimp [s2]
      rw [h_neg_odd (Complex.I * r) n, h_neg_even (Complex.I * r) (2 * n + 1),
        show 2 * (2 * n + 1) = 4 * n + 2 by omega]
      have hnum : (Complex.I * r) ^ (2 * n + 1) = Complex.I * (-1 : ℂ) ^ n * r ^ (2 * n + 1) := by
        rw [mul_pow, I_pow_odd n]
      have hden : 1 + (Complex.I * r) ^ (4 * n + 2) = 1 - r ^ (4 * n + 2) := by
        rw [mul_pow, I_pow_four_add_two n]; ring
      rw [hnum, hden]
      ring
    have hodd : ∀ n : ℕ,
        ((2 * n + 1 + 1 : ℕ) : ℂ) ^ 2 * (Complex.I * r) ^ (2 * n + 1 + 1) /
            (1 + (Complex.I * r) ^ (2 * (2 * n + 1 + 1))) -
          ((2 * n + 1 + 1 : ℕ) : ℂ) ^ 2 * (-(Complex.I * r)) ^ (2 * n + 1 + 1) /
            (1 + (-(Complex.I * r)) ^ (2 * (2 * n + 1 + 1))) = 0 := by
      intro n
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, h_neg_even (Complex.I * r) (n + 1),
        h_neg_even (Complex.I * r) (2 * (n + 1))]
      ring
    simp_rw [heven, hodd, tsum_zero, add_zero, tsum_mul_left]
  have htheta := thetaPsi_sixth_from_thetaPhi hr
  have hdiff_r : thetaPhi r ^ 6 - thetaPhi (-r) ^ 6 =
      32 * (∑' n : ℕ, s1 n) - 8 * (∑' n : ℕ, s2 n) := by
    rw [heq_r, heq_nr]
    linear_combination -4 * htsum_u1_r + 16 * htsum_u2_r
  have hdiff_ir : thetaPhi (Complex.I * r) ^ 6 - thetaPhi (-(Complex.I * r)) ^ 6 =
      -8 * Complex.I * (∑' n : ℕ, s1 n) + 32 * Complex.I * (∑' n : ℕ, s2 n) := by
    rw [heq_ir, heq_nir]
    linear_combination -4 * htsum_u1_ir + 16 * htsum_u2_ir
  rw [hdiff_r, hdiff_ir] at htheta
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (1 / 640 : ℂ) * htheta -
    ((1 / 80 : ℂ) * (∑' n : ℕ, s1 n) - (1 / 20 : ℂ) * (∑' n : ℕ, s2 n)) * hI2
