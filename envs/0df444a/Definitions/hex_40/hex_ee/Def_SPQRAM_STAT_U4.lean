-- Prove2me | Definitions.hex_40.hex_ee.Def_SPQRAM_STAT_U4
-- name    : SPQRAM_STAT_U4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:43:32.446548+00:00
-- url     : https://prove2.me/theorems/40ee93c6-8822-5427-9358-831e963e2957
-- title:
--   Static imprecision proof library, part 4
-- statement:
--   Supporting library for the static-imprecision bound of the scalable passive QRAM (Theorem `static_query_bound`): the per-query vector bound: block structure, lifted exactness of branch evolution, drift of the retained state and orthogonality of address sectors. It contains auxiliary definitions together with the lemmas proved about them; it is used only as a dependency of the static query bound.
-- source:
--   Scalable Passive QRAM mission; static imprecision theorem (noise robustness under static Hamiltonian errors)

import Definitions.hex_62.hex_0d.Def_SPQRAM_STAT_U3
import Mathlib

open scoped BigOperators Matrix ComplexOrder
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device.STAT
open ScalablePassiveQRAM.Device
attribute [local instance] statHermDecidable statHermDecidableEq

lemma vnorm_smul {a : Type} [Fintype a] (c : ℂ) (v : a → ℂ) : vnorm (c • v) = ‖c‖ * vnorm v := by
  unfold vnorm
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

lemma vnorm_prod {a b : Type} [Fintype a] [Fintype b] (v : a → ℂ) (w : b → ℂ) :
    vnorm (fun i : a × b => v i.1 * w i.2) = vnorm v * vnorm w := by
  unfold vnorm
  rw [← Real.sqrt_mul (by positivity), Finset.sum_mul_sum, ← Finset.univ_product_univ,
    Finset.sum_product]
  congr 1
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  rw [norm_mul, mul_pow]

lemma vnorm_comp_equiv {a : Type} [Fintype a] (e : a ≃ a) (v : a → ℂ) :
    vnorm (fun i => v (e i)) = vnorm v := by
  unfold vnorm; congr 1; exact Equiv.sum_comp e (fun i => ‖v i‖^2)

lemma vnorm_comp_equiv' {a b : Type} [Fintype a] [Fintype b] (e : a ≃ b) (v : b → ℂ) :
    vnorm (fun i => v (e i)) = vnorm v := by
  unfold vnorm; congr 1; exact Equiv.sum_comp e (fun i => ‖v i‖^2)

lemma unit_phase (Ω Δ : ℝ) (n : ℕ) : ‖gphase (n := n) Ω Δ‖ = 1 := by
  unfold gphase
  rw [Complex.norm_exp]; simp

lemma vnorm_tensor {R a b : Type} [Fintype R] [Fintype a] [Fintype b] (v : R × a → ℂ) (φ : b → ℂ) :
    vnorm (fun i : R × (a × b) => v (i.1, i.2.1) * φ i.2.2) = vnorm v * vnorm φ := by
  rw [← vnorm_prod]
  exact vnorm_comp_equiv' (Equiv.prodAssoc R a b).symm (fun i : (R × a) × b => v i.1 * φ i.2)

lemma lift_sub_left {R a b : Type} [Fintype a] (M M' : Matrix b a ℂ) (φ : R × a → ℂ) :
    lift M φ - lift M' φ = lift (M - M') φ := by
  funext i; simp only [lift, Pi.sub_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma lift_sub_right {R a b : Type} [Fintype a] (M : Matrix b a ℂ) (φ φ' : R × a → ℂ) :
    lift M (φ - φ') = lift M φ - lift M φ' := by
  funext i; simp only [lift, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma lift_add_right {R a b : Type} [Fintype a] (M : Matrix b a ℂ) (φ φ' : R × a → ℂ) :
    lift M (φ + φ') = lift M φ + lift M φ' := by
  funext i; simp only [lift, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma lift_smul_right {R a b : Type} [Fintype a] (M : Matrix b a ℂ) (c : ℂ) (φ : R × a → ℂ) :
    lift M (c • φ) = c • lift M φ := by
  funext i; simp only [lift, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring

lemma lift_sum_right {R a b ι : Type} [Fintype a] (M : Matrix b a ℂ) (s : Finset ι) (φ : ι → R × a → ℂ) :
    lift M (∑ x ∈ s, φ x) = ∑ x ∈ s, lift M (φ x) := by
  funext i; simp only [lift, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

lemma lift_bound {R a b : Type} [Fintype R] [Fintype a] [Fintype b] (M : Matrix b a ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ f, vnorm (M *ᵥ f) ≤ c * vnorm f) (φ : R × a → ℂ) : vnorm (lift M φ) ≤ c * vnorm φ := by
  apply vnorm_le_of_sq _ _ _ hc
  rw [Fintype.sum_prod_type (f := fun i => ‖lift M φ i‖^2), Fintype.sum_prod_type (f := fun i => ‖φ i‖^2),
    Finset.mul_sum]
  apply Finset.sum_le_sum; intro r _
  have h1 := h (fun j => φ (r, j))
  have h2 := pow_le_pow_left₀ (vnorm_nonneg _) h1 2
  rw [mul_pow, vnorm_sq, vnorm_sq] at h2
  exact h2

lemma lift_unitary {R a : Type} [Fintype R] [Fintype a] [DecidableEq a] (U : Op a) (hU : Uᴴ * U = 1)
    (φ : R × a → ℂ) : vnorm (lift U φ) = vnorm φ := by
  apply lift_iso; intro r; rw [hU, Matrix.one_mulVec]

lemma sector_sq {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι] (key : α → ι) (d : ι → α → ℂ)
    (hd : ∀ x a, d x a ≠ 0 → key a = x) : vnorm (∑ x, d x) ^ 2 = ∑ x, vnorm (d x) ^ 2 := by
  rw [vnorm_sq]
  simp only [vnorm_sq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_apply, Finset.sum_eq_single (key a), Finset.sum_eq_single (key a)]
  · intro x _ hx
    have : d x a = 0 := by by_contra h; exact hx (hd x a h).symm
    rw [this, norm_zero]; ring
  · simp
  · intro x _ hx
    by_contra h; exact hx (hd x a h).symm
  · simp

lemma spectralNorm_diag01 {a : Type} [Fintype a] [DecidableEq a] (P : a → Prop) [DecidablePred P] :
    spectralNorm (Matrix.diagonal fun u => if P u then (1:ℂ) else 0) ≤ 1 := by
  apply spectralNorm_le_of _ _ zero_le_one
  intro f
  apply vnorm_le_of_sq _ _ _ zero_le_one
  rw [one_pow, one_mul]
  apply Finset.sum_le_sum; intro u _
  rw [Matrix.mulVec_diagonal]
  split_ifs <;> simp

lemma spectralNorm_compress {n : ℕ} (A : Op (Recorded n)) : spectralNorm (compress A) ≤ spectralNorm A := by
  apply spectralNorm_le_of _ _ (spectralNorm_nonneg _)
  intro f
  let F : Recorded n → ℂ := fun w => if w.1 = (fun _ => false) ∧ w.2.1 = (fun _ => false) then f w.2.2 else 0
  have hF : vnorm F = vnorm f := by
    unfold vnorm; congr 1
    rw [Fintype.sum_prod_type (f := fun w => ‖F w‖^2), Finset.sum_eq_single (fun _ => false)]
    · rw [Fintype.sum_prod_type (f := fun w : Physical n => ‖F ((fun _ => false), w)‖^2),
        Finset.sum_eq_single (fun _ => false)]
      · simp [F]
      · intro p _ hp; apply Finset.sum_eq_zero; intro u _; simp [F, hp]
      · simp
    · intro x _ hx; apply Finset.sum_eq_zero; intro w _; simp [F, hx]
    · simp
  have hc : compress A *ᵥ f = fun u => (A *ᵥ F) ((fun _ => false), ((fun _ => false), u)) := by
    funext u
    simp only [Matrix.mulVec, dotProduct, compress]
    rw [Fintype.sum_prod_type (f := fun w => A ((fun _ => false), ((fun _ => false), u)) w * F w),
      Finset.sum_eq_single (fun _ => false)]
    · rw [Fintype.sum_prod_type (f := fun w : Physical n =>
          A ((fun _ => false), ((fun _ => false), u)) ((fun _ => false), w) * F ((fun _ => false), w)),
        Finset.sum_eq_single (fun _ => false)]
      · simp [F]
      · intro p _ hp; apply Finset.sum_eq_zero; intro u' _; simp [F, hp]
      · simp
    · intro x _ hx; apply Finset.sum_eq_zero; intro w _; simp [F, hx]
    · simp
  rw [hc, ← hF]
  refine le_trans ?_ (vnorm_mulVec_le A F)
  refine (vnorm_le_of_sq _ _ 1 zero_le_one ?_).trans (le_of_eq (one_mul _))
  rw [one_pow, one_mul]
  have := Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.univ.image
    (fun u : Retained n => ((fun _ => false), ((fun _ => false), u)) : Retained n → Recorded n))
    (t := Finset.univ) (f := fun w => ‖(A *ᵥ F) w‖^2) (Finset.subset_univ _) (fun _ _ _ => by positivity)
  rw [Finset.sum_image (fun u _ v _ h => by simpa using h)] at this
  exact this

lemma Kid_sub {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) :
    Kid E Ω Δ - Kidx E Ω Δ x = rootVac n * compress (∑ α ∈ (Gx E x)ᶜ, E.term α) * rootVac n := by
  have h : realizedHamiltonian E Ω Δ - Kx E Ω Δ x = ∑ α ∈ (Gx E x)ᶜ, E.term α := by
    rw [realizedHamiltonian, Kx, ← Finset.sum_compl_add_sum (Gx E x)]; abel
  rw [Kid, Kidx, ← Matrix.sub_mul, ← Matrix.mul_sub, ← h]
  congr 2

theorem kid_bound {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) :
    spectralNorm (Kid E Ω Δ - Kidx E Ω Δ x) ≤ branchWeight E := by
  rw [Kid_sub]
  set S := ∑ α ∈ (Gx E x)ᶜ, E.term α
  have h1 : spectralNorm (rootVac n) ≤ 1 := spectralNorm_diag01 _
  have h2 := spectralNorm_mul_le (rootVac n * compress S) (rootVac n)
  have h3 := spectralNorm_mul_le (rootVac n) (compress S)
  have h4 := spectralNorm_compress S
  have h5 : spectralNorm S ≤ Wx E x :=
    (spectralNorm_sum_le _ _).trans (Finset.sum_le_sum (fun α _ => term_norm_le E α))
  have n2 := spectralNorm_nonneg (compress S)
  have n3 := spectralNorm_nonneg (rootVac n * compress S)
  calc spectralNorm (rootVac n * compress S * rootVac n)
      ≤ spectralNorm (rootVac n * compress S) * spectralNorm (rootVac n) := h2
    _ ≤ spectralNorm (rootVac n * compress S) * 1 := mul_le_mul_of_nonneg_left h1 n3
    _ = spectralNorm (rootVac n * compress S) := mul_one _
    _ ≤ spectralNorm (rootVac n) * spectralNorm (compress S) := h3
    _ ≤ 1 * spectralNorm (compress S) := mul_le_mul_of_nonneg_right h1 n2
    _ = spectralNorm (compress S) := one_mul _
    _ ≤ spectralNorm S := h4
    _ ≤ Wx E x := h5
    _ ≤ branchWeight E := Wx_le E x

def Px {n : ℕ} (x : Address n) : Op (Recorded n) := Matrix.diagonal fun i => if i.1 = x then 1 else 0

lemma Kx_blockdiag {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (i j : Recorded n)
    (h : i.1 ≠ j.1) : Kx E Ω Δ x i j = 0 := by
  simp only [Kx, Matrix.add_apply, Matrix.sum_apply, recordedHamiltonian, if_neg h, zero_add]
  exact Finset.sum_eq_zero (fun α hα => noRec_offdiag E α (noRec_of_Gx E x α hα) i j h)

lemma Khat_Px {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) :
    Khat E Ω Δ * Px x = Px x * Kx E Ω Δ x := by
  ext i j
  simp only [Px, Matrix.mul_diagonal, Matrix.diagonal_mul, Khat]
  by_cases hj : j.1 = x <;> by_cases hi : i.1 = x
  · rw [if_pos (hi.trans hj.symm), hi, if_pos hj, if_pos rfl]; ring
  · rw [if_neg (fun h => hi (h.trans hj)), if_neg hi]; ring
  · rw [if_neg hj, if_pos hi, Kx_blockdiag E Ω Δ x i j (fun h => hj (h.symm.trans hi))]; ring
  · rw [if_neg hj, if_neg hi]; ring

lemma Kx_Py {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x y : Address n) :
    Kx E Ω Δ x * Px y = Px y * Kx E Ω Δ x := by
  ext i j
  simp only [Px, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hj : j.1 = y <;> by_cases hi : i.1 = y
  · rw [if_pos hi, if_pos hj]; ring
  · rw [if_pos hj, if_neg hi, Kx_blockdiag E Ω Δ x i j (fun h => hi (h.trans hj))]; ring
  · rw [if_neg hj, if_pos hi, Kx_blockdiag E Ω Δ x i j (fun h => hj (h.symm.trans hi))]; ring
  · rw [if_neg hj, if_neg hi]; ring

lemma Kx_Px {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) :
    Kx E Ω Δ x * Px x = Px x * Kx E Ω Δ x := Kx_Py E Ω Δ x x

lemma evolve_Kx_block {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (t : ℝ) (i j : Recorded n)
    (h : evolve (Kx E Ω Δ x) t i j ≠ 0) : i.1 = j.1 := by
  have hc := matrix_exp_toolkit.2.2.2.1 _ _ t (Kx_Py E Ω Δ x j.1)
  have := congrFun (congrFun hc i) j
  simp only [Px, Matrix.mul_diagonal, Matrix.diagonal_mul] at this
  rw [if_pos trivial, mul_one] at this
  by_contra hne
  rw [if_neg hne, zero_mul] at this
  exact h this

lemma evolve_Khat_vec {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (t : ℝ)
    (f : Recorded n → ℂ) (hf : ∀ i, f i ≠ 0 → i.1 = x) :
    evolve (Khat E Ω Δ) t *ᵥ f = evolve (Kx E Ω Δ x) t *ᵥ f := by
  have hP : Px x *ᵥ f = f := by
    funext i; simp only [Px, Matrix.mulVec_diagonal]
    by_cases hi : i.1 = x
    · simp [hi]
    · have : f i = 0 := by by_contra h; exact hi (hf i h)
      simp [hi, this]
  have h1 := matrix_exp_toolkit.1 _ _ _ t (Khat_Px E Ω Δ x)
  have h2 := matrix_exp_toolkit.2.2.2.1 _ _ t (Kx_Px E Ω Δ x)
  rw [← hP, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, h2]

lemma lift_supp {R a b : Type} [Fintype a] {ι : Type} (M : Matrix b a ℂ) (kin : a → ι) (kout : b → ι)
    (hM : ∀ i j, M i j ≠ 0 → kout i = kin j) (x : ι) (ψ : R × a → ℂ)
    (hψ : ∀ r j, ψ (r, j) ≠ 0 → kin j = x) : ∀ r i, lift M ψ (r, i) ≠ 0 → kout i = x := by
  intro r i h
  by_contra hne
  apply h
  apply Finset.sum_eq_zero; intro j _
  by_cases h1 : M i j = 0
  · rw [h1, zero_mul]
  · by_cases h2 : ψ (r, j) = 0
    · rw [h2, mul_zero]
    · exact absurd ((hM i j h1).trans (hψ r j h2)) hne

lemma recEnc_key {n : ℕ} (i : Recorded n) (j : Logical n × Retained n) (h : recordEncoding n i j ≠ 0) :
    i.1 = j.1.1 := by
  simp only [recordEncoding] at h
  by_contra hne; exact h (if_neg (fun hh => hne hh.1))

lemma auxLift_key {n : ℕ} (A : Op (AuxBasis n)) (i j : Logical n × Retained n) (h : auxLift A i j ≠ 0) :
    i.1.1 = j.1.1 := by
  simp only [auxLift] at h
  by_contra hne; exact h (if_neg (fun hh => hne (by rw [hh.1])))

lemma N_supp {n : ℕ} {R : Type} (S : Finset (Auxiliary n)) (c : AuxBasis n) (x : Address n)
    (ψ : R × (Logical n × Retained n) → ℂ) (hψ : ∀ r j, ψ (r, j) ≠ 0 → j.1.1 = x) :
    ∀ r i, lift (recordEncoding n * auxLift (setOp S c)) ψ (r, i) ≠ 0 → i.1 = x := by
  rw [lift_mul]
  apply lift_supp _ (fun j : Logical n × Retained n => j.1.1) (fun i : Recorded n => i.1) recEnc_key
  exact lift_supp _ (fun j : Logical n × Retained n => j.1.1) (fun j : Logical n × Retained n => j.1.1)
    (auxLift_key _) x ψ hψ

lemma lift_eq_of_vec {R a : Type} [Fintype a] (M M' : Op a) (ψ : R × a → ℂ)
    (h : ∀ r, M *ᵥ (fun j => ψ (r, j)) = M' *ᵥ (fun j => ψ (r, j))) : lift M ψ = lift M' ψ := by
  funext ⟨r, i⟩
  exact congrFun (h r) i

theorem iso_MA {n : ℕ} (A : Op (Recorded n)) (hA : A.IsHermitian) (t : ℝ) {R : Type} [Fintype R] [DecidableEq R]
    (φ : R × (Logical n × Retained n) → ℂ)
    (hφ : ∀ i, φ i ≠ 0 → ∀ q ∈ rootCarrier n 0, i.2.2.1 q = false) :
    vnorm (lift (evolve A t * recordEncoding n * P0 n) φ) = vnorm φ := by
  apply lift_iso
  intro r
  have hU := evolve_unitary _ hA t
  have hMM : (evolve A t * recordEncoding n * P0 n)ᴴ * (evolve A t * recordEncoding n * P0 n) =
      (P0 n)ᴴ * P0 n := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (evolve A t)ᴴ, hU, Matrix.one_mul,
      ← Matrix.mul_assoc (recordEncoding n)ᴴ, recordEncoding_iso, Matrix.one_mul]
  rw [hMM, ← Matrix.mulVec_mulVec, P0, auxLift_conjT]
  funext ⟨l, a, d⟩
  rw [auxLift_mulVec]
  have : (fun x => (auxLift (setOp (rootCarrier n 0) (startCarrier n)) *ᵥ fun j => φ (r, j)) (l, x, d)) =
      setOp (rootCarrier n 0) (startCarrier n) *ᵥ (fun x => φ (r, (l, (x, d)))) := by
    funext x; rw [auxLift_mulVec]
  rw [this]
  convert congrFun (setOp_adj (rootCarrier n 0) (startCarrier n) (fun x => φ (r, (l, (x, d)))) (fun u hu => hφ _ hu)) a using 3

lemma decomp_in {n : ℕ} {R : Type} (x : Address n) (v : R × Logical n → ℂ) (hv : ∀ r l, v (r, l) ≠ 0 → l.1 = x)
    (r : R) (φ : Retained n → ℂ) :
    (fun j : Logical n × Retained n => v (r, j.1) * φ j.2) =
      ∑ b : Bool, v (r, (x, b)) • (fun j : Logical n × Retained n => if j.1 = (x, b) then φ j.2 else 0) := by
  funext ⟨⟨y, b0⟩, ret⟩
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hy : y = x
  · subst hy
    rw [Finset.sum_eq_single b0]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · have : v (r, (y, b0)) = 0 := by by_contra h; exact hy (hv r _ h)
    rw [this, zero_mul]
    symm; apply Finset.sum_eq_zero; intro b _
    simp [hy]

lemma decomp_out {n : ℕ} {R : Type} (x : Address n) (D : Database n) (v : R × Logical n → ℂ)
    (hv : ∀ r l, v (r, l) ≠ 0 → l.1 = x) (r : R) (ψ : Retained n → ℂ) :
    (fun j : Logical n × Retained n => v (r, sigmaD D j.1) * ψ j.2) =
      ∑ b : Bool, v (r, (x, b)) •
        (fun j : Logical n × Retained n => if j.1 = (x, xor b (D x)) then ψ j.2 else 0) := by
  funext ⟨⟨y, b0⟩, ret⟩
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, sigmaD]
  by_cases hy : y = x
  · subst hy
    rw [Finset.sum_eq_single (xor b0 (D y))]
    · simp
    · intro b _ hb
      rw [if_neg, mul_zero]
      intro h
      apply hb
      have h2 : b0 = xor b (D y) := by simpa using h
      rw [h2]; cases b <;> cases D y <;> rfl
    · simp
  · have : v (r, (y, xor b0 (D y))) = 0 := by by_contra h; exact hy (hv r _ h)
    rw [this, zero_mul]
    symm; apply Finset.sum_eq_zero; intro b _
    simp [hy]

theorem exactL {n : ℕ} (hn : 1 ≤ n) (E : StaticErrors n) (Ω Δ : ℝ) (hΩ : 0 < Ω) (x : Address n)
    (D : Database n) {R : Type} (v : R × Logical n → ℂ) (hv : ∀ r l, v (r, l) ≠ 0 → l.1 = x)
    (φ : Retained n → ℂ) (hφ : ∀ r, φ r ≠ 0 → Good x D r) :
    lift (evolve (Kx E Ω Δ x) (Real.pi / Ω) * recordEncoding n * P0 n)
        (fun i : R × (Logical n × Retained n) => v (i.1, i.2.1) * φ i.2.2) =
      gphase (n := n) Ω Δ • lift (Gop n) (fun i : R × (Logical n × Retained n) =>
        v (i.1, sigmaD D i.2.1) * (evolve (Kidx E Ω Δ x) (Real.pi / Ω) *ᵥ φ) i.2.2) := by
  funext ⟨r, i⟩
  have e1 : lift (evolve (Kx E Ω Δ x) (Real.pi / Ω) * recordEncoding n * P0 n)
      (fun i : R × (Logical n × Retained n) => v (i.1, i.2.1) * φ i.2.2) (r, i) =
      ((evolve (Kx E Ω Δ x) (Real.pi / Ω) * recordEncoding n * P0 n) *ᵥ
        (fun j : Logical n × Retained n => v (r, j.1) * φ j.2)) i := rfl
  have e2 : (gphase (n := n) Ω Δ • lift (Gop n) (fun i : R × (Logical n × Retained n) =>
        v (i.1, sigmaD D i.2.1) * (evolve (Kidx E Ω Δ x) (Real.pi / Ω) *ᵥ φ) i.2.2)) (r, i) =
      (gphase (n := n) Ω Δ • (Gop n *ᵥ (fun j : Logical n × Retained n =>
        v (r, sigmaD D j.1) * (evolve (Kidx E Ω Δ x) (Real.pi / Ω) *ᵥ φ) j.2))) i := rfl
  rw [e1, e2, decomp_in x v hv r φ, decomp_out x D v hv r, Matrix.mulVec_sum, Matrix.mulVec_sum,
    Finset.smul_sum]
  apply congrFun
  apply Finset.sum_congr rfl; intro b _
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, exact0 hn E Ω Δ hΩ x D b φ hφ, smul_comm]

lemma evolve_add {a : Type} [Fintype a] [DecidableEq a] (A : Op a) (s t : ℝ) :
    evolve A (s + t) = evolve A s * evolve A t := by
  unfold evolve
  rw [← Matrix.exp_add_of_commute]
  · congr 1; rw [← add_smul]; congr 1; push_cast; ring
  · exact ((Commute.refl A).smul_left _).smul_right _

lemma vnorm_clean {n : ℕ} (D : Database n) : vnorm (cleanVec D) = 1 := by
  unfold vnorm cleanVec ket
  rw [Finset.sum_eq_single ((fun _ => false), D)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma clean_good {n : ℕ} (x : Address n) (D : Database n) : ∀ r, cleanVec D r ≠ 0 → Good x D r := by
  intro r hr
  have : r = ((fun _ => false), D) := by
    by_contra h; apply hr; simp only [cleanVec, ket_apply', if_neg h]
  subst this
  exact ⟨fun _ _ => rfl, rfl⟩

def sigmaEquiv {n : ℕ} (D : Database n) : Logical n ≃ Logical n :=
  Function.Involutive.toPerm (sigmaD D) (by
    intro l; obtain ⟨a, b⟩ := l; simp only [sigmaD]; congr 1; cases b <;> cases D a <;> rfl)

lemma vnorm_sigma {n : ℕ} {R : Type} [Fintype R] (D : Database n) (w : R × Logical n → ℂ) :
    vnorm (fun j : R × Logical n => w (j.1, sigmaD D j.2)) = vnorm w :=
  vnorm_comp_equiv (Equiv.prodCongr (Equiv.refl R) (sigmaEquiv D)) w

lemma rootvac_sub {n : ℕ} (f g : Retained n → ℂ) (hf : ∀ u, f u ≠ 0 → ∀ q ∈ rootSet n, u.1 q = false)
    (hg : ∀ u, g u ≠ 0 → ∀ q ∈ rootSet n, u.1 q = false) :
    ∀ u, (f - g) u ≠ 0 → ∀ q ∈ rootSet n, u.1 q = false := by
  intro u hu
  by_cases h : f u = 0
  · apply hg; intro h'; apply hu; simp [h, h']
  · exact hf u h

lemma xi_diff {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (D : Database n) (t : ℝ) (ht : 0 ≤ t) :
    vnorm (evolve (Kid E Ω Δ) t *ᵥ cleanVec D - evolve (Kidx E Ω Δ x) t *ᵥ cleanVec D) ≤
      t * branchWeight E := by
  refine (duhamel_vec _ _ (herm_Kid E Ω Δ) (herm_Kidx E Ω Δ x) t _).trans ?_
  rw [vnorm_clean, mul_one, abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (kid_bound E Ω Δ x) ht

theorem vector_bound {n : ℕ} (hn : 1 ≤ n) (Ω Δ : ℝ) (hΩ : 0 < Ω) (E : StaticErrors n)
    (D : Database n) (k : ℕ) {R : Type} [Fintype R] [DecidableEq R] (v : R × Logical n → ℂ) :
    vnorm (lift (Mop E Ω Δ) (fun i : R × (Logical n × Retained n) => v (i.1, i.2.1) * Xi E Ω Δ D k i.2.2) -
      gphase (n := n) Ω Δ • lift (Gop n) (fun i : R × (Logical n × Retained n) =>
        v (i.1, sigmaD D i.2.1) * Xi E Ω Δ D (k+1) i.2.2)) ≤
      (2*k+2) * (Real.pi / Ω) * branchWeight E * vnorm v := by
  have hτ : 0 < Real.pi / Ω := div_pos Real.pi_pos hΩ
  have hW : 0 ≤ branchWeight E := branchWeight_nonneg E
  set τ := Real.pi / Ω with hτdef
  set W := branchWeight E with hWdef
  set g := gphase (n := n) Ω Δ with hgdef
  set N := recordEncoding n * P0 n with hNdef
  let vx : Address n → R × Logical n → ℂ := fun x i => if i.2.1 = x then v i else 0
  let ψx : Address n → R × (Logical n × Retained n) → ℂ :=
    fun x i => vx x (i.1, i.2.1) * Xi E Ω Δ D k i.2.2
  let ζx : Address n → R × (Logical n × Retained n) → ℂ :=
    fun x i => vx x (i.1, sigmaD D i.2.1) * Xi E Ω Δ D (k+1) i.2.2
  have hvx_supp : ∀ x r l, vx x (r, l) ≠ 0 → l.1 = x := by
    intro x r l h; by_contra hne; exact h (by simp [vx, hne])
  have hvsum : v = ∑ x, vx x := by
    funext i; rw [Finset.sum_apply, Finset.sum_eq_single i.2.1]
    · simp [vx]
    · intro x _ hx; simp [vx, Ne.symm hx]
    · simp
  have hψsum : (fun i : R × (Logical n × Retained n) => v (i.1, i.2.1) * Xi E Ω Δ D k i.2.2) = ∑ x, ψx x := by
    funext i; rw [Finset.sum_apply, Finset.sum_eq_single i.2.1.1]
    · simp [ψx, vx]
    · intro x _ hx; simp [ψx, vx, Ne.symm hx]
    · simp
  have hζsum : (fun i : R × (Logical n × Retained n) => v (i.1, sigmaD D i.2.1) * Xi E Ω Δ D (k+1) i.2.2) =
      ∑ x, ζx x := by
    funext i; rw [Finset.sum_apply, Finset.sum_eq_single i.2.1.1]
    · simp [ζx, vx, sigmaD]
    · intro x _ hx; simp [ζx, vx, sigmaD, Ne.symm hx]
    · simp
  set χ := lift N (fun i : R × (Logical n × Retained n) => v (i.1, i.2.1) * Xi E Ω Δ D k i.2.2) with hχdef
  let dx : Address n → R × Recorded n → ℂ :=
    fun x => lift (evolve (Khat E Ω Δ) τ) (lift N (ψx x)) - g • lift (Gop n) (ζx x)
  have hMop : Mop E Ω Δ = evolve (realizedHamiltonian E Ω Δ) τ * N := by
    rw [Mop, Matrix.mul_assoc]
  have hsplit : lift (Mop E Ω Δ) (fun i : R × (Logical n × Retained n) => v (i.1, i.2.1) * Xi E Ω Δ D k i.2.2) -
      g • lift (Gop n) (fun i : R × (Logical n × Retained n) => v (i.1, sigmaD D i.2.1) * Xi E Ω Δ D (k+1) i.2.2) =
      (lift (evolve (realizedHamiltonian E Ω Δ) τ) χ - lift (evolve (Khat E Ω Δ) τ) χ) + ∑ x, dx x := by
    have h2 : lift (evolve (Khat E Ω Δ) τ) χ = ∑ x, lift (evolve (Khat E Ω Δ) τ) (lift N (ψx x)) := by
      rw [hχdef, hψsum, lift_sum_right, lift_sum_right]
    have h3 : g • lift (Gop n) (fun i : R × (Logical n × Retained n) =>
        v (i.1, sigmaD D i.2.1) * Xi E Ω Δ D (k+1) i.2.2) = ∑ x, g • lift (Gop n) (ζx x) := by
      rw [hζsum, lift_sum_right, Finset.smul_sum]
    rw [hMop, lift_mul, h3]
    simp only [dx]
    rw [Finset.sum_sub_distrib, ← h2]
    abel

  have hψroot : ∀ i : R × (Logical n × Retained n), v (i.1, i.2.1) * Xi E Ω Δ D k i.2.2 ≠ 0 →
      ∀ q ∈ rootCarrier n 0, i.2.2.1 q = false := by
    intro i hi q hq
    exact (Xi_props E Ω Δ D k).2 i.2.2 (right_ne_zero_of_mul hi) q (Finset.mem_union_left _ hq)
  have hχ : vnorm χ = vnorm v := by
    have e1 : vnorm (lift (evolve (realizedHamiltonian E Ω Δ) τ) χ) = vnorm χ :=
      lift_unitary _ (evolve_unitary _ (herm_realized E Ω Δ) τ) χ
    rw [← e1, hχdef, ← lift_mul, ← hMop, iso_M E Ω Δ _ hψroot, vnorm_tensor, (Xi_props E Ω Δ D k).1, mul_one]
  have hfirst : vnorm (lift (evolve (realizedHamiltonian E Ω Δ) τ) χ - lift (evolve (Khat E Ω Δ) τ) χ) ≤
      τ * W * vnorm v := by
    rw [lift_sub_left, ← hχ]
    apply lift_bound _ _ (mul_nonneg hτ.le hW)
    intro f
    rw [Matrix.sub_mulVec]
    refine (duhamel_vec _ _ (herm_realized E Ω Δ) (herm_Khat E Ω Δ) τ f).trans ?_
    rw [abs_of_pos hτ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (khat_bound E Ω Δ) hτ.le) (vnorm_nonneg f)

  have hdx : ∀ x, vnorm (dx x) ≤ ((2*k+1) * τ * W) * vnorm (vx x) := by
    intro x
    set φk := evolve (Kidx E Ω Δ x) (k * τ) *ᵥ cleanVec D with hφkdef
    have hφk : ∀ r, φk r ≠ 0 → Good x D r := good_inv hn E Ω Δ x D _ _ (clean_good x D)
    set φk1 := evolve (Kidx E Ω Δ x) τ *ᵥ φk with hφk1def
    have hφk1 : φk1 = evolve (Kidx E Ω Δ x) (((k+1 : ℕ) : ℝ) * τ) *ᵥ cleanVec D := by
      rw [hφk1def, hφkdef, Matrix.mulVec_mulVec, ← evolve_add]; congr 2; push_cast; ring
    have hφk1g : ∀ r, φk1 r ≠ 0 → Good x D r := good_inv hn E Ω Δ x D _ _ hφk
    have hsuppN : ∀ r i, lift N (ψx x) (r, i) ≠ 0 → i.1 = x :=
      N_supp _ _ x (ψx x) (fun r j h => hvx_supp x r j.1 (left_ne_zero_of_mul h))
    have hblock : lift (evolve (Khat E Ω Δ) τ) (lift N (ψx x)) = lift (evolve (Kx E Ω Δ x) τ * N) (ψx x) := by
      rw [lift_mul (evolve (Kx E Ω Δ x) τ) N (ψx x)]; apply lift_eq_of_vec; intro r; apply evolve_Khat_vec; intro i hi; exact hsuppN r i hi
    set A2 : R × (Logical n × Retained n) → ℂ :=
      fun i => vx x (i.1, i.2.1) * (Xi E Ω Δ D k - φk) i.2.2 with hA2def
    set B2 : R × (Logical n × Retained n) → ℂ :=
      fun i => vx x (i.1, sigmaD D i.2.1) * (Xi E Ω Δ D (k+1) - φk1) i.2.2 with hB2def
    have hA : ψx x = (fun i => vx x (i.1, i.2.1) * φk i.2.2) + A2 := by
      funext i; simp only [ψx, A2, Pi.add_apply, Pi.sub_apply]; ring
    have hB : ζx x = (fun i => vx x (i.1, sigmaD D i.2.1) * φk1 i.2.2) + B2 := by
      funext i; simp only [ζx, B2, Pi.add_apply, Pi.sub_apply]; ring
    have hex := exactL hn E Ω Δ hΩ x D (vx x) (hvx_supp x) φk hφk
    have hdx_eq : dx x = lift (evolve (Kx E Ω Δ x) τ * recordEncoding n * P0 n) A2 - g • lift (Gop n) B2 := by
      simp only [dx]
      rw [hblock, hA, hB, lift_add_right, lift_add_right, smul_add, hNdef, ← Matrix.mul_assoc, hex]
      abel
    have hXr := (Xi_props E Ω Δ D k).2
    have hXr' := (Xi_props E Ω Δ D (k+1)).2
    have hA2r : ∀ i, A2 i ≠ 0 → ∀ q ∈ rootCarrier n 0, i.2.2.1 q = false := by
      intro i hi q hq
      exact rootvac_sub _ _ hXr (fun u hu => good_rootSet hn x D u (hφk u hu)) i.2.2
        (right_ne_zero_of_mul hi) q (Finset.mem_union_left _ hq)
    have hB2r : ∀ i, B2 i ≠ 0 → ∀ q ∈ rootSet n, i.2.2.1 q = false := by
      intro i hi q hq
      exact rootvac_sub _ _ hXr' (fun u hu => good_rootSet hn x D u (hφk1g u hu)) i.2.2
        (right_ne_zero_of_mul hi) q hq
    have hnA : vnorm A2 ≤ vnorm (vx x) * (k * τ * W) := by
      have e := vnorm_tensor (vx x) (Xi E Ω Δ D k - φk)
      rw [hA2def, e]
      apply mul_le_mul_of_nonneg_left _ (vnorm_nonneg _)
      have := xi_diff E Ω Δ x D (k * τ) (by positivity)
      have e2 : Xi E Ω Δ D k - φk = evolve (Kid E Ω Δ) (k * τ) *ᵥ cleanVec D -
          evolve (Kidx E Ω Δ x) (k * τ) *ᵥ cleanVec D := rfl
      rw [e2]; exact this
    have hnB : vnorm B2 ≤ vnorm (vx x) * ((k+1) * τ * W) := by
      have e := vnorm_tensor (fun j : R × Logical n => vx x (j.1, sigmaD D j.2)) (Xi E Ω Δ D (k+1) - φk1)
      beta_reduce at e
      rw [hB2def, e, vnorm_sigma]
      apply mul_le_mul_of_nonneg_left _ (vnorm_nonneg _)
      have := xi_diff E Ω Δ x D (((k+1 : ℕ) : ℝ) * τ) (by positivity)
      have e2 : Xi E Ω Δ D (k+1) - φk1 = evolve (Kid E Ω Δ) (((k+1 : ℕ) : ℝ) * τ) *ᵥ cleanVec D -
          evolve (Kidx E Ω Δ x) (((k+1 : ℕ) : ℝ) * τ) *ᵥ cleanVec D := by rw [hφk1]; rfl
      rw [e2]
      refine this.trans (le_of_eq ?_)
      rw [hWdef]; push_cast; ring
    rw [hdx_eq]
    calc vnorm (lift (evolve (Kx E Ω Δ x) τ * recordEncoding n * P0 n) A2 - g • lift (Gop n) B2)
        ≤ vnorm (lift (evolve (Kx E Ω Δ x) τ * recordEncoding n * P0 n) A2) + vnorm (g • lift (Gop n) B2) :=
          vnorm_sub_le _ _
      _ = vnorm A2 + vnorm B2 := by
          rw [iso_MA _ (herm_Kx E Ω Δ x) τ A2 hA2r, vnorm_smul, unit_phase, one_mul, iso_G n B2 hB2r]
      _ ≤ vnorm (vx x) * (k * τ * W) + vnorm (vx x) * ((k+1) * τ * W) := add_le_add hnA hnB
      _ = ((2*k+1) * τ * W) * vnorm (vx x) := by ring

  have hdx_supp : ∀ x (i : R × Recorded n), dx x i ≠ 0 → i.2.1 = x := by
    intro x ⟨r, i⟩ h
    simp only [dx, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
    by_cases h1 : lift (evolve (Khat E Ω Δ) τ) (lift N (ψx x)) (r, i) = 0
    · rw [h1, zero_sub, neg_ne_zero] at h
      have h2 := right_ne_zero_of_mul h
      exact N_supp (rootSet n) (endCarrier n) x (ζx x)
        (fun r j hj => by
          have := hvx_supp x r _ (left_ne_zero_of_mul hj)
          simpa [sigmaD] using this) r i h2
    · have hsuppN : ∀ r i, lift N (ψx x) (r, i) ≠ 0 → i.1 = x :=
        N_supp _ _ x (ψx x) (fun r j h => hvx_supp x r j.1 (left_ne_zero_of_mul h))
      have hblock : lift (evolve (Khat E Ω Δ) τ) (lift N (ψx x)) =
          lift (evolve (Kx E Ω Δ x) τ) (lift N (ψx x)) := by
        apply lift_eq_of_vec; intro r; apply evolve_Khat_vec; intro i hi; exact hsuppN r i hi
      rw [hblock] at h1
      exact lift_supp _ (fun i : Recorded n => i.1) (fun i : Recorded n => i.1)
        (evolve_Kx_block E Ω Δ x τ) x _ hsuppN r i h1
  have hsec1 := sector_sq (fun i : R × Recorded n => i.2.1) dx hdx_supp
  have hsec2 : vnorm v ^ 2 = ∑ x, vnorm (vx x) ^ 2 := by
    conv_lhs => rw [hvsum]
    exact sector_sq (fun i : R × Logical n => i.2.1) vx (fun x i h => hvx_supp x i.1 i.2 h)
  have hc : 0 ≤ (2*(k:ℝ)+1) * τ * W := by positivity
  have hsum : vnorm (∑ x, dx x) ≤ ((2*k+1) * τ * W) * vnorm v := by
    rw [← pow_le_pow_iff_left₀ (vnorm_nonneg _) (mul_nonneg hc (vnorm_nonneg _)) two_ne_zero, hsec1,
      mul_pow, hsec2, Finset.mul_sum]
    apply Finset.sum_le_sum; intro x _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (vnorm_nonneg _) (hdx x) 2
  rw [hsplit]
  calc vnorm ((lift (evolve (realizedHamiltonian E Ω Δ) τ) χ - lift (evolve (Khat E Ω Δ) τ) χ) + ∑ x, dx x)
      ≤ vnorm (lift (evolve (realizedHamiltonian E Ω Δ) τ) χ - lift (evolve (Khat E Ω Δ) τ) χ) +
          vnorm (∑ x, dx x) := vnorm_add_le _ _
    _ ≤ τ * W * vnorm v + ((2*k+1) * τ * W) * vnorm v := add_le_add hfirst hsum
    _ = (2*k+2) * τ * W * vnorm v := by ring

end ScalablePassiveQRAM.Device.STAT


