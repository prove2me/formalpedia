-- Prove2me | solution 1 for CoherentZThreshold.eq_100
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T13:29:55.460173+00:00
-- url     : https://prove2.me/submissions/65df8520-8a6a-4ab5-a8b6-512d3db66769

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace CoherentZThreshold

lemma czt3_sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> simp [sgn, h11, h10]

lemma czt3_sgn_sq (t : ZMod 2) : sgn t * sgn t = 1 := by
  unfold sgn; split_ifs <;> simp

lemma czt3_sgn_star (t : ZMod 2) : star (sgn t) = sgn t := by
  unfold sgn; split_ifs <;> simp

lemma czt3_sgn_conj (t : ZMod 2) : (starRingEnd ℂ) (sgn t) = sgn t := by
  unfold sgn; split_ifs <;> simp

lemma czt3_sgn_norm (t : ZMod 2) : ‖sgn t‖ = 1 := by
  unfold sgn; split_ifs <;> simp

lemma czt3_inj {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) :
    Function.Injective (fun x : F2Vec k × F2Vec mX => x.1 ᵥ* C.OX + x.2 ᵥ* C.HX) := by
  have hZ : C.HX * C.OZᵀ = 0 := by
    have := congrArg Matrix.transpose C.OZ_HX
    simpa [Matrix.transpose_mul] using this
  have key : ∀ x : F2Vec k × F2Vec mX, (x.1 ᵥ* C.OX + x.2 ᵥ* C.HX) ᵥ* C.OZᵀ = x.1 := by
    intro x
    rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hZ, C.OX_OZ]
    simp
  intro x x' h
  have h1 : x.1 = x'.1 := by
    rw [← key x, ← key x']; simp only at h; rw [h]
  have h2 : x.2 ᵥ* C.HX = x'.2 ᵥ* C.HX := by
    simp only at h; rw [h1] at h; exact add_left_cancel h
  have hli := C.HX_indep
  rw [Fintype.linearIndependent_iff] at hli
  have h3 : x.2 = x'.2 := by
    have := hli (x.2 - x'.2) (by
      have e : ∑ i, (x.2 - x'.2) i • C.HX i = (x.2 - x'.2) ᵥ* C.HX := by
        funext j; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
      rw [e, Matrix.sub_vecMul, h2, sub_self])
    funext i; have := this i; simpa [sub_eq_zero] using this
  exact Prod.ext h1 h3


lemma czt3_inner {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (a c : F2Vec k × F2Vec mX → ℂ)
    (d : F2Vec n → ℂ) :
    star (∑ x : F2Vec k × F2Vec mX, a x • ket (x.1 ᵥ* C.OX + x.2 ᵥ* C.HX)) ⬝ᵥ
      (Matrix.diagonal d *ᵥ ∑ x : F2Vec k × F2Vec mX, c x • ket (x.1 ᵥ* C.OX + x.2 ᵥ* C.HX))
    = ∑ x, star (a x) * d (x.1 ᵥ* C.OX + x.2 ᵥ* C.HX) * c x := by
  have hinj := czt3_inj C
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Finset.sum_apply, Pi.smul_apply,
    ket, Pi.single_apply, smul_eq_mul, star_sum, star_mul']
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single x]
  · simp; ring
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : b = x'.1 ᵥ* C.OX + x'.2 ᵥ* C.HX
    · have h2 : b ≠ x.1 ᵥ* C.OX + x.2 ᵥ* C.HX := by
        intro h2; exact hx' (hinj (h1.symm.trans h2))
      simp [h2]
    · simp [h1]
  · simp


lemma czt3_ketSZ {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (s : F2Vec mX) (α : F2Vec k) :
    ketSZ C s α = ∑ x : F2Vec k × F2Vec mX,
      (if x.1 = α then ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹ * sgn (s ⬝ᵥ x.2) else 0) •
        ket (x.1 ᵥ* C.OX + x.2 ᵥ* C.HX) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single α]
  · unfold ketSZ
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [smul_smul]
  · intro b _ hb
    simp [hb]
  · simp

lemma czt3_ketSX {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (s : F2Vec mX) (p : F2Vec k) :
    ketSX C s p = ∑ x : F2Vec k × F2Vec mX,
      (((Real.sqrt 2 ^ k : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹ * sgn (x.1 ⬝ᵥ p) *
        sgn (s ⬝ᵥ x.2)) • ket (x.1 ᵥ* C.OX + x.2 ᵥ* C.HX) := by
  rw [Fintype.sum_prod_type]
  unfold ketSX ketSZ
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1; ring

lemma czt3_inner2 {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (a c : F2Vec k × F2Vec mX → ℂ)
    (d : F2Vec n → ℂ) (M : Matrix (F2Vec n) (F2Vec n) ℂ) (hM : M = Matrix.diagonal d) :
    star (∑ x : F2Vec k × F2Vec mX, a x • ket (x.1 ᵥ* C.OX + x.2 ᵥ* C.HX)) ⬝ᵥ
      (M *ᵥ ∑ x : F2Vec k × F2Vec mX, c x • ket (x.1 ᵥ* C.OX + x.2 ᵥ* C.HX))
    = ∑ x, star (a x) * d (x.1 ᵥ* C.OX + x.2 ᵥ* C.HX) * c x := by
  subst hM; exact czt3_inner C a c d

lemma czt3_Utheta {n : ℕ} (θ : Fin n → ℝ) : Utheta θ = Matrix.diagonal (fun b => Utheta θ b b) := by
  unfold Utheta; simp

lemma czt3_amp {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (s : F2Vec mX) (u : F2Vec k) :
    amp C θ s u = (((Real.sqrt 2 ^ k : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹) ^ 2 *
      ∑ x : F2Vec k × F2Vec mX, sgn (x.1 ⬝ᵥ u) * sgn (s ⬝ᵥ x.2) *
        Utheta θ (x.1 ᵥ* C.OX + x.2 ᵥ* C.HX) (x.1 ᵥ* C.OX + x.2 ᵥ* C.HX) := by
  unfold amp
  rw [czt3_ketSX, czt3_ketSX, czt3_inner2 C _ _ (fun b => Utheta θ b b) _ (czt3_Utheta θ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  generalize Utheta θ (x.1 ᵥ* C.OX + x.2 ᵥ* C.HX) (x.1 ᵥ* C.OX + x.2 ᵥ* C.HX) = G
  rw [Complex.star_def]
  simp only [map_mul, map_inv₀, Complex.conj_ofReal, czt3_sgn_conj, dotProduct_zero, zero_dotProduct]
  have h0 : sgn (0 : ZMod 2) = 1 := by simp [sgn]
  simp only [h0, mul_one]
  ring

lemma czt3_char_add2 {N : ℕ} (ξ y z : F2Vec N) :
    character ξ (y + z) = character ξ y * character ξ z := by
  unfold character; rw [dotProduct_add, czt3_sgn_add]

lemma czt3_char_add {N : ℕ} (ξ η y : F2Vec N) :
    character (ξ + η) y = character ξ y * character η y := by
  unfold character; rw [add_dotProduct, czt3_sgn_add]

lemma czt3_char_comm {N : ℕ} (ξ y : F2Vec N) : character ξ y = character y ξ := by
  unfold character; rw [dotProduct_comm]

lemma czt3_char_conj {N : ℕ} (ξ y : F2Vec N) : (starRingEnd ℂ) (character ξ y) = character ξ y := by
  unfold character sgn
  split_ifs <;> simp

lemma czt3_add_eq_zero {N : ℕ} (y x : F2Vec N) : y + x = 0 ↔ y = x := by
  constructor
  · intro h0
    funext i
    have := congrFun h0 i
    simp at this
    have h2 : ∀ s t : ZMod 2, s + t = 0 → s = t := by decide
    exact h2 _ _ this
  · intro h0; subst h0; funext i; simp; exact (by decide : ∀ s : ZMod 2, s + s = 0) _

lemma czt3_orth {N : ℕ} (a : F2Vec N) :
    ∑ y : F2Vec N, character a y = if a = 0 then (2:ℂ) ^ N else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [character, sgn, dotProduct]
  · rw [if_neg ha]
    obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
      by_contra hc; push Not at hc; exact ha (funext hc)
    have hj1 : a j = 1 := by
      have : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
      exact this _ hj
    have key : ∀ y, character a (y + Pi.single j 1) = - character a y := by
      intro y
      rw [czt3_char_add2]
      have : character a (Pi.single j 1) = -1 := by
        unfold character sgn
        rw [dotProduct_single, hj1]; simp
      rw [this]; ring
    have hs : ∑ y : F2Vec N, character a y = ∑ y : F2Vec N, character a (y + Pi.single j 1) :=
      (Fintype.sum_equiv (Equiv.addRight (Pi.single j 1)) _ _ (fun y => rfl)).symm
    simp_rw [key, Finset.sum_neg_distrib] at hs
    have : (2:ℂ) * ∑ y : F2Vec N, character a y = 0 := by linear_combination hs
    simpa using this


lemma czt3_parseval {N : ℕ} (f : F2Vec N → ℂ) :
    ∑ s : F2Vec N, ‖∑ y, character s y * f y‖ ^ 2 = 2 ^ N * ∑ y, ‖f y‖ ^ 2 := by
  have step : ∀ s : F2Vec N, (∑ y, character s y * f y) * (starRingEnd ℂ) (∑ y, character s y * f y)
      = ∑ y, ∑ z, f y * (starRingEnd ℂ) (f z) * character (y + z) s := by
    intro s
    simp only [map_mul, map_sum, czt3_char_conj]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [czt3_char_add, czt3_char_comm y s, czt3_char_comm z s]; ring
  have key : ((∑ s : F2Vec N, ‖∑ y, character s y * f y‖ ^ 2 : ℝ) : ℂ)
      = ((2 ^ N * ∑ y, ‖f y‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have : ∀ s, ((‖∑ y, character s y * f y‖ : ℂ)) ^ 2
        = (∑ y, character s y * f y) * (starRingEnd ℂ) (∑ y, character s y * f y) := by
      intro s; rw [Complex.mul_conj']
    simp_rw [this, step]
    rw [Finset.sum_comm]
    have inner : ∀ y : F2Vec N, ∑ s : F2Vec N, ∑ z : F2Vec N, f y * (starRingEnd ℂ) (f z) * character (y + z) s
        = f y * (starRingEnd ℂ) (f y) * (2:ℂ)^N := by
      intro y
      rw [Finset.sum_comm]
      have : ∀ z : F2Vec N, ∑ s : F2Vec N, f y * (starRingEnd ℂ) (f z) * character (y + z) s
          = f y * (starRingEnd ℂ) (f z) * (if y + z = 0 then (2:ℂ)^N else 0) := by
        intro z; rw [← Finset.mul_sum, czt3_orth]
      simp_rw [this, czt3_add_eq_zero]
      simp [mul_ite]
    simp_rw [inner]
    have : ∀ y, f y * (starRingEnd ℂ) (f y) = ((‖f y‖ ^ 2 : ℝ) : ℂ) := by
      intro y; rw [Complex.mul_conj']; push_cast; ring
    simp_rw [this]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    push_cast; ring
  exact_mod_cast key


lemma czt3_Unorm {n : ℕ} (θ : Fin n → ℝ) (b : F2Vec n) : ‖Utheta θ b b‖ = 1 := by
  have : Utheta θ b b = ∏ j, Complex.exp (Complex.I * (θ j : ℂ) * sgn (b j)) := by simp [Utheta]
  rw [this, norm_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [Complex.norm_exp]
  unfold sgn
  split_ifs <;> simp

lemma czt3_K (mX k : ℕ) :
    ((((Real.sqrt 2 ^ k : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹) ^ 2 : ℂ)
      = (((2:ℝ) ^ k * 2 ^ mX)⁻¹ : ℝ) := by
  have h1 : ((Real.sqrt 2 ^ k : ℝ)) ^ 2 = 2 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  have h2 : ((Real.sqrt 2 ^ mX : ℝ)) ^ 2 = 2 ^ mX := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  have h3 : (Real.sqrt 2 ^ k : ℝ) ≠ 0 := by positivity
  have h4 : (Real.sqrt 2 ^ mX : ℝ) ≠ 0 := by positivity
  have : (((Real.sqrt 2 ^ k : ℝ)⁻¹ * (Real.sqrt 2 ^ mX : ℝ)⁻¹) ^ 2 : ℝ) = ((2:ℝ) ^ k * 2 ^ mX)⁻¹ := by
    rw [mul_pow, inv_pow, inv_pow, h1, h2, mul_inv]
  rw [← this]; push_cast; rfl

lemma czt3_sumQ {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) :
    ∑ s : F2Vec mX, ∑ u : F2Vec k, Qprob C θ s u = 1 := by
  set g : F2Vec k × F2Vec mX → ℂ := fun x => Utheta θ (x.1 ᵥ* C.OX + x.2 ᵥ* C.HX) (x.1 ᵥ* C.OX + x.2 ᵥ* C.HX) with hg
  have hgn : ∀ x, ‖g x‖ = 1 := fun x => czt3_Unorm θ _
  have hQ : ∀ s u, Qprob C θ s u = (((2:ℝ) ^ k * 2 ^ mX)⁻¹) ^ 2 *
      ‖∑ α, character u α * ∑ y, character s y * g (α, y)‖ ^ 2 := by
    intro s u
    unfold Qprob
    rw [Complex.normSq_eq_norm_sq, czt3_amp, czt3_K mX k, norm_mul, Complex.norm_real, mul_pow,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    congr 2
    rw [Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold character
    rw [dotProduct_comm u α]; simp only [hg]; ring
  simp_rw [hQ]
  simp_rw [← Finset.mul_sum]
  have e1 : ∀ s : F2Vec mX, ∑ u : F2Vec k, ‖∑ α, character u α * ∑ y, character s y * g (α, y)‖ ^ 2
      = 2 ^ k * ∑ α, ‖∑ y, character s y * g (α, y)‖ ^ 2 := fun s =>
    czt3_parseval (fun α => ∑ y, character s y * g (α, y))
  simp_rw [e1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have e2 : ∀ α : F2Vec k, ∑ s : F2Vec mX, ‖∑ y, character s y * g (α, y)‖ ^ 2
      = 2 ^ mX * ∑ y, ‖g (α, y)‖ ^ 2 := fun α => czt3_parseval (fun y => g (α, y))
  simp_rw [e2]
  simp only [hgn]
  simp
  have : (2:ℝ) ^ k * 2 ^ mX ≠ 0 := by positivity
  field_simp


lemma czt3_fid {ι S : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype S] (L : S → Matrix ι ι ℂ) :
    entFidelity (fun ρ : Matrix ι ι ℂ => ∑ s, L s * ρ * (L s)ᴴ)
      = (∑ s, ‖∑ a, L s a a‖ ^ 2) / (Fintype.card ι : ℝ) ^ 2 := by
  set c : ℂ := ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ with hc
  have hq : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  have hc2 : c * c = ((Fintype.card ι : ℝ) : ℂ)⁻¹ := by
    rw [hc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  have hcs : star c = c := by rw [hc]; simp
  have hY : ∀ (a a' : ι), (idTensor (fun ρ : Matrix ι ι ℂ => ∑ s, L s * ρ * (L s)ᴴ)
      (vecMulVec (maxEntVec ι) (star (maxEntVec ι)))) (a, a) (a', a')
      = c * c * ∑ s, L s a a * star (L s a' a') := by
    intro a a'
    have h0 : ∀ (Λ : Matrix ι ι ℂ → Matrix ι ι ℂ) (X : Matrix (ι × ι) (ι × ι) ℂ) (r a r' a' : ι),
        idTensor Λ X (r, a) (r', a') = Λ (Matrix.of fun b b' => X (r, b) (r', b')) a a' :=
      fun _ _ _ _ _ _ => rfl
    rw [h0]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      vecMulVec_apply, maxEntVec, Pi.star_apply, ← hc]
    simp [Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm, hcs]
    have hcs' : starRingEnd ℂ c = c := hcs
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single a']
    · rw [if_pos rfl, hcs']; ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  unfold entFidelity
  have hcs' : starRingEnd ℂ c = c := hcs
  have hsum : star (maxEntVec ι) ⬝ᵥ (idTensor (fun ρ : Matrix ι ι ℂ => ∑ s, L s * ρ * (L s)ᴴ)
      (vecMulVec (maxEntVec ι) (star (maxEntVec ι))) *ᵥ maxEntVec ι)
      = c * c * c * c * ∑ a, ∑ a', ∑ s, L s a a * star (L s a' a') := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, maxEntVec, Pi.star_apply, ← hc]
    simp only [apply_ite (starRingEnd ℂ), ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, map_zero, hcs', zero_mul, mul_zero, Finset.sum_const_zero]
    simp only [apply_ite star, star_zero, hcs, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, hY]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  have h2 : ∑ a, ∑ a', ∑ s, L s a a * star (L s a' a') = ((∑ s, ‖∑ a, L s a a‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have : ∀ z : ℂ, ((‖z‖ : ℂ)) ^ 2 = z * star z := fun z => by
      rw [Complex.star_def, Complex.mul_conj']
    rw [this, star_sum, Finset.sum_mul_sum]
  rw [hsum, h2]
  have hq' : (c * c * c * c : ℂ) = (((Fintype.card ι : ℝ) ^ 2)⁻¹ : ℝ) := by
    have : c * c * c * c = (c * c) * (c * c) := by ring
    rw [this, hc2]; push_cast; rw [← mul_inv, sq]
  rw [hq', ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_inv_mul]


lemma czt3_N0 (m : ℕ) : ((Real.sqrt 2 ^ m : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 ^ m : ℝ) : ℂ)⁻¹ = ((2:ℂ) ^ m)⁻¹ := by
  have h1 : ((Real.sqrt 2 ^ m : ℝ)) * (Real.sqrt 2 ^ m) = 2 ^ m := by
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  rw [← mul_inv, ← Complex.ofReal_mul, h1]; push_cast; rfl

lemma czt3_orth1 {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (s : F2Vec mX) (β α : F2Vec k) :
    star (ketSZ C s β) ⬝ᵥ ketSZ C s α = if β = α then 1 else 0 := by
  have h := czt3_inner C (fun x => if x.1 = β then ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹ * sgn (s ⬝ᵥ x.2) else 0)
    (fun x => if x.1 = α then ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹ * sgn (s ⬝ᵥ x.2) else 0) (fun _ => 1)
  rw [show (Matrix.diagonal fun _ : F2Vec n => (1:ℂ)) = 1 from Matrix.diagonal_one,
    Matrix.one_mulVec] at h
  rw [czt3_ketSZ, czt3_ketSZ, h, Fintype.sum_prod_type]
  by_cases hba : β = α
  · subst hba
    rw [if_pos rfl, Finset.sum_eq_single β]
    · have : ∀ y : F2Vec mX, star (if β = β then ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹ * sgn (s ⬝ᵥ y) else 0) * 1 *
          (if β = β then ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹ * sgn (s ⬝ᵥ y) else 0)
          = ((2:ℂ) ^ mX)⁻¹ := by
        intro y
        rw [if_pos rfl, star_mul', czt3_sgn_star]
        have hr : star (((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹ := by
          rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
        rw [hr, ← czt3_N0]
        have := czt3_sgn_sq (s ⬝ᵥ y)
        linear_combination (((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹) * this
      rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_const, Finset.card_univ]
      simp [F2Vec, ZMod.card]
    · intro b _ hb; simp [hb]
    · simp
  · rw [if_neg hba]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases h1 : a = β
    · have : a ≠ α := fun h2 => hba (h1.symm.trans h2)
      simp [this]
    · simp [h1]


lemma czt3_projS {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (s : F2Vec mX) (v : F2Vec n → ℂ) :
    projS C s *ᵥ v = ∑ α, (star (ketSZ C s α) ⬝ᵥ v) • ketSZ C s α := by
  ext b
  simp only [projS, Matrix.sum_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, Pi.star_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun c _ => ?_
  ring

lemma czt3_dotP {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (e : F2Vec n) (x : F2Vec k × F2Vec mX) :
    e ⬝ᵥ (x.1 ᵥ* C.OX + x.2 ᵥ* C.HX) = x.1 ⬝ᵥ (C.OX *ᵥ e) + x.2 ⬝ᵥ (C.HX *ᵥ e) := by
  rw [dotProduct_add, dotProduct_comm e, dotProduct_comm e, ← Matrix.dotProduct_mulVec,
    ← Matrix.dotProduct_mulVec]

lemma czt3_Zket {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (e : F2Vec n) (α : F2Vec k) :
    Zop e *ᵥ ketSZ C 0 α = sgn (α ⬝ᵥ (C.OX *ᵥ e)) • ketSZ C (C.HX *ᵥ e) α := by
  have hZ : Zop e = Matrix.diagonal (fun b => sgn (e ⬝ᵥ b)) := rfl
  rw [hZ, czt3_ketSZ C 0 α, czt3_ketSZ C (C.HX *ᵥ e) α]
  ext b
  simp only [Matrix.mulVec_diagonal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : b = x.1 ᵥ* C.OX + x.2 ᵥ* C.HX
  · subst h
    rw [czt3_dotP]
    by_cases hx : x.1 = α
    · simp only [ket, Pi.single_apply, if_true, hx, czt3_sgn_add, zero_dotProduct]
      have h0 : sgn (0 : ZMod 2) = 1 := by simp [sgn]
      rw [h0, dotProduct_comm x.2 (C.HX *ᵥ e)]
      ring
    · simp [hx]
  · simp [ket, Pi.single_apply, h]


lemma czt3_diag_star {N : ℕ} (d : F2Vec N → ℂ) (hd : ∀ b, star (d b) = d b) (v w : F2Vec N → ℂ) :
    star v ⬝ᵥ (Matrix.diagonal d *ᵥ w) = star (Matrix.diagonal d *ᵥ v) ⬝ᵥ w := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, star_mul', hd]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

lemma czt3_diagK {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (e : F2Vec mX → F2Vec n)
    (s : F2Vec mX) (a : F2Vec k) :
    logicalKraus C θ e s a a = star (ketSZ C 0 a) ⬝ᵥ (krausOp C θ e s *ᵥ ketSZ C 0 a) := by
  unfold logicalKraus
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, encoder,
    Matrix.of_apply, Pi.star_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

lemma czt3_trace {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (e : F2Vec mX → F2Vec n)
    (s : F2Vec mX) (hs : C.HX *ᵥ e s = s) (a : F2Vec k) :
    logicalKraus C θ e s a a = sgn (a ⬝ᵥ (C.OX *ᵥ e s)) *
      (star (ketSZ C s a) ⬝ᵥ (Utheta θ *ᵥ ketSZ C 0 a)) := by
  rw [czt3_diagK]
  have hQ : projQ C *ᵥ ketSZ C 0 a = ketSZ C 0 a := by
    unfold projQ
    rw [czt3_projS]
    simp only [czt3_orth1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hK : krausOp C θ e s *ᵥ ketSZ C 0 a =
      Zop (e s) *ᵥ (projS C s *ᵥ (Utheta θ *ᵥ ketSZ C 0 a)) := by
    unfold krausOp
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ]
  rw [hK]
  have hZ : Zop (e s) = Matrix.diagonal (fun b => sgn (e s ⬝ᵥ b)) := rfl
  rw [hZ, czt3_diag_star _ (fun b => czt3_sgn_star _), ← hZ, czt3_Zket, hs, czt3_projS]
  rw [star_smul, czt3_sgn_star, smul_dotProduct, dotProduct_sum]
  simp only [dotProduct_smul, czt3_orth1, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]


lemma czt3_trace_sum {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (e : F2Vec mX → F2Vec n)
    (s : F2Vec mX) (hs : C.HX *ᵥ e s = s) :
    ∑ a, logicalKraus C θ e s a a = (2:ℂ) ^ k * amp C θ s (C.OX *ᵥ e s) := by
  simp_rw [czt3_trace C θ e s hs]
  rw [czt3_amp]
  have hin : ∀ a : F2Vec k, star (ketSZ C s a) ⬝ᵥ (Utheta θ *ᵥ ketSZ C 0 a) =
      ∑ x : F2Vec k × F2Vec mX, star (if x.1 = a then ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹ * sgn (s ⬝ᵥ x.2) else 0) *
        Utheta θ (x.1 ᵥ* C.OX + x.2 ᵥ* C.HX) (x.1 ᵥ* C.OX + x.2 ᵥ* C.HX) *
        (if x.1 = a then ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹ * sgn ((0 : F2Vec mX) ⬝ᵥ x.2) else 0) := by
    intro a
    rw [czt3_ketSZ C s a, czt3_ketSZ C 0 a]
    exact czt3_inner2 C _ _ (fun b => Utheta θ b b) _ (czt3_Utheta θ)
  simp_rw [hin, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hK : (((Real.sqrt 2 ^ k : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹) ^ 2
      = ((2:ℂ) ^ k)⁻¹ * ((2:ℂ) ^ mX)⁻¹ := by
    rw [sq, mul_mul_mul_comm, czt3_N0, czt3_N0]
  rw [hK]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x.1]
  · have hr : star (((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹ := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
    have h0 : sgn ((0 : F2Vec mX) ⬝ᵥ x.2) = 1 := by simp [sgn]
    rw [if_pos rfl, if_pos rfl, star_mul', czt3_sgn_star, hr, h0]
    have h2k : (2:ℂ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
    have := czt3_N0 mX
    calc _ = (((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹) *
          (sgn (x.1 ⬝ᵥ (C.OX *ᵥ e s)) * sgn (s ⬝ᵥ x.2) *
            Utheta θ (x.1 ᵥ* C.OX + x.2 ᵥ* C.HX) (x.1 ᵥ* C.OX + x.2 ᵥ* C.HX)) := by ring
      _ = _ := by rw [this]; field_simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp


lemma czt3_comb {U : Type} [Fintype U] [DecidableEq U] (a : U → ℝ) (w : U) (hw : ∀ u, a u ≤ a w)
    (h0 : ∀ u, 0 ≤ a u) :
    ∑ u ∈ Finset.univ.erase w, a u ^ 2 ≤
      1 / 2 * ∑ u, ∑ v, (if u ≠ v then a u * a v else 0) := by
  have key : ∀ u v, ((if u ≠ w ∧ v = w then a u * a v else 0) + (if u = w ∧ v ≠ w then a u * a v else 0))
      ≤ if u ≠ v then a u * a v else 0 := by
    intro u v
    by_cases h1 : u ≠ w ∧ v = w
    · have : u ≠ v := by intro h; exact h1.1 (h.trans h1.2)
      have h2 : ¬ (u = w ∧ v ≠ w) := fun h => h1.1 h.1
      rw [if_pos h1, if_neg h2, add_zero, if_pos this]
    · by_cases h2 : u = w ∧ v ≠ w
      · have : u ≠ v := by intro h; exact h2.2 (h.symm.trans h2.1)
        rw [if_neg h1, if_pos h2, zero_add, if_pos this]
      · rw [if_neg h1, if_neg h2, add_zero]
        split_ifs
        · exact mul_nonneg (h0 _) (h0 _)
        · exact le_rfl
  have hs := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) => Finset.sum_le_sum
    (fun v (_ : v ∈ Finset.univ) => key u v))
  simp only [Finset.sum_add_distrib] at hs
  have e1 : ∑ u, ∑ v, (if u ≠ w ∧ v = w then a u * a v else 0)
      = ∑ u ∈ Finset.univ.erase w, a u * a w := by
    have : ∀ u, ∑ v, (if u ≠ w ∧ v = w then a u * a v else 0) = if u ≠ w then a u * a w else 0 := by
      intro u
      by_cases hu : u = w
      · simp [hu]
      · simp [hu]
    simp_rw [this]
    rw [← Finset.sum_filter, Finset.filter_ne']
  have e2 : ∑ u, ∑ v, (if u = w ∧ v ≠ w then a u * a v else 0)
      = ∑ u ∈ Finset.univ.erase w, a u * a w := by
    have : ∀ u, ∑ v, (if u = w ∧ v ≠ w then a u * a v else 0)
        = if u = w then ∑ v, (if v ≠ w then a w * a v else 0) else 0 := by
      intro u
      by_cases hu : u = w
      · subst hu; simp
      · simp [hu]
    simp_rw [this]
    rw [Finset.sum_ite_eq' Finset.univ w, if_pos (Finset.mem_univ w), ← Finset.sum_filter,
      Finset.filter_ne']
    exact Finset.sum_congr rfl fun v _ => mul_comm _ _
  rw [e1, e2] at hs
  have h3 : ∑ u ∈ Finset.univ.erase w, a u ^ 2 ≤ ∑ u ∈ Finset.univ.erase w, a u * a w :=
    Finset.sum_le_sum fun u _ => by nlinarith [hw u, h0 u]
  linarith


lemma czt3_main {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ)
    (uhat : F2Vec mX → F2Vec k) (e : F2Vec mX → F2Vec n) (hML : IsMLDecoder C θ uhat)
    (he : IsRecoveryFor C uhat e) :
    1 - entFidelity (logicalChannel C θ e) ≤
      1 / 2 * ∑ p ∈ Finset.univ.filter (fun p : F2Vec k × F2Vec k => p.1 ≠ p.2), pairOverlap C θ p.1 p.2 := by
  have hch : logicalChannel C θ e = fun ρ => ∑ s, logicalKraus C θ e s * ρ * (logicalKraus C θ e s)ᴴ := rfl
  have hF : entFidelity (logicalChannel C θ e) = ∑ s, Qprob C θ s (uhat s) := by
    rw [hch, czt3_fid]
    have hcard : (Fintype.card (F2Vec k) : ℝ) = 2 ^ k := by simp [F2Vec, ZMod.card]
    rw [hcard, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [czt3_trace_sum C θ e s (he s).1, (he s).2]
    unfold Qprob
    rw [Complex.normSq_eq_norm_sq, norm_mul]
    have : ‖(2:ℂ) ^ k‖ = 2 ^ k := by simp
    rw [this]
    have h2 : (2:ℝ) ^ k ≠ 0 := by positivity
    field_simp
  have hsum1 := czt3_sumQ C θ
  rw [hF]
  have h1 : 1 - ∑ s, Qprob C θ s (uhat s) = ∑ s, ∑ u ∈ Finset.univ.erase (uhat s), Qprob C θ s u := by
    rw [← hsum1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (uhat s))]; ring
  rw [h1]
  have h2 : ∑ p ∈ Finset.univ.filter (fun p : F2Vec k × F2Vec k => p.1 ≠ p.2), pairOverlap C θ p.1 p.2
      = ∑ s, ∑ u, ∑ v, (if u ≠ v then ‖amp C θ s u‖ * ‖amp C θ s v‖ else 0) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have : ∀ u v : F2Vec k, (if u ≠ v then pairOverlap C θ u v else 0)
        = ∑ s, (if u ≠ v then ‖amp C θ s u‖ * ‖amp C θ s v‖ else 0) := by
      intro u v
      unfold pairOverlap
      split_ifs
      · simp only [norm_mul]
      · simp
    simp only [this]
    rw [Finset.sum_congr rfl (fun u _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
  rw [h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have hQn : ∀ u, Qprob C θ s u = ‖amp C θ s u‖ ^ 2 := fun u => by
    unfold Qprob; rw [Complex.normSq_eq_norm_sq]
  simp_rw [hQn]
  refine czt3_comb (fun u => ‖amp C θ s u‖) (uhat s) (fun u => ?_) (fun u => norm_nonneg _)
  have := hML s u
  rw [hQn, hQn] at this
  by_contra h
  push_neg at h
  nlinarith [norm_nonneg (amp C θ s u), norm_nonneg (amp C θ s (uhat s))]


lemma czt100_amp {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (s : F2Vec mX) (u : F2Vec k) :
    amp C θ s u = ((2:ℂ)^k)⁻¹ * ∑ α : F2Vec k, sgn (α ⬝ᵥ u) * fourier (fPhase C θ α) s := by
  rw [czt3_amp]
  have h1 := czt3_N0 k
  have h2 := czt3_N0 mX
  have h3 : (((Real.sqrt 2 ^ k : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹) ^ 2
      = ((2:ℂ)^k)⁻¹ * ((2:ℂ)^mX)⁻¹ := by
    rw [← h1, ← h2]; ring
  rw [h3, Fintype.sum_prod_type]
  simp only [fourier, fPhase, character, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun y _ => ?_
  ring

lemma czt100_fconv {N : ℕ} (f g : F2Vec N → ℂ) (s : F2Vec N) :
    fourier (conv f g) s = fourier f s * fourier g s := by
  have key : ∀ y : F2Vec N, ∑ x : F2Vec N, character s x * g (x + y)
      = character s y * ∑ z : F2Vec N, character s z * g z := by
    intro y
    have : ∀ x : F2Vec N, character s x * g (x + y)
        = character s y * (character s (x + y) * g (x + y)) := by
      intro x
      rw [czt3_char_add2]
      have sq := czt3_sgn_sq (s ⬝ᵥ y)
      unfold character at *
      linear_combination (-(sgn (s ⬝ᵥ x) * g (x + y))) * sq
    simp_rw [this]
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight y) (fun x => character s (x + y) * g (x + y)) (fun z => character s z * g z) (fun x => rfl)
  have e1 : ∑ x : F2Vec N, character s x * (((2:ℂ)^N)⁻¹ * ∑ y, f y * g (x + y))
      = ((2:ℂ)^N)⁻¹ * ∑ y, f y * ∑ x, character s x * g (x + y) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  unfold fourier conv
  rw [e1]
  simp_rw [key]
  have e2 : ∑ y, f y * (character s y * ∑ z, character s z * g z)
      = (∑ y, character s y * f y) * ∑ z, character s z * g z := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e2]; ring

lemma czt100_fsub {N : ℕ} (f g : F2Vec N → ℂ) (s : F2Vec N) :
    fourier (f - g) s = fourier f s - fourier g s := by
  simp [fourier, mul_sub, Finset.sum_sub_distrib]

lemma czt100_gave {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (μ : F2Vec k) (s : F2Vec mX) :
    fourier (gAve C θ μ) s = ((2:ℂ)^k)⁻¹ * ∑ α : F2Vec k, fourier (gConv C θ α (α + μ)) s := by
  unfold fourier gAve
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun y _ => ?_
  ring

lemma czt100_term {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (u v : F2Vec k)
    (huv : u ≠ v) (s : F2Vec mX) :
    ‖amp C θ s u * amp C θ s v‖ ≤ (((2:ℝ)^k)⁻¹) ^ 2 *
      ∑ μ : F2Vec k, ∑ α : F2Vec k, ‖fourier (gConv C θ α (α + μ) - gAve C θ μ) s‖ := by
  have hD : ∀ α μ : F2Vec k, fourier (gConv C θ α (α + μ) - gAve C θ μ) s
      = fourier (fPhase C θ α) s * fourier (fPhase C θ (α + μ)) s
        - ((2:ℂ)^k)⁻¹ * ∑ β : F2Vec k, fourier (fPhase C θ β) s * fourier (fPhase C θ (β + μ)) s := by
    intro α μ
    rw [czt100_fsub, czt100_gave]
    unfold gConv
    simp only [czt100_fconv]
  have hw : u + v ≠ 0 := fun h => huv ((czt3_add_eq_zero u v).1 h)
  have hzero : ∑ α : F2Vec k, sgn (α ⬝ᵥ (u + v)) = 0 := by
    have := czt3_orth (u + v)
    rw [if_neg hw] at this
    rw [← this]
    refine Finset.sum_congr rfl fun α _ => ?_
    unfold character; rw [dotProduct_comm]
  have hprod : amp C θ s u * amp C θ s v = ((2:ℂ)^k)⁻¹ * ((2:ℂ)^k)⁻¹ *
      ∑ μ : F2Vec k, sgn (μ ⬝ᵥ v) * ∑ α : F2Vec k, sgn (α ⬝ᵥ (u + v)) *
        (fourier (fPhase C θ α) s * fourier (fPhase C θ (α + μ)) s) := by
    rw [czt100_amp, czt100_amp, mul_mul_mul_comm, Finset.sum_mul_sum]
    congr 1
    symm
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Fintype.sum_equiv (Equiv.addLeft α)
      (fun μ => (sgn (α ⬝ᵥ u) * fourier (fPhase C θ α) s) *
        (sgn ((α + μ) ⬝ᵥ v) * fourier (fPhase C θ (α + μ)) s))
      (fun β => (sgn (α ⬝ᵥ u) * fourier (fPhase C θ α) s) *
        (sgn (β ⬝ᵥ v) * fourier (fPhase C θ β) s)) (fun μ => rfl)]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [dotProduct_add, add_dotProduct, czt3_sgn_add, czt3_sgn_add]
    ring
  have hrew : ∀ μ : F2Vec k, ∑ α : F2Vec k, sgn (α ⬝ᵥ (u + v)) *
        (fourier (fPhase C θ α) s * fourier (fPhase C θ (α + μ)) s)
      = ∑ α : F2Vec k, sgn (α ⬝ᵥ (u + v)) * fourier (gConv C θ α (α + μ) - gAve C θ μ) s := by
    intro μ
    simp only [hD, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hzero]
    simp
  rw [hprod]
  simp_rw [hrew]
  rw [norm_mul, norm_mul]
  have hc : ‖((2:ℂ)^k)⁻¹‖ = ((2:ℝ)^k)⁻¹ := by simp
  rw [hc, ← sq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  rw [norm_mul, czt3_sgn_norm, one_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [norm_mul, czt3_sgn_norm, one_mul]

lemma czt100_overlap {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (u v : F2Vec k)
    (huv : u ≠ v) :
    pairOverlap C θ u v ≤ ⨆ p : F2Vec k × F2Vec k, fourierOneNorm (gConv C θ p.1 (p.1 + p.2) - gAve C θ p.2) := by
  set M := ⨆ p : F2Vec k × F2Vec k, fourierOneNorm (gConv C θ p.1 (p.1 + p.2) - gAve C θ p.2) with hMdef
  have hM : ∀ α μ : F2Vec k, fourierOneNorm (gConv C θ α (α + μ) - gAve C θ μ) ≤ M := fun α μ =>
    le_ciSup (f := fun p : F2Vec k × F2Vec k => fourierOneNorm (gConv C θ p.1 (p.1 + p.2) - gAve C θ p.2))
      (Set.finite_range _).bddAbove (α, μ)
  have hcard : (Fintype.card (F2Vec k) : ℝ) = 2 ^ k := by simp [F2Vec, ZMod.card]
  unfold pairOverlap
  calc ∑ s, ‖amp C θ s u * amp C θ s v‖
      ≤ ∑ s : F2Vec mX, (((2:ℝ)^k)⁻¹) ^ 2 *
          ∑ μ : F2Vec k, ∑ α : F2Vec k, ‖fourier (gConv C θ α (α + μ) - gAve C θ μ) s‖ :=
        Finset.sum_le_sum fun s _ => by
          exact czt100_term C θ u v huv s
    _ = (((2:ℝ)^k)⁻¹) ^ 2 *
          ∑ μ : F2Vec k, ∑ α : F2Vec k, fourierOneNorm (gConv C θ α (α + μ) - gAve C θ μ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_comm]
        rfl
    _ ≤ (((2:ℝ)^k)⁻¹) ^ 2 * ∑ μ : F2Vec k, ∑ α : F2Vec k, M := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun α _ => hM α μ
    _ = M := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        have h2 : (2:ℝ)^k ≠ 0 := by positivity
        field_simp


end CoherentZThreshold

theorem solution {n mX mZ k : ℕ} (C : CoherentZThreshold.CSSCode n mX mZ k) (θ : Fin n → ℝ)
    (hθ : ∀ j, |θ j| < Real.pi / 4)
    (uhat : CoherentZThreshold.F2Vec mX → CoherentZThreshold.F2Vec k)
    (e : CoherentZThreshold.F2Vec mX → CoherentZThreshold.F2Vec n)
    (hML : CoherentZThreshold.IsMLDecoder C θ uhat)
    (he : CoherentZThreshold.IsRecoveryFor C uhat e) :
    1 - CoherentZThreshold.entFidelity (CoherentZThreshold.logicalChannel C θ e) ≤
      ((2 ^ k).choose 2 : ℝ) * ⨆ p : CoherentZThreshold.F2Vec k × CoherentZThreshold.F2Vec k,
        CoherentZThreshold.fourierOneNorm (CoherentZThreshold.gConv C θ p.1 (p.1 + p.2) - CoherentZThreshold.gAve C θ p.2) := by
  have h3 := CoherentZThreshold.czt3_main C θ uhat e hML he
  refine h3.trans ?_
  set M := ⨆ p : CoherentZThreshold.F2Vec k × CoherentZThreshold.F2Vec k,
        CoherentZThreshold.fourierOneNorm (CoherentZThreshold.gConv C θ p.1 (p.1 + p.2) - CoherentZThreshold.gAve C θ p.2) with hMdef
  have hfil : Finset.univ.filter (fun p : CoherentZThreshold.F2Vec k × CoherentZThreshold.F2Vec k => p.1 ≠ p.2)
      = (Finset.univ : Finset (CoherentZThreshold.F2Vec k)).offDiag := by
    ext p; simp [Finset.mem_offDiag]
  have hcF : Fintype.card (CoherentZThreshold.F2Vec k) = 2 ^ k := by
    simp [CoherentZThreshold.F2Vec, ZMod.card]
  have hc : (Finset.univ.filter (fun p : CoherentZThreshold.F2Vec k × CoherentZThreshold.F2Vec k => p.1 ≠ p.2)).card
      = 2 * (2 ^ k).choose 2 := by
    rw [hfil, Finset.offDiag_card, Finset.card_univ, hcF, Nat.choose_two_right,
      Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd, Nat.mul_sub_one]
  calc 1 / 2 * ∑ p ∈ Finset.univ.filter (fun p : CoherentZThreshold.F2Vec k × CoherentZThreshold.F2Vec k => p.1 ≠ p.2),
          CoherentZThreshold.pairOverlap C θ p.1 p.2
      ≤ 1 / 2 * ∑ p ∈ Finset.univ.filter (fun p : CoherentZThreshold.F2Vec k × CoherentZThreshold.F2Vec k => p.1 ≠ p.2), M := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (by norm_num)
        exact CoherentZThreshold.czt100_overlap C θ p.1 p.2 (Finset.mem_filter.1 hp).2
    _ = ((2 ^ k).choose 2 : ℝ) * M := by
        rw [Finset.sum_const, hc, nsmul_eq_mul]
        push_cast
        ring
  exact le_rfl
