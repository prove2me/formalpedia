-- Prove2me | solution 1 for CoherentZThreshold.eq_72_75
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:37:17.216377+00:00
-- url     : https://prove2.me/submissions/7a0ba192-72d8-4833-8d60-4aff909b5733

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

open CoherentZThreshold

namespace CZ7

lemma zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

lemma univ_zmod2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

lemma one_ne_zero2 : (1 : ZMod 2) ≠ 0 := by decide

lemma one_add_one2 : (1 : ZMod 2) + 1 = 0 := by decide

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn, one_ne_zero2, one_add_one2]

lemma sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [sgn, one_ne_zero2]

lemma star_sgn (a : ZMod 2) : star (sgn a) = sgn a := by
  rcases zmod2_cases a with rfl | rfl <;> simp [sgn, one_ne_zero2]

lemma sgn_zero : sgn (0 : ZMod 2) = 1 := by simp [sgn]

lemma sgn_dot_add_left {N : ℕ} (a b c : F2Vec N) : sgn ((a + b) ⬝ᵥ c) = sgn (a ⬝ᵥ c) * sgn (b ⬝ᵥ c) := by
  rw [add_dotProduct, sgn_add]

/-- Character sum over `𝔽₂^N`. -/
lemma sum_sgn {N : ℕ} (w : F2Vec N) :
    ∑ y : F2Vec N, sgn (w ⬝ᵥ y) = if w = 0 then (2 : ℂ) ^ N else 0 := by
  have hprod : ∀ y : F2Vec N, sgn (w ⬝ᵥ y) = ∏ j, sgn (w j * y j) := by
    intro y
    unfold dotProduct
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp [sgn]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun j t => sgn (w j * t))]
  split_ifs with hw
  · subst hw
    simp [sgn]
  · obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra h; push_neg at h; exact hw (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    have : w j = 1 := (zmod2_cases (w j)).resolve_left hj
    have hsum : ∑ t : ZMod 2, sgn (w j * t) = sgn (w j * 0) + sgn (w j * 1) := by
      rw [univ_zmod2, Finset.sum_pair (Ne.symm one_ne_zero2)]
    rw [hsum, this]
    simp [sgn, one_ne_zero2]


variable {n mX mZ k : ℕ}

/-- The codeword `α O_X + y H_X`. -/
def cw (C : CSSCode n mX mZ k) (α : F2Vec k) (y : F2Vec mX) : F2Vec n := α ᵥ* C.OX + y ᵥ* C.HX

lemma cw_OZ (C : CSSCode n mX mZ k) (α : F2Vec k) (y : F2Vec mX) : cw C α y ᵥ* C.OZᵀ = α := by
  unfold cw
  rw [add_vecMul, vecMul_vecMul, vecMul_vecMul, C.OX_OZ, vecMul_one]
  have : C.HX * C.OZᵀ = 0 := by
    have h := congrArg Matrix.transpose C.OZ_HX
    rwa [transpose_mul, transpose_transpose, transpose_zero] at h
  rw [this, vecMul_zero, add_zero]

lemma cw_inj (C : CSSCode n mX mZ k) {α α' : F2Vec k} {y y' : F2Vec mX}
    (h : cw C α y = cw C α' y') : α = α' ∧ y = y' := by
  have hα : α = α' := by rw [← cw_OZ C α y, h, cw_OZ]
  refine ⟨hα, ?_⟩
  subst hα
  unfold cw at h
  have h2 : (y - y') ᵥ* C.HX = 0 := by
    rw [sub_vecMul, sub_eq_zero]
    exact add_left_cancel h
  have hli := Fintype.linearIndependent_iff.mp C.HX_indep (y - y') (by
    rw [← h2]
    ext j
    simp [vecMul, dotProduct, Finset.sum_apply, mul_comm])
  funext i
  have := hli i
  rw [Pi.sub_apply, sub_eq_zero] at this
  exact this

noncomputable def cc (k mX : ℕ) : ℂ := ((Real.sqrt 2 ^ k : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹

lemma cc_sq (k mX : ℕ) : cc k mX * cc k mX = ((2 : ℂ) ^ (k + mX))⁻¹ := by
  unfold cc
  have h2 : ∀ m : ℕ, ((Real.sqrt 2 ^ m : ℝ) : ℂ) * ((Real.sqrt 2 ^ m : ℝ) : ℂ) = (2 : ℂ) ^ m := by
    intro m
    rw [← Complex.ofReal_mul, ← mul_pow, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have : ((Real.sqrt 2 ^ k : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹ *
      (((Real.sqrt 2 ^ k : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹) =
      (((Real.sqrt 2 ^ k : ℝ) : ℂ) * ((Real.sqrt 2 ^ k : ℝ) : ℂ))⁻¹ *
        (((Real.sqrt 2 ^ mX : ℝ) : ℂ) * ((Real.sqrt 2 ^ mX : ℝ) : ℂ))⁻¹ := by
    rw [mul_inv, mul_inv]; ring
  rw [this, h2, h2, pow_add, mul_inv]

lemma star_cc (k mX : ℕ) : star (cc k mX) = cc k mX := by
  unfold cc
  simp [Complex.conj_ofReal]

lemma ketSX_apply (C : CSSCode n mX mZ k) (s : F2Vec mX) (u : F2Vec k) (b : F2Vec n) :
    ketSX C s u b = cc k mX * ∑ α, ∑ y, if b = cw C α y then sgn (α ⬝ᵥ u + s ⬝ᵥ y) else 0 := by
  unfold ketSX ketSZ cc ket
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [sgn_add]
  have hps : (Pi.single (M := fun _ : F2Vec n => ℂ) (α ᵥ* C.OX + y ᵥ* C.HX) 1) b =
      if b = cw C α y then 1 else 0 := by
    rw [Pi.single_apply]; rfl
  rw [hps]
  split_ifs <;> ring

lemma ketSX_cw (C : CSSCode n mX mZ k) (α : F2Vec k) (y : F2Vec mX) :
    ketSX C 0 0 (cw C α y) = cc k mX := by
  rw [ketSX_apply]
  rw [Finset.sum_eq_single α, Finset.sum_eq_single y]
  · simp [sgn]
  · intro y' _ hy'
    rw [if_neg]
    intro h; exact hy' (cw_inj C h).2.symm
  · simp
  · intro α' _ hα'
    refine Finset.sum_eq_zero (fun y' _ => ?_)
    rw [if_neg]
    intro h; exact hα' (cw_inj C h).1.symm
  · simp

/-- Eq. (89): the amplitudes in terms of the phases `f_α(y)`. -/
lemma amp_eq (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (s : F2Vec mX) (u : F2Vec k) :
    amp C θ s u = ((2 : ℂ) ^ (k + mX))⁻¹ *
      ∑ α, ∑ y, sgn (α ⬝ᵥ u + s ⬝ᵥ y) * fPhase C θ α y := by
  unfold amp
  simp only [dotProduct, Pi.star_apply, Utheta, mulVec_diagonal]
  simp_rw [ketSX_apply C s u]
  simp only [star_mul', star_cc, star_sum, apply_ite star, star_sgn, star_zero]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_eq_single (cw C α y)]
  · rw [if_pos rfl, ketSX_cw, ← cc_sq]
    unfold fPhase Utheta
    simp only [diagonal_apply_eq]
    unfold cw
    simp only [dotProduct]
    ring
  · intro b _ hb
    rw [if_neg hb]; ring
  · simp


lemma two_eq_zero2 : (2 : ZMod 2) = 0 := by decide

lemma add_self2 {N : ℕ} (a : F2Vec N) : a + a = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases zmod2_cases (a i) with h | h <;> rw [h]
  · simp
  · exact one_add_one2

lemma add_eq_zero_iff2 {N : ℕ} (u v : F2Vec N) : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    have := congrArg (· + v) h
    simpa [add_assoc, add_self2] using this
  · rintro rfl; exact add_self2 u

lemma ketSX_cw_gen (C : CSSCode n mX mZ k) (s : F2Vec mX) (p : F2Vec k) (α : F2Vec k)
    (y : F2Vec mX) : ketSX C s p (cw C α y) = cc k mX * sgn (α ⬝ᵥ p + s ⬝ᵥ y) := by
  rw [ketSX_apply]
  congr 1
  rw [Finset.sum_eq_single α, Finset.sum_eq_single y]
  · simp
  · intro y' _ hy'
    rw [if_neg]
    intro h; exact hy' (cw_inj C h).2.symm
  · simp
  · intro α' _ hα'
    refine Finset.sum_eq_zero (fun y' _ => ?_)
    rw [if_neg]
    intro h; exact hα' (cw_inj C h).1.symm
  · simp

lemma ketSX_off (C : CSSCode n mX mZ k) (s : F2Vec mX) (p : F2Vec k) (b : F2Vec n)
    (hb : ∀ α y, b ≠ cw C α y) : ketSX C s p b = 0 := by
  rw [ketSX_apply]
  simp [hb]

lemma sum_C (C : CSSCode n mX mZ k) (F : F2Vec n → ℂ) (hF : ∀ b, (∀ α y, b ≠ cw C α y) → F b = 0) :
    ∑ b, F b = ∑ α, ∑ y, F (cw C α y) := by
  classical
  have himg : ∑ b, F b = ∑ b ∈ (Finset.univ : Finset (F2Vec k × F2Vec mX)).image
      (fun p => cw C p.1 p.2), F b := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro b _ hb
    apply hF
    intro α y hby
    apply hb
    rw [Finset.mem_image]
    exact ⟨(α, y), Finset.mem_univ _, hby.symm⟩
  rw [himg, Finset.sum_image (fun p _ q _ h => Prod.ext (cw_inj C h).1 (cw_inj C h).2),
    Fintype.sum_prod_type]

lemma inner_X (C : CSSCode n mX mZ k) (s s' : F2Vec mX) (q p : F2Vec k) :
    star (ketSX C s q) ⬝ᵥ ketSX C s' p = if s = s' ∧ q = p then 1 else 0 := by
  unfold dotProduct
  rw [sum_C C _ (fun b hb => by simp [ketSX_off C _ _ b hb])]
  simp only [Pi.star_apply, ketSX_cw_gen, star_mul', star_cc, star_sgn]
  have e : ∀ α y, cc k mX * sgn (α ⬝ᵥ q + s ⬝ᵥ y) * (cc k mX * sgn (α ⬝ᵥ p + s' ⬝ᵥ y)) =
      (cc k mX * cc k mX) * (sgn ((q + p) ⬝ᵥ α) * sgn ((s + s') ⬝ᵥ y)) := by
    intro α y
    have h1 : sgn (α ⬝ᵥ q + s ⬝ᵥ y) * sgn (α ⬝ᵥ p + s' ⬝ᵥ y) =
        sgn ((q + p) ⬝ᵥ α) * sgn ((s + s') ⬝ᵥ y) := by
      rw [← sgn_add, ← sgn_add]
      congr 1
      simp only [add_dotProduct, dotProduct_comm q, dotProduct_comm p]
      ring
    rw [show cc k mX * sgn (α ⬝ᵥ q + s ⬝ᵥ y) * (cc k mX * sgn (α ⬝ᵥ p + s' ⬝ᵥ y)) =
      (cc k mX * cc k mX) * (sgn (α ⬝ᵥ q + s ⬝ᵥ y) * sgn (α ⬝ᵥ p + s' ⬝ᵥ y)) by ring, h1]
  simp_rw [e]
  have hfac : ∑ α : F2Vec k, ∑ y : F2Vec mX, cc k mX * cc k mX *
      (sgn ((q + p) ⬝ᵥ α) * sgn ((s + s') ⬝ᵥ y)) = cc k mX * cc k mX *
      ((∑ α : F2Vec k, sgn ((q + p) ⬝ᵥ α)) * ∑ y : F2Vec mX, sgn ((s + s') ⬝ᵥ y)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [Finset.mul_sum]
  rw [hfac, sum_sgn, sum_sgn, cc_sq]
  simp only [add_eq_zero_iff2]
  split_ifs with h1 h2 h3 <;> simp_all
  rw [pow_add]; field_simp


lemma dot_eq_sum (v w : F2Vec n → ℂ) : v ⬝ᵥ w = ∑ b, v b * w b := rfl

lemma inner_U (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (s : F2Vec mX) (q p : F2Vec k) :
    star (ketSX C s q) ⬝ᵥ (Utheta θ *ᵥ ketSX C 0 p) = amp C θ s (q + p) := by
  rw [amp_eq, dot_eq_sum]
  rw [sum_C C _ (fun b hb => by simp [ketSX_off C _ _ b hb])]
  simp only [Pi.star_apply, ketSX_cw_gen, star_mul', star_cc, star_sgn]
  rw [← cc_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have h1 : sgn (α ⬝ᵥ q + s ⬝ᵥ y) * sgn (α ⬝ᵥ p + (0 : F2Vec mX) ⬝ᵥ y) =
      sgn (α ⬝ᵥ (q + p) + s ⬝ᵥ y) := by
    rw [← sgn_add]
    congr 1
    simp only [dotProduct_add, zero_dotProduct]
    ring
  rw [← h1]
  have hU : (Utheta θ *ᵥ ketSX C 0 p) (cw C α y) = fPhase C θ α y * ketSX C 0 p (cw C α y) := by
    unfold Utheta fPhase cw
    rw [mulVec_diagonal]
    simp only [Utheta, diagonal_apply_eq]
  rw [hU, ketSX_cw_gen]
  ring

lemma Zop_X (C : CSSCode n mX mZ k) (e : F2Vec n) (s : F2Vec mX) (f q : F2Vec k)
    (hs : C.HX *ᵥ e = s) (hf : C.OX *ᵥ e = f) :
    Zop e *ᵥ ketSX C s q = ketSX C 0 (q + f) := by
  funext b
  unfold Zop
  rw [mulVec_diagonal, ketSX_apply, ketSX_apply, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  by_cases hb : b = cw C α y
  · rw [if_pos hb, if_pos hb, hb]
    have he : e ⬝ᵥ cw C α y = α ⬝ᵥ f + s ⬝ᵥ y := by
      unfold cw
      rw [dotProduct_add, dotProduct_comm e, dotProduct_comm e, ← dotProduct_mulVec,
        ← dotProduct_mulVec, hf, hs, dotProduct_comm y]
    rw [he, ← sgn_add]
    congr 1
    simp only [dotProduct_add, zero_dotProduct]
    linear_combination (s ⬝ᵥ y) * two_eq_zero2
  · rw [if_neg hb, if_neg hb, mul_zero]

lemma Zbar_X (C : CSSCode n mX mZ k) (w p : F2Vec k) :
    Zbar C w *ᵥ ketSX C 0 p = ketSX C 0 (p + w) := by
  funext b
  unfold Zbar Zop
  rw [mulVec_diagonal, ketSX_apply, ketSX_apply, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  by_cases hb : b = cw C α y
  · rw [if_pos hb, if_pos hb, hb]
    have he : (w ᵥ* C.OZ) ⬝ᵥ cw C α y = α ⬝ᵥ w := by
      rw [← dotProduct_mulVec, ← vecMul_transpose, cw_OZ, dotProduct_comm]
    rw [he, ← sgn_add]
    congr 1
    simp only [dotProduct_add, zero_dotProduct]
    ring
  · rw [if_neg hb, if_neg hb, mul_zero]


noncomputable def cm (mX : ℕ) : ℂ := ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹

lemma star_cm (mX : ℕ) : star (cm mX) = cm mX := by
  unfold cm; simp [Complex.conj_ofReal]

lemma cm_sq (k mX : ℕ) : cm mX * cm mX = cc k mX * cc k mX * (2 : ℂ) ^ k := by
  unfold cm cc
  have h2 : ((Real.sqrt 2 ^ k : ℝ) : ℂ) * ((Real.sqrt 2 ^ k : ℝ) : ℂ) = (2 : ℂ) ^ k := by
    rw [← Complex.ofReal_mul, ← mul_pow, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have hne : ((Real.sqrt 2 ^ k : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 ^ k := by positivity
    exact_mod_cast this.ne'
  rw [← h2]
  field_simp

lemma ketSZ_apply (C : CSSCode n mX mZ k) (s : F2Vec mX) (α : F2Vec k) (b : F2Vec n) :
    ketSZ C s α b = cm mX * ∑ y, if b = cw C α y then sgn (s ⬝ᵥ y) else 0 := by
  unfold ketSZ cm ket
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hps : (Pi.single (M := fun _ : F2Vec n => ℂ) (α ᵥ* C.OX + y ᵥ* C.HX) 1) b =
      if b = cw C α y then 1 else 0 := by
    rw [Pi.single_apply]; rfl
  rw [hps]
  split_ifs <;> ring

lemma ketSZ_cw (C : CSSCode n mX mZ k) (s : F2Vec mX) (α' α : F2Vec k) (y : F2Vec mX) :
    ketSZ C s α' (cw C α y) = if α' = α then cm mX * sgn (s ⬝ᵥ y) else 0 := by
  rw [ketSZ_apply]
  split_ifs with h
  · subst h
    congr 1
    rw [Finset.sum_eq_single y]
    · simp
    · intro y' _ hy'
      rw [if_neg]
      intro h; exact hy' (cw_inj C h).2.symm
    · simp
  · rw [Finset.sum_eq_zero, mul_zero]
 
    intro y' _
    rw [if_neg]
    intro hc; exact h (cw_inj C hc).1.symm

lemma ketSZ_off (C : CSSCode n mX mZ k) (s : F2Vec mX) (α : F2Vec k) (b : F2Vec n)
    (hb : ∀ α y, b ≠ cw C α y) : ketSZ C s α b = 0 := by
  rw [ketSZ_apply]
  simp [hb]

lemma projS_X (C : CSSCode n mX mZ k) (s : F2Vec mX) :
    projS C s = ∑ q, vecMulVec (ketSX C s q) (star (ketSX C s q)) := by
  ext b b'
  unfold projS
  simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
  by_cases hb : ∀ α y, b ≠ cw C α y
  · simp [ketSZ_off C _ _ b hb, ketSX_off C _ _ b hb]
  by_cases hb' : ∀ α y, b' ≠ cw C α y
  · simp [ketSZ_off C _ _ b' hb', ketSX_off C _ _ b' hb']
  push_neg at hb hb'
  obtain ⟨α1, y1, rfl⟩ := hb
  obtain ⟨α2, y2, rfl⟩ := hb'
  simp only [ketSZ_cw, ketSX_cw_gen, star_mul', star_cc, star_sgn]
  have hR : ∀ q : F2Vec k, cc k mX * sgn (α1 ⬝ᵥ q + s ⬝ᵥ y1) * (cc k mX * sgn (α2 ⬝ᵥ q + s ⬝ᵥ y2)) =
      cc k mX * cc k mX * (sgn (s ⬝ᵥ y1) * sgn (s ⬝ᵥ y2)) * sgn ((α1 + α2) ⬝ᵥ q) := by
    intro q
    rw [add_dotProduct, sgn_add, sgn_add, sgn_add]
    ring
  simp_rw [hR]
  rw [← Finset.mul_sum, sum_sgn]
  by_cases h12 : α1 = α2
  · subst h12
    rw [if_pos (add_self2 α1), Finset.sum_eq_single α1]
    · rw [if_pos rfl, if_pos rfl, star_mul', star_cm, star_sgn]
      rw [show cm mX * sgn (s ⬝ᵥ y1) * (cm mX * sgn (s ⬝ᵥ y2)) =
        (cm mX * cm mX) * (sgn (s ⬝ᵥ y1) * sgn (s ⬝ᵥ y2)) by ring, cm_sq]
      ring
    · intro α _ hα; simp [hα]
    · simp
  · rw [if_neg (fun h => h12 ((add_eq_zero_iff2 α1 α2).mp h)), mul_zero]
    refine Finset.sum_eq_zero (fun α _ => ?_)
    by_cases h1 : α = α1
    · subst h1; simp [h12]
    · simp [h1]


lemma vmv_mulVec (a v : F2Vec n → ℂ) : vecMulVec a (star a) *ᵥ v = (star a ⬝ᵥ v) • a := by
  funext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

lemma mul_vmv (M : Matrix (F2Vec n) (F2Vec n) ℂ) (a b : F2Vec n → ℂ) :
    M * vecMulVec a b = vecMulVec (M *ᵥ a) b := by
  ext i j
  simp only [mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring

lemma sum_mulVec' (M : F2Vec k → Matrix (F2Vec n) (F2Vec n) ℂ) (v : F2Vec n → ℂ) :
    (∑ q, M q) *ᵥ v = ∑ q, M q *ᵥ v := by
  funext i
  simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma projQ_ket (C : CSSCode n mX mZ k) (p : F2Vec k) : projQ C *ᵥ ketSX C 0 p = ketSX C 0 p := by
  unfold projQ
  rw [projS_X, sum_mulVec']
  simp only [vmv_mulVec, inner_X]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq; simp [hq]
  · simp

lemma projS_U (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (s : F2Vec mX) (p : F2Vec k) :
    projS C s *ᵥ (Utheta θ *ᵥ ketSX C 0 p) = ∑ q, amp C θ s (q + p) • ketSX C s q := by
  rw [projS_X, sum_mulVec']
  simp only [vmv_mulVec, inner_U]

lemma part2a (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (f : F2Vec mX → F2Vec k)
    (e : F2Vec mX → F2Vec n) (he : IsRecoveryFor C f e) (s : F2Vec mX) (p : F2Vec k) :
    krausOp C θ e s *ᵥ ketSX C 0 p = ∑ u : F2Vec k, amp C θ s u • ketSX C 0 (p + u + f s) := by
  unfold krausOp
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, projQ_ket, projS_U, mulVec_sum]
  simp only [mulVec_smul, Zop_X C (e s) s (f s) _ (he s).1 (he s).2]
  rw [← Equiv.sum_comp (Equiv.addRight p)]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  simp only [Equiv.coe_addRight]
  rw [add_assoc u p p, add_self2, add_zero, add_comm u p]

lemma part2b (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (f : F2Vec mX → F2Vec k)
    (s : F2Vec mX) (p : F2Vec k) :
    ∑ u : F2Vec k, amp C θ s u • ketSX C 0 (p + u + f s) =
      (∑ u : F2Vec k, amp C θ s u • Zbar C (f s + u)) *ᵥ ketSX C 0 p := by
  rw [sum_mulVec']
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [smul_mulVec, Zbar_X]
  congr 2
  abel


lemma projQ_idem (C : CSSCode n mX mZ k) : projQ C * projQ C = projQ C := by
  have h := projS_X C 0
  calc projQ C * projQ C
      = projQ C * ∑ q, vecMulVec (ketSX C 0 q) (star (ketSX C 0 q)) := by rw [← h]; rfl
    _ = ∑ q, vecMulVec (ketSX C 0 q) (star (ketSX C 0 q)) := by
        rw [Finset.mul_sum]; simp_rw [mul_vmv, projQ_ket]
    _ = projQ C := h.symm

lemma part3 (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (f : F2Vec mX → F2Vec k)
    (e : F2Vec mX → F2Vec n) (he : IsRecoveryFor C f e) (s : F2Vec mX) :
    krausOp C θ e s = (∑ u : F2Vec k, amp C θ s u • Zbar C (f s + u)) * projQ C := by
  have hKP : krausOp C θ e s * projQ C = krausOp C θ e s := by
    unfold krausOp
    rw [mul_assoc (Zop (e s) * projS C s * Utheta θ), projQ_idem]
  have h := projS_X C 0
  calc krausOp C θ e s = krausOp C θ e s * projQ C := hKP.symm
    _ = krausOp C θ e s * ∑ q, vecMulVec (ketSX C 0 q) (star (ketSX C 0 q)) := by
        rw [← h]; rfl
    _ = ∑ q, vecMulVec (krausOp C θ e s *ᵥ ketSX C 0 q) (star (ketSX C 0 q)) := by
        rw [Finset.mul_sum]; simp_rw [mul_vmv]
    _ = ∑ q, vecMulVec ((∑ u : F2Vec k, amp C θ s u • Zbar C (f s + u)) *ᵥ ketSX C 0 q)
          (star (ketSX C 0 q)) := by
        simp_rw [part2a C θ f e he, part2b]
    _ = (∑ u : F2Vec k, amp C θ s u • Zbar C (f s + u)) *
          ∑ q, vecMulVec (ketSX C 0 q) (star (ketSX C 0 q)) := by
        rw [Finset.mul_sum]; simp_rw [mul_vmv]
    _ = _ := by rw [← h]; rfl

lemma tr_vmv (a b : F2Vec n → ℂ) : trace (vecMulVec a b) = a ⬝ᵥ b := by
  simp [trace, vecMulVec, dotProduct]

lemma part4 (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (f : F2Vec mX → F2Vec k)
    (e : F2Vec mX → F2Vec n) (he : IsRecoveryFor C f e) (s : F2Vec mX) :
    (krausOp C θ e s).trace = (2 : ℂ) ^ k * amp C θ s (f s) := by
  rw [part3 C θ f e he, projQ, projS_X, Finset.mul_sum, trace_sum]
  simp_rw [mul_vmv, tr_vmv, ← part2b]
  have hq : ∀ q : F2Vec k, (∑ u : F2Vec k, amp C θ s u • ketSX C 0 (q + u + f s)) ⬝ᵥ
      star (ketSX C 0 q) = amp C θ s (f s) := by
    intro q
    rw [dotProduct_comm, dotProduct_sum]
    simp only [dotProduct_smul, inner_X, smul_eq_mul, true_and]
    rw [Finset.sum_eq_single (f s)]
    · rw [if_pos (by rw [add_assoc, add_self2, add_zero]), mul_one]
    · intro u _ hu
      rw [if_neg, mul_zero]
      intro h
      apply hu
      have : u + f s = 0 := by
        have h2 : q + q = q + (q + u + f s) := by rw [← h]
        rw [add_self2] at h2
        have h3 : q + (q + u + f s) = u + f s := by
          rw [add_assoc q u, ← add_assoc, add_self2, zero_add]
        rw [h3] at h2
        exact h2.symm
      exact (add_eq_zero_iff2 u (f s)).mp this
    · simp
  simp_rw [hq]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast; ring


lemma sgn_real (t : ZMod 2) : sgn t = (((if t = 0 then 1 else -1 : ℝ)) : ℂ) := by
  unfold sgn; split_ifs <;> simp

lemma fPhase_norm (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (α : F2Vec k) (y : F2Vec mX) :
    star (fPhase C θ α y) * fPhase C θ α y = 1 := by
  unfold fPhase Utheta
  rw [diagonal_apply_eq, star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one (fun j _ => ?_)
  rw [sgn_real]
  set r : ℝ := if (α ᵥ* C.OX + y ᵥ* C.HX) j = 0 then 1 else -1
  have hz : Complex.I * ((θ j : ℝ) : ℂ) * ((r : ℝ) : ℂ) = ((θ j * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hz]
  have h1 : ‖Complex.exp (((θ j * r : ℝ) : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h2 := Complex.conj_mul' (Complex.exp (((θ j * r : ℝ) : ℂ) * Complex.I))
  rw [h1] at h2
  simpa using h2

noncomputable def c0 (k mX : ℕ) : ℂ := ((2 : ℂ) ^ (k + mX))⁻¹

lemma star_c0 (k mX : ℕ) : star (c0 k mX) = c0 k mX := by
  unfold c0; simp

lemma amp_pair (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (s : F2Vec mX) (u : F2Vec k) :
    amp C θ s u = c0 k mX * ∑ π : F2Vec k × F2Vec mX,
      sgn (π.1 ⬝ᵥ u + s ⬝ᵥ π.2) * fPhase C θ π.1 π.2 := by
  rw [amp_eq, Fintype.sum_prod_type]; rfl

lemma char_sum (α β : F2Vec k) (y z : F2Vec mX) (w : F2Vec k) :
    ∑ σ : F2Vec mX × F2Vec k, sgn (α ⬝ᵥ σ.2 + σ.1 ⬝ᵥ y) * sgn (β ⬝ᵥ (σ.2 + w) + σ.1 ⬝ᵥ z) =
      if α = β ∧ y = z then sgn (β ⬝ᵥ w) * (2 : ℂ) ^ (k + mX) else 0 := by
  have e : ∀ σ : F2Vec mX × F2Vec k, sgn (α ⬝ᵥ σ.2 + σ.1 ⬝ᵥ y) * sgn (β ⬝ᵥ (σ.2 + w) + σ.1 ⬝ᵥ z) =
      sgn (β ⬝ᵥ w) * (sgn ((y + z) ⬝ᵥ σ.1) * sgn ((α + β) ⬝ᵥ σ.2)) := by
    intro σ
    rw [← sgn_add, ← sgn_add, ← sgn_add]
    congr 1
    rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm y, dotProduct_comm z]
    ring
  simp_rw [e]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_sgn, sum_sgn]
  simp only [add_eq_zero_iff2]
  by_cases hα : α = β <;> by_cases hy : y = z
  · subst hα; subst hy; simp only [and_self, if_true, pow_add]; ring
  · simp [hy]
  · simp [hα]
  · simp [hα]

lemma key_sum (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (w : F2Vec k) :
    ∑ s : F2Vec mX, ∑ u : F2Vec k, star (amp C θ s u) * amp C θ s (u + w) =
      if w = 0 then 1 else 0 := by
  simp_rw [amp_pair]
  simp only [star_mul', star_c0, star_sum, star_sgn]
  have e1 : ∀ s u, c0 k mX * (∑ π : F2Vec k × F2Vec mX, sgn (π.1 ⬝ᵥ u + s ⬝ᵥ π.2) *
      star (fPhase C θ π.1 π.2)) * (c0 k mX * ∑ π' : F2Vec k × F2Vec mX,
        sgn (π'.1 ⬝ᵥ (u + w) + s ⬝ᵥ π'.2) * fPhase C θ π'.1 π'.2) =
      c0 k mX * c0 k mX * ∑ π : F2Vec k × F2Vec mX, ∑ π' : F2Vec k × F2Vec mX,
        (star (fPhase C θ π.1 π.2) * fPhase C θ π'.1 π'.2) *
          (sgn (π.1 ⬝ᵥ u + s ⬝ᵥ π.2) * sgn (π'.1 ⬝ᵥ (u + w) + s ⬝ᵥ π'.2)) := by
    intro s u
    rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun π _ => Finset.sum_congr rfl (fun π' _ => ?_))
    ring
  simp_rw [e1, ← Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (f := fun s u => ∑ π : F2Vec k × F2Vec mX,
    ∑ π' : F2Vec k × F2Vec mX, (star (fPhase C θ π.1 π.2) * fPhase C θ π'.1 π'.2) *
      (sgn (π.1 ⬝ᵥ u + s ⬝ᵥ π.2) * sgn (π'.1 ⬝ᵥ (u + w) + s ⬝ᵥ π'.2)))]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun π _ => Finset.sum_comm)]
  simp_rw [← Finset.mul_sum]
  simp only [char_sum]
  have hin : ∀ x : F2Vec k × F2Vec mX, ∑ x_1 : F2Vec k × F2Vec mX,
      star (fPhase C θ x.1 x.2) * fPhase C θ x_1.1 x_1.2 *
        (if x.1 = x_1.1 ∧ x.2 = x_1.2 then sgn (x_1.1 ⬝ᵥ w) * 2 ^ (k + mX) else 0) =
      sgn (x.1 ⬝ᵥ w) * 2 ^ (k + mX) := by
    intro x
    rw [Finset.sum_eq_single x]
    · rw [if_pos ⟨rfl, rfl⟩, fPhase_norm, one_mul]
    · intro x1 _ hx1
      rw [if_neg, mul_zero]
      rintro ⟨h1, h2⟩
      exact hx1 (Prod.ext h1 h2).symm
    · simp
  simp_rw [hin]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : ((Fintype.card (F2Vec mX) : ℕ) : ℂ) = (2 : ℂ) ^ mX := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; ring
  rw [hcard]
  have hs : ∑ α : F2Vec k, (2 : ℂ) ^ mX * (sgn (α ⬝ᵥ w) * 2 ^ (k + mX)) =
      (2 : ℂ) ^ mX * 2 ^ (k + mX) * ∑ α : F2Vec k, sgn (w ⬝ᵥ α) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [dotProduct_comm]; ring
  rw [hs, sum_sgn]
  unfold c0
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  split_ifs
  · rw [pow_add]; field_simp
  · simp


lemma sum_mulVec'' {ι : Type} [Fintype ι] (M : ι → Matrix (F2Vec n) (F2Vec n) ℂ)
    (v : F2Vec n → ℂ) : (∑ q, M q) *ᵥ v = ∑ q, M q *ᵥ v := by
  funext i
  simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma vmv_herm (a : F2Vec n → ℂ) : (vecMulVec a (star a))ᴴ = vecMulVec a (star a) := by
  ext i j
  simp [vecMulVec, conjTranspose_apply, mul_comm]

lemma projQ_herm (C : CSSCode n mX mZ k) : (projQ C)ᴴ = projQ C := by
  unfold projQ
  rw [projS_X, conjTranspose_sum]
  simp_rw [vmv_herm]

lemma sandwich (C : CSSCode n mX mZ k) (N : Matrix (F2Vec n) (F2Vec n) ℂ) :
    projQ C * N * projQ C = ∑ p', ∑ p, (star (ketSX C 0 p') ⬝ᵥ (N *ᵥ ketSX C 0 p)) •
      vecMulVec (ketSX C 0 p') (star (ketSX C 0 p)) := by
  unfold projQ
  rw [projS_X, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p' _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [mul_vmv, ← mulVec_mulVec, vmv_mulVec, smul_vecMulVec]

lemma adj_dot (M : Matrix (F2Vec n) (F2Vec n) ℂ) (a w : F2Vec n → ℂ) :
    star a ⬝ᵥ (Mᴴ *ᵥ w) = star (M *ᵥ a) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec]

lemma inner_M (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (f : F2Vec mX → F2Vec k)
    (s : F2Vec mX) (p' p : F2Vec k) :
    star ((∑ u : F2Vec k, amp C θ s u • Zbar C (f s + u)) *ᵥ ketSX C 0 p') ⬝ᵥ
      ((∑ u : F2Vec k, amp C θ s u • Zbar C (f s + u)) *ᵥ ketSX C 0 p) =
      ∑ u, star (amp C θ s u) * amp C θ s (u + (p' + p)) := by
  rw [← part2b, ← part2b, star_sum, sum_dotProduct]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [star_smul, smul_dotProduct, dotProduct_sum]
  simp only [dotProduct_smul, inner_X, true_and, smul_eq_mul]
  rw [Finset.sum_eq_single (u + (p' + p))]
  · rw [if_pos]
    · simp
    · have : p + (u + (p' + p)) + f s = p' + u + f s + (p + p) := by abel
      rw [this, add_self2, add_zero]
  · intro v _ hv
    rw [if_neg]
    · simp
    intro h
    apply hv
    have h5 : p' + u + f s + (p + f s) = u + (p' + p) := by
      have : p' + u + f s + (p + f s) = (u + (p' + p)) + (f s + f s) := by abel
      rw [this, add_self2, add_zero]
    have h6 : p + v + f s + (p + f s) = v := by
      have : p + v + f s + (p + f s) = v + (p + p) + (f s + f s) := by abel
      rw [this, add_self2, add_self2, add_zero, add_zero]
    rw [h, h6] at h5
    exact h5
  · simp


lemma part1 (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (f : F2Vec mX → F2Vec k)
    (e : F2Vec mX → F2Vec n) (he : IsRecoveryFor C f e) :
    ∑ s : F2Vec mX, (krausOp C θ e s)ᴴ * krausOp C θ e s = projQ C := by
  set M : F2Vec mX → Matrix (F2Vec n) (F2Vec n) ℂ :=
    fun s => ∑ u : F2Vec k, amp C θ s u • Zbar C (f s + u) with hM
  have hK : ∀ s, (krausOp C θ e s)ᴴ * krausOp C θ e s = projQ C * ((M s)ᴴ * M s) * projQ C := by
    intro s
    rw [part3 C θ f e he s, conjTranspose_mul, projQ_herm]
    simp only [hM, Matrix.mul_assoc]
  simp_rw [hK]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sandwich]
  have hel : ∀ p' p : F2Vec k, star (ketSX C 0 p') ⬝ᵥ ((∑ s, (M s)ᴴ * M s) *ᵥ ketSX C 0 p) =
      if p' = p then 1 else 0 := by
    intro p' p
    rw [sum_mulVec'', dotProduct_sum]
    simp_rw [← mulVec_mulVec, adj_dot, hM, inner_M]
    rw [key_sum]
    simp only [add_eq_zero_iff2]
  simp_rw [hel]
  unfold projQ
  rw [projS_X]
  refine Finset.sum_congr rfl (fun p' _ => ?_)
  rw [Finset.sum_eq_single p']
  · simp
  · intro p _ hp
    rw [if_neg (Ne.symm hp), zero_smul]
  · simp

end CZ7

/-- **Eqs. (72)–(75)** (p. 8). For every decision rule `f` and every admissible choice `e` of
recovery vectors, the Kraus operators `K_s = Z(e(s)) Π_s U_θ Π_Q` satisfy
(72) `Σ_s K_s† K_s = Π_Q`;
(73) `K_s |p̄⟩_X = Σ_u A_{s,u} |p + u + f(s)⟩_X = Σ_u A_{s,u} Z̄(f(s) + u) |p̄⟩_X`;
(74) `K_s = (Σ_u A_{s,u} Z̄(f(s) + u)) Π_Q`;
(75) `Tr K_s = 2^k A_{s,f(s)}`. -/
theorem solution {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4)
    (f : F2Vec mX → F2Vec k) (e : F2Vec mX → F2Vec n) (he : IsRecoveryFor C f e) :
    (∑ s : F2Vec mX, (krausOp C θ e s)ᴴ * krausOp C θ e s = projQ C) ∧
    (∀ s p, krausOp C θ e s *ᵥ ketSX C 0 p = ∑ u : F2Vec k, amp C θ s u • ketSX C 0 (p + u + f s) ∧
      ∑ u : F2Vec k, amp C θ s u • ketSX C 0 (p + u + f s) =
        (∑ u : F2Vec k, amp C θ s u • Zbar C (f s + u)) *ᵥ ketSX C 0 p) ∧
    (∀ s, krausOp C θ e s = (∑ u : F2Vec k, amp C θ s u • Zbar C (f s + u)) * projQ C) ∧
    (∀ s, (krausOp C θ e s).trace = (2 : ℂ) ^ k * amp C θ s (f s)) :=
  ⟨CZ7.part1 C θ f e he, fun s p => ⟨CZ7.part2a C θ f e he s p, CZ7.part2b C θ f s p⟩,
    fun s => CZ7.part3 C θ f e he s, fun s => CZ7.part4 C θ f e he s⟩
