-- Prove2me | solution 1 for CoherentZThreshold.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:54:28.357486+00:00
-- url     : https://prove2.me/submissions/08330335-4835-4a18-ac21-f84f2ddfcf6a

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

open CoherentZThreshold

namespace CZ4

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

/-- The product of two amplitudes as a double phase sum. -/
lemma gsum_eq (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (s : F2Vec mX) (u v : F2Vec k) :
    ∑ α, ∑ μ, ∑ x, sgn (α ⬝ᵥ (u + v) + μ ⬝ᵥ v + s ⬝ᵥ x) * gConv C θ α (α + μ) x =
      ((2 : ℂ) ^ mX)⁻¹ * ((∑ α, ∑ y, sgn (α ⬝ᵥ u + s ⬝ᵥ y) * fPhase C θ α y) *
        (∑ β, ∑ y', sgn (β ⬝ᵥ v + s ⬝ᵥ y') * fPhase C θ β y')) := by
  set B := ∑ β, ∑ y', sgn (β ⬝ᵥ v + s ⬝ᵥ y') * fPhase C θ β y' with hB
  have hkey : ∀ α y, ∑ μ, ∑ x, sgn (α ⬝ᵥ (u + v) + μ ⬝ᵥ v + s ⬝ᵥ x) *
      (fPhase C θ α y * fPhase C θ (α + μ) (x + y)) =
      sgn (α ⬝ᵥ u + s ⬝ᵥ y) * fPhase C θ α y * B := by
    intro α y
    rw [← Equiv.sum_comp (Equiv.addLeft α), hB, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    rw [← Equiv.sum_comp (Equiv.addRight y), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y' _ => ?_)
    simp only [Equiv.coe_addLeft, Equiv.coe_addRight]
    have hβ : α + (α + β) = β := by rw [← add_assoc, add_self2, zero_add]
    have hy : y' + y + y = y' := by rw [add_assoc, add_self2, add_zero]
    rw [hβ, hy]
    have hexp : α ⬝ᵥ (u + v) + (α + β) ⬝ᵥ v + s ⬝ᵥ (y' + y) =
        (α ⬝ᵥ u + s ⬝ᵥ y) + (β ⬝ᵥ v + s ⬝ᵥ y') := by
      simp only [dotProduct_add, add_dotProduct]
      linear_combination (α ⬝ᵥ v) * two_eq_zero2
    rw [hexp, sgn_add]
    ring
  unfold gConv conv
  calc ∑ α, ∑ μ, ∑ x, sgn (α ⬝ᵥ (u + v) + μ ⬝ᵥ v + s ⬝ᵥ x) *
        (((2 : ℂ) ^ mX)⁻¹ * ∑ y, fPhase C θ α y * fPhase C θ (α + μ) (x + y))
      = ((2 : ℂ) ^ mX)⁻¹ * ∑ α, ∑ μ, ∑ x, ∑ y, sgn (α ⬝ᵥ (u + v) + μ ⬝ᵥ v + s ⬝ᵥ x) *
          (fPhase C θ α y * fPhase C θ (α + μ) (x + y)) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun μ _ =>
          Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))))
    _ = ((2 : ℂ) ^ mX)⁻¹ * ∑ α, ∑ y, ∑ μ, ∑ x, sgn (α ⬝ᵥ (u + v) + μ ⬝ᵥ v + s ⬝ᵥ x) *
          (fPhase C θ α y * fPhase C θ (α + μ) (x + y)) := by
        congr 1
        refine Finset.sum_congr rfl (fun α _ => ?_)
        rw [Finset.sum_congr rfl (fun μ _ => Finset.sum_comm)]
        exact Finset.sum_comm
    _ = ((2 : ℂ) ^ mX)⁻¹ * ∑ α, ∑ y, sgn (α ⬝ᵥ u + s ⬝ᵥ y) * fPhase C θ α y * B := by
        simp_rw [hkey]
    _ = _ := by
        rw [Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl (fun α _ => ?_)
        rw [Finset.sum_mul]


lemma add_eq_zero_iff2 {N : ℕ} (u v : F2Vec N) : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    have := congrArg (· + v) h
    simpa [add_assoc, add_self2] using this
  · rintro rfl; exact add_self2 u

/-- The `g_ave` part of the sum (95) vanishes unless `u = v`. -/
lemma gave_sum (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (s : F2Vec mX) (u v : F2Vec k) :
    ∑ α, ∑ μ, ∑ x, sgn (α ⬝ᵥ (u + v) + μ ⬝ᵥ v + s ⬝ᵥ x) * gAve C θ μ x =
      if u = v then ∑ α, ∑ μ, ∑ x, sgn (μ ⬝ᵥ v + s ⬝ᵥ x) * gConv C θ α (α + μ) x else 0 := by
  have hfac : ∀ α μ x, sgn (α ⬝ᵥ (u + v) + μ ⬝ᵥ v + s ⬝ᵥ x) =
      sgn ((u + v) ⬝ᵥ α) * sgn (μ ⬝ᵥ v + s ⬝ᵥ x) := by
    intro α μ x
    rw [add_assoc, sgn_add, dotProduct_comm]
  simp_rw [hfac]
  have hpull : ∀ α : F2Vec k, ∑ μ, ∑ x, sgn ((u + v) ⬝ᵥ α) * sgn (μ ⬝ᵥ v + s ⬝ᵥ x) *
      gAve C θ μ x = sgn ((u + v) ⬝ᵥ α) * ∑ μ, ∑ x, sgn (μ ⬝ᵥ v + s ⬝ᵥ x) * gAve C θ μ x := by
    intro α
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun μ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  simp_rw [hpull]
  rw [← Finset.sum_mul, sum_sgn]
  by_cases huv : u = v
  · rw [if_pos ((add_eq_zero_iff2 u v).mpr huv), if_pos huv]
    have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
    have hg : ∀ μ x, (2 : ℂ) ^ k * (sgn (μ ⬝ᵥ v + s ⬝ᵥ x) * gAve C θ μ x) =
        ∑ α, sgn (μ ⬝ᵥ v + s ⬝ᵥ x) * gConv C θ α (α + μ) x := by
      intro μ x
      unfold gAve
      rw [mul_left_comm, ← mul_assoc ((2 : ℂ) ^ k), mul_inv_cancel₀ h2k, one_mul, Finset.mul_sum]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, hg]
    rw [Finset.sum_congr rfl (fun μ _ => Finset.sum_comm)]
    exact Finset.sum_comm
  · rw [if_neg (fun h => huv ((add_eq_zero_iff2 u v).mp h)), if_neg huv, zero_mul]

lemma part1 (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (u v : F2Vec k) (s : F2Vec mX) :
    amp C θ s u * amp C θ s v * (if u ≠ v then 1 else 0) =
      ((2 : ℂ) ^ (2 * k + mX))⁻¹ *
        ∑ α : F2Vec k, ∑ μ : F2Vec k, ∑ x : F2Vec mX,
          sgn (α ⬝ᵥ (u + v) + μ ⬝ᵥ v + s ⬝ᵥ x) * (gConv C θ α (α + μ) x - gAve C θ μ x) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [gsum_eq, gave_sum, amp_eq, amp_eq]
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  by_cases huv : u = v
  · subst huv
    rw [if_pos rfl, if_neg (not_not.mpr rfl), mul_zero]
    have := gsum_eq C θ s u u
    rw [add_self2] at this
    simp only [dotProduct_zero, zero_add] at this
    rw [← this, sub_self]
  · rw [if_pos huv, if_neg huv, mul_zero, sub_zero, mul_one]
    rw [pow_add, pow_add, show 2 * k = k + k by ring, pow_add]
    field_simp


lemma norm_sgn (a : ZMod 2) : ‖sgn a‖ = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [sgn, one_ne_zero2]

lemma amp_prod_eq (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (u v : F2Vec k) (huv : u ≠ v)
    (s : F2Vec mX) :
    amp C θ s u * amp C θ s v = ((2 : ℂ) ^ (2 * k))⁻¹ * ∑ α : F2Vec k, ∑ μ : F2Vec k,
      sgn (α ⬝ᵥ (u + v) + μ ⬝ᵥ v) *
        CoherentZThreshold.fourier (gConv C θ α (α + μ) - gAve C θ μ) s := by
  have h := part1 C θ u v s
  rw [if_pos huv, mul_one] at h
  have e : ∀ α μ : F2Vec k, sgn (α ⬝ᵥ (u + v) + μ ⬝ᵥ v) *
      CoherentZThreshold.fourier (gConv C θ α (α + μ) - gAve C θ μ) s = ((2 : ℂ) ^ mX)⁻¹ *
        ∑ x, sgn (α ⬝ᵥ (u + v) + μ ⬝ᵥ v + s ⬝ᵥ x) * (gConv C θ α (α + μ) x - gAve C θ μ x) := by
    intro α μ
    unfold CoherentZThreshold.fourier CoherentZThreshold.character
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [sgn_add (α ⬝ᵥ (u + v) + μ ⬝ᵥ v)]
    simp only [Pi.sub_apply]
    ring
  simp_rw [e]
  rw [h]
  simp only [← Finset.mul_sum]
  rw [pow_add, mul_inv]
  ring

lemma part2 (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (u v : F2Vec k) (huv : u ≠ v) :
    pairOverlap C θ u v ≤ ⨆ p : F2Vec k × F2Vec k,
      fourierOneNorm (gConv C θ p.1 (p.1 + p.2) - gAve C θ p.2) := by
  set M := ⨆ p : F2Vec k × F2Vec k, fourierOneNorm (gConv C θ p.1 (p.1 + p.2) - gAve C θ p.2)
    with hM
  have hle : ∀ α μ : F2Vec k, fourierOneNorm (gConv C θ α (α + μ) - gAve C θ μ) ≤ M := by
    intro α μ
    exact le_ciSup (f := fun p : F2Vec k × F2Vec k =>
      fourierOneNorm (gConv C θ p.1 (p.1 + p.2) - gAve C θ p.2))
      (Set.finite_range _).bddAbove (α, μ)
  have hs : ∀ s : F2Vec mX, ‖amp C θ s u * amp C θ s v‖ ≤ ((2 : ℝ) ^ (2 * k))⁻¹ *
      ∑ α : F2Vec k, ∑ μ : F2Vec k, ‖CoherentZThreshold.fourier (gConv C θ α (α + μ) - gAve C θ μ) s‖ := by
    intro s
    rw [amp_prod_eq C θ u v huv s, norm_mul, norm_inv, norm_pow, Complex.norm_two]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun α _ => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun μ _ => ?_))
    rw [norm_mul, norm_sgn, one_mul]
  unfold pairOverlap
  calc ∑ s : F2Vec mX, ‖amp C θ s u * amp C θ s v‖
      ≤ ∑ s : F2Vec mX, ((2 : ℝ) ^ (2 * k))⁻¹ * ∑ α : F2Vec k, ∑ μ : F2Vec k,
          ‖CoherentZThreshold.fourier (gConv C θ α (α + μ) - gAve C θ μ) s‖ := Finset.sum_le_sum (fun s _ => hs s)
    _ = ((2 : ℝ) ^ (2 * k))⁻¹ * ∑ α : F2Vec k, ∑ μ : F2Vec k,
          fourierOneNorm (gConv C θ α (α + μ) - gAve C θ μ) := by
        rw [← Finset.mul_sum]
        congr 1
        unfold fourierOneNorm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun α _ => ?_)
        exact Finset.sum_comm
    _ ≤ ((2 : ℝ) ^ (2 * k))⁻¹ * ∑ α : F2Vec k, ∑ μ : F2Vec k, M := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun α _ =>
          Finset.sum_le_sum (fun μ _ => hle α μ))) (by positivity)
    _ = M := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard : (Fintype.card (F2Vec k) : ℝ) = (2 : ℝ) ^ k := by
          rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; ring
        rw [hcard, show (2 : ℝ) ^ (2 * k) = 2 ^ k * 2 ^ k by rw [two_mul, pow_add]]
        have h2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
        field_simp

end CZ4

/-- **Lemma 4** (Eqs. (95)–(96), p. 10). For all `u, v ∈ 𝔽₂^k` and `s ∈ 𝔽₂^{m_X}`,
`A_{s,u} A_{s,v} 1[u ≠ v] = 2^{−2k−m_X} Σ_{α,µ,x} (−1)^{α·(u+v)+µ·v+s·x} [g_{α,α+µ}(x) − g_ave|µ(x)]`
(no complex conjugation), and consequently `B_{u,v} ≤ max_{α,µ} ‖g_{α,α+µ} − g_ave|µ‖_A` for `u ≠ v`. -/
theorem solution {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) :
    (∀ (u v : F2Vec k) (s : F2Vec mX),
      amp C θ s u * amp C θ s v * (if u ≠ v then 1 else 0) =
        ((2 : ℂ) ^ (2 * k + mX))⁻¹ *
          ∑ α : F2Vec k, ∑ μ : F2Vec k, ∑ x : F2Vec mX,
            sgn (α ⬝ᵥ (u + v) + μ ⬝ᵥ v + s ⬝ᵥ x) * (gConv C θ α (α + μ) x - gAve C θ μ x)) ∧
    (∀ u v : F2Vec k, u ≠ v →
      pairOverlap C θ u v ≤ ⨆ p : F2Vec k × F2Vec k, fourierOneNorm (gConv C θ p.1 (p.1 + p.2) - gAve C θ p.2)) :=
  ⟨fun u v s => CZ4.part1 C θ u v s, fun u v huv => CZ4.part2 C θ u v huv⟩
