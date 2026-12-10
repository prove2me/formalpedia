-- Prove2me | solution 1 for BeyondKappaQLS.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-10T07:38:27.169367+00:00
-- url     : https://prove2.me/submissions/8edbc781-1d0c-423a-9754-7b6b111d6543

import Mathlib
import Definitions.hex_e0.hex_7b.Def_BeyondKappaQLS_Palais

set_option autoImplicit false

open Matrix
set_option synthInstance.maxHeartbeats 20000
set_option linter.unusedSectionVars false

namespace Prove2MePalais
open Matrix
open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rankProj (u : ι → ℂ) : Matrix ι ι ℂ := vecMulVec u (star u)

def reflection (u : ι → ℂ) : Matrix ι ι ℂ := 1 - (2 : ℂ) • rankProj u

theorem rankProj_mulVec (u v : ι → ℂ) :
    rankProj u *ᵥ v = (star u ⬝ᵥ v) • u := by
  rw [rankProj, vecMulVec_mulVec]
  ext i
  change u i * (star u ⬝ᵥ v) = (star u ⬝ᵥ v) * u i
  exact mul_comm _ _

theorem reflection_mulVec (u v : ι → ℂ) :
    reflection u *ᵥ v = v - (2 * (star u ⬝ᵥ v)) • u := by
  rw [reflection, sub_mulVec, one_mulVec, smul_mulVec, rankProj_mulVec, smul_smul]

theorem reflection_maps_self (u : ι → ℂ) (hu : star u ⬝ᵥ u = 1) :
    reflection u *ᵥ u = -u := by
  rw [reflection_mulVec, hu, mul_one, two_smul]
  abel

theorem reflection_fixes_orthogonal (u w : ι → ℂ) (hw : star u ⬝ᵥ w = 0) :
    reflection u *ᵥ w = w := by
  simp [reflection_mulVec, hw]

theorem rankProj_sq (u : ι → ℂ) (hu : star u ⬝ᵥ u = 1) :
    rankProj u * rankProj u = rankProj u := by
  simp [rankProj, vecMulVec_mul_vecMulVec, hu]

theorem reflection_hermitian (u : ι → ℂ) :
    (reflection u)ᴴ = reflection u := by
  simp [reflection, rankProj, conjTranspose_vecMulVec]

theorem reflection_sq (u : ι → ℂ) (hu : star u ⬝ᵥ u = 1) :
    reflection u * reflection u = 1 := by
  rw [reflection, two_smul]
  calc
    _ = (1 : Matrix ι ι ℂ) - (rankProj u + rankProj u) -
          (rankProj u + rankProj u) +
          (rankProj u * rankProj u + rankProj u * rankProj u +
            (rankProj u * rankProj u + rankProj u * rankProj u)) := by noncomm_ring
    _ = _ := by rw [rankProj_sq u hu]; abel

theorem reflection_unitary (u : ι → ℂ) (hu : star u ⬝ᵥ u = 1) :
    reflection u ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff]
  change reflection u * (reflection u)ᴴ = 1
  rw [reflection_hermitian, reflection_sq u hu]

theorem reflection_det (u : ι → ℂ) (hu : star u ⬝ᵥ u = 1) :
    (reflection u).det = -1 := by
  rw [reflection, sub_eq_add_neg, rankProj, ← neg_smul, ← smul_vecMulVec,
    vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hu]
  norm_num


theorem unitary_pairing (A : Matrix ι ι ℂ) (hA : A ∈ unitaryGroup ι ℂ)
    (x y : ι → ℂ) : star (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = star x ⬝ᵥ y := by
  have hAA : Aᴴ * A = 1 := mem_unitaryGroup_iff'.1 hA
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hAA, vecMul_one]

theorem identity_of_det_one_fixes_kernel (A : Matrix ι ι ℂ) (q : ι → ℂ)
    (hq : star q ⬝ᵥ q = 1) (hA : A ∈ unitaryGroup ι ℂ) (hdet : A.det = 1)
    (hfix : ∀ w : ι → ℂ, star q ⬝ᵥ w = 0 → A *ᵥ w = w) : A = 1 := by
  let z := A *ᵥ q - q
  have hrep : A = 1 + vecMulVec z (star q) := by
    apply mulVec_injective
    funext v
    let c := star q ⬝ᵥ v
    let w := v - c • q
    have hw : star q ⬝ᵥ w = 0 := by
      simp [w, c, dotProduct_sub, dotProduct_smul, hq, smul_eq_mul]
    have hv : v = w + c • q := by simp [w]
    calc
      A *ᵥ v = A *ᵥ w + c • (A *ᵥ q) := by
        conv_lhs => rw [hv]
        rw [mulVec_add, mulVec_smul]
      _ = v + c • z := by
        rw [hfix w hw]
        dsimp [w, z]
        rw [smul_sub]
        abel
      _ = (1 + vecMulVec z (star q)) *ᵥ v := by
        rw [add_mulVec, one_mulVec, vecMulVec_mulVec]
        congr 1
        ext i
        exact mul_comm _ _
  have hs : star q ⬝ᵥ z = 0 := by
    have h := congrArg Matrix.det hrep
    rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, hdet] at h
    linear_combination -h
  have hzpair := unitary_pairing A hA q z
  rw [hfix z hs, hs, show A *ᵥ q = q + z by dsimp [z]; abel] at hzpair
  rw [star_add, add_dotProduct, hs, zero_add] at hzpair
  rw [dotProduct_star_self_eq_zero.mp hzpair, zero_vecMulVec, add_zero] at hrep
  exact hrep

end Prove2MePalais

namespace Prove2MePalais

open Matrix BeyondKappaQLS
open scoped Matrix

variable {ι : Type*} [Fintype ι]

theorem pairing_eq_inner (x y : ι → ℂ) :
    star x ⬝ᵥ y = inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y) := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]

theorem pairing_self_eq_vnorm (x : ι → ℂ) :
    star x ⬝ᵥ x = (vnorm x : ℂ) ^ 2 := by
  rw [pairing_eq_inner, inner_self_eq_norm_sq_to_K, vnorm]; rfl

theorem vnorm_ne_zero (x : ι → ℂ) (hx : x ≠ 0) : vnorm x ≠ 0 := by
  unfold vnorm
  exact norm_ne_zero_iff.mpr (fun h => hx (WithLp.toLp_injective 2 h))

theorem normalize_pair_self (x : ι → ℂ) (hx : x ≠ 0) :
    star (normalize x) ⬝ᵥ normalize x = 1 := by
  have h : (vnorm x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (vnorm_ne_zero x hx)
  rw [BeyondKappaQLS.normalize, star_smul, dotProduct_smul, smul_dotProduct, pairing_self_eq_vnorm]
  simp only [smul_eq_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  field_simp

theorem independent_sum_nonzero {x y : ι → ℂ} (hli : LinearIndependent ℂ ![x,y]) :
    x + y ≠ 0 := by
  intro h
  have h' : (1 : ℂ) • x + (1 : ℂ) • y = 0 := by simpa using h
  exact one_ne_zero (hli.eq_zero_of_pair h').1

theorem independent_orthogonal_residual_nonzero {x y : ι → ℂ}
    (hli : LinearIndependent ℂ ![x,y]) (c : ℂ) : y - c • x ≠ 0 := by
  intro h
  have h' : (1 : ℂ) • y + (-c) • x = 0 := by simpa [sub_eq_add_neg] using h
  have h'' : (-c) • x + (1 : ℂ) • y = 0 := by simpa only [add_comm] using h'
  exact one_ne_zero (hli.eq_zero_of_pair h'').2

theorem real_pairing_symmetric (x y : ι → ℂ) (hr : (star x ⬝ᵥ y).im = 0) :
    star y ⬝ᵥ x = star x ⬝ᵥ y := by
  rw [star_dotProduct y x]
  exact Complex.conj_eq_iff_im.mpr hr

theorem vnorm_sum_sq (x y : ι → ℂ) (hx : vnorm x = 1) (hy : vnorm y = 1)
    (hr : (star x ⬝ᵥ y).im = 0) :
    (vnorm (x + y) : ℂ) ^ 2 = 2 * (1 + star x ⬝ᵥ y) := by
  rw [← pairing_self_eq_vnorm, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
    pairing_self_eq_vnorm, pairing_self_eq_vnorm, hx, hy, real_pairing_symmetric x y hr]
  push_cast
  ring

theorem normalize_sum_coeff (x y : ι → ℂ) (hx : vnorm x = 1) (hy : vnorm y = 1)
    (hli : LinearIndependent ℂ ![x,y]) (hr : (star x ⬝ᵥ y).im = 0) :
    (2 * (star (BeyondKappaQLS.normalize (x + y)) ⬝ᵥ x)) •
      BeyondKappaQLS.normalize (x + y) = x + y := by
  have hn : (vnorm (x + y) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (vnorm_ne_zero _ (independent_sum_nonzero hli))
  have hsq := vnorm_sum_sq x y hx hy hr
  unfold BeyondKappaQLS.normalize
  rw [star_smul, smul_dotProduct, star_add, add_dotProduct, pairing_self_eq_vnorm, hx,
    real_pairing_symmetric x y hr, smul_smul]
  simp only [smul_eq_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
    Complex.ofReal_one, one_pow]
  rw [show 2 * ((vnorm (x + y) : ℂ)⁻¹ * (1 + star x ⬝ᵥ y)) *
      (vnorm (x + y) : ℂ)⁻¹ = 1 by field_simp; linear_combination -hsq, one_smul]

end Prove2MePalais

namespace Prove2MePalais
open Matrix BeyondKappaQLS
open scoped Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ketBra_eq_vecMulVec (x y : ι → ℂ) :
    ketBra x y = vecMulVec x (star y) := rfl

theorem palais_eq_product (x y : ι → ℂ) (hx : vnorm x = 1) (hy : vnorm y = 1)
    (hli : LinearIndependent ℂ ![x,y]) (hr : (star x ⬝ᵥ y).im = 0) :
    palais x y = reflection (BeyondKappaQLS.normalize (x + y)) * reflection x := by
  let w := BeyondKappaQLS.normalize (x + y)
  have hsum : (2 : ℂ) • (rankProj w * rankProj x) = rankProj x + ketBra y x := by
    rw [rankProj, rankProj, ketBra_eq_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul,
      ← smul_vecMulVec, normalize_sum_coeff x y hx hy hli hr, add_vecMulVec]
  change 1 - (2 : ℂ) • ketBra w w + (2 : ℂ) • ketBra y x = reflection w * reflection x
  change 1 - (2 : ℂ) • rankProj w + (2 : ℂ) • ketBra y x =
    (1 - (2 : ℂ) • rankProj w) * (1 - (2 : ℂ) • rankProj x)
  calc
    _ = (1 - (2 : ℂ) • rankProj w) - (2 : ℂ) • rankProj x +
        (2 : ℂ) • ((2 : ℂ) • (rankProj w * rankProj x)) := by rw [hsum, smul_add]; abel
    _ = _ := by simp only [two_smul]; noncomm_ring

theorem palais_action (x y : ι → ℂ) (hx : vnorm x = 1) (hy : vnorm y = 1)
    (hli : LinearIndependent ℂ ![x,y]) (hr : (star x ⬝ᵥ y).im = 0) :
    palais x y *ᵥ x = y := by
  have hxx : star x ⬝ᵥ x = 1 := by rw [pairing_self_eq_vnorm, hx]; norm_num
  rw [palais_eq_product x y hx hy hli hr, ← mulVec_mulVec, reflection_maps_self x hxx,
    mulVec_neg, reflection_mulVec, normalize_sum_coeff x y hx hy hli hr]
  abel

theorem palais_orthogonal (x y v : ι → ℂ)
    (vx : star x ⬝ᵥ v = 0) (vy : star y ⬝ᵥ v = 0) :
    palais x y *ᵥ v = v := by
  let w := BeyondKappaQLS.normalize (x + y)
  have hw : star w ⬝ᵥ v = 0 := by
    simp [w, BeyondKappaQLS.normalize, star_smul, smul_dotProduct, star_add, add_dotProduct, vx, vy]
  change (1 - (2 : ℂ) • rankProj w + (2 : ℂ) • vecMulVec y (star x)) *ᵥ v = v
  rw [add_mulVec, sub_mulVec, one_mulVec, smul_mulVec, smul_mulVec, rankProj_mulVec, hw,
    vecMulVec_mulVec, vx]
  simp

theorem palais_unitary_det (x y : ι → ℂ) (hx : vnorm x = 1) (hy : vnorm y = 1)
    (hli : LinearIndependent ℂ ![x,y]) (hr : (star x ⬝ᵥ y).im = 0) :
    palais x y ∈ unitaryGroup ι ℂ ∧ (palais x y).det = 1 := by
  have hxx : star x ⬝ᵥ x = 1 := by rw [pairing_self_eq_vnorm, hx]; norm_num
  have hw := normalize_pair_self (x + y) (independent_sum_nonzero hli)
  rw [palais_eq_product x y hx hy hli hr]
  constructor
  · exact (unitaryGroup ι ℂ).mul_mem (reflection_unitary _ hw) (reflection_unitary x hxx)
  · rw [det_mul, reflection_det _ hw, reflection_det x hxx]; norm_num

end Prove2MePalais

namespace Prove2MePalais
open Matrix BeyondKappaQLS
open scoped Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem palais_unique (x y : ι → ℂ) (hx : vnorm x = 1) (hli : LinearIndependent ℂ ![x,y])
    (P V : Matrix ι ι ℂ) (Pxy : P *ᵥ x = y) (Vxy : V *ᵥ x = y)
    (Porth : ∀ w : ι → ℂ, star x ⬝ᵥ w = 0 → star y ⬝ᵥ w = 0 → P *ᵥ w = w)
    (Vorth : ∀ w : ι → ℂ, star x ⬝ᵥ w = 0 → star y ⬝ᵥ w = 0 → V *ᵥ w = w)
    (Pu : P ∈ unitaryGroup ι ℂ) (Vu : V ∈ unitaryGroup ι ℂ) (Pd : P.det = 1) (Vd : V.det = 1) : V = P := by
  have hxx : star x ⬝ᵥ x = 1 := by rw [pairing_self_eq_vnorm, hx]; norm_num
  let z := y - (star x ⬝ᵥ y) • x
  have hz : z ≠ 0 := independent_orthogonal_residual_nonzero hli _
  have hxz : star x ⬝ᵥ z = 0 := by
    simp [z, dotProduct_sub, dotProduct_smul, smul_eq_mul, hxx]
  have hzx : star z ⬝ᵥ x = 0 := by rw [star_dotProduct z x, hxz, star_zero]
  let q := BeyondKappaQLS.normalize z
  have hq : star q ⬝ᵥ q = 1 := normalize_pair_self z hz
  have hPP : Pᴴ * P = 1 := mem_unitaryGroup_iff'.mp Pu
  have hPP' : P * Pᴴ = 1 := mem_unitaryGroup_iff.mp Pu
  have hPd : Pᴴ ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff]
    change Pᴴ * (Pᴴ)ᴴ = 1
    rw [conjTranspose_conjTranspose, hPP]
  let T := Pᴴ * V
  have hTu : T ∈ unitaryGroup ι ℂ := (unitaryGroup ι ℂ).mul_mem hPd Vu
  have hTd : T.det = 1 := by
    simp [T, det_mul, det_conjTranspose, Pd, Vd]
  have hTx : T *ᵥ x = x := by
    change (Pᴴ * V) *ᵥ x = x
    rw [← mulVec_mulVec, Vxy, ← Pxy, mulVec_mulVec, hPP, one_mulVec]
  have hTorth (w : ι → ℂ) (h1 : star x ⬝ᵥ w = 0) (h2 : star y ⬝ᵥ w = 0) :
      T *ᵥ w = w := by
    change (Pᴴ * V) *ᵥ w = w
    calc
      _ = Pᴴ *ᵥ (V *ᵥ w) := by rw [mulVec_mulVec]
      _ = Pᴴ *ᵥ (P *ᵥ w) := by rw [Vorth w h1 h2, Porth w h1 h2]
      _ = _ := by rw [mulVec_mulVec, hPP, one_mulVec]
  have hfix (w : ι → ℂ) (hw : star q ⬝ᵥ w = 0) : T *ᵥ w = w := by
    have hzn : (vnorm z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (vnorm_ne_zero _ hz)
    have hzw : star z ⬝ᵥ w = 0 := by
      simp only [q, BeyondKappaQLS.normalize, star_smul, smul_dotProduct, star_inv₀,
        Complex.star_def, Complex.conj_ofReal, smul_eq_mul] at hw
      exact (mul_eq_zero.mp hw).resolve_left (inv_ne_zero hzn)
    let c := star x ⬝ᵥ w
    let u := w - c • x
    have hxu : star x ⬝ᵥ u = 0 := by simp [u, c, dotProduct_sub, dotProduct_smul, smul_eq_mul, hxx]
    have hzu : star z ⬝ᵥ u = 0 := by simp [u, dotProduct_sub, dotProduct_smul, hzw, hzx]
    have hyu : star y ⬝ᵥ u = 0 := by
      simpa [z, star_sub, star_smul, sub_dotProduct, smul_dotProduct, hxu] using hzu
    have hw_eq : w = u + c • x := by simp [u]
    calc
      T *ᵥ w = T *ᵥ (u + c • x) := congrArg (fun v => T *ᵥ v) hw_eq
      _ = u + c • x := by rw [mulVec_add, mulVec_smul, hTx, hTorth u hxu hyu]
      _ = w := hw_eq.symm
  have hT := identity_of_det_one_fixes_kernel T q hq hTu hTd hfix
  calc
    V = P * T := by change V = P * (Pᴴ * V); rw [← mul_assoc, hPP', one_mul]
    _ = P := by rw [hT, mul_one]

end Prove2MePalais

namespace BeyondKappaQLS

/-- **Lemma 5** (Palais matrix, arXiv:2607.07691v2, p. 24). Let `|b₀⟩`, `|b₁⟩` be linearly
independent unit vectors with `⟨b₀|b₁⟩ ∈ ℝ` and `|w⟩ = (|b₀⟩ + |b₁⟩)/‖|b₀⟩ + |b₁⟩‖`. The Palais
matrix `V = I − 2|w⟩⟨w| + 2|b₁⟩⟨b₀|` satisfies (73) `V = (I − 2|w⟩⟨w|)(I − 2|b₀⟩⟨b₀|)`;
1. `V|b₀⟩ = |b₁⟩` and `V` is the identity on `Span⊥(|b₀⟩, |b₁⟩)`;
2. `VV† = V†V = I` and `det V = +1`;
and conversely every matrix with properties 1 and 2 equals `V`. -/
theorem lemma_5 {ι : Type*} [Fintype ι] [DecidableEq ι] (b₀ b₁ : ι → ℂ)
    (h₀ : vnorm b₀ = 1) (h₁ : vnorm b₁ = 1) (hli : LinearIndependent ℂ ![b₀, b₁])
    (hreal : (star b₀ ⬝ᵥ b₁).im = 0) :
    palais b₀ b₁ = (1 - (2 : ℂ) • ketBra (normalize (b₀ + b₁)) (normalize (b₀ + b₁))) *
      (1 - (2 : ℂ) • ketBra b₀ b₀) ∧
    palais b₀ b₁ *ᵥ b₀ = b₁ ∧
    (∀ v : ι → ℂ, star b₀ ⬝ᵥ v = 0 → star b₁ ⬝ᵥ v = 0 → palais b₀ b₁ *ᵥ v = v) ∧
    palais b₀ b₁ ∈ unitaryGroup ι ℂ ∧ (palais b₀ b₁).det = 1 ∧
    ∀ V : Matrix ι ι ℂ, V *ᵥ b₀ = b₁ →
      (∀ v : ι → ℂ, star b₀ ⬝ᵥ v = 0 → star b₁ ⬝ᵥ v = 0 → V *ᵥ v = v) →
      V ∈ unitaryGroup ι ℂ → V.det = 1 → V = palais b₀ b₁ := by
  have hprod := Prove2MePalais.palais_eq_product b₀ b₁ h₀ h₁ hli hreal
  have hxy := Prove2MePalais.palais_action b₀ b₁ h₀ h₁ hli hreal
  have hfix := Prove2MePalais.palais_orthogonal b₀ b₁
  have hunit := Prove2MePalais.palais_unitary_det b₀ b₁ h₀ h₁ hli hreal
  refine ⟨?_, hxy, hfix, hunit.1, hunit.2, ?_⟩
  · exact hprod
  · intro V hV hVfix hu hd
    exact Prove2MePalais.palais_unique b₀ b₁ h₀ hli (palais b₀ b₁) V hxy hV hfix hVfix
      hunit.1 hu hunit.2 hd

end BeyondKappaQLS

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (b₀ b₁ : ι → ℂ)
    (h₀ : BeyondKappaQLS.vnorm b₀ = 1) (h₁ : BeyondKappaQLS.vnorm b₁ = 1) (hli : LinearIndependent ℂ ![b₀, b₁])
    (hreal : (star b₀ ⬝ᵥ b₁).im = 0) :
    BeyondKappaQLS.palais b₀ b₁ = (1 - (2 : ℂ) • BeyondKappaQLS.ketBra (BeyondKappaQLS.normalize (b₀ + b₁)) (BeyondKappaQLS.normalize (b₀ + b₁))) *
      (1 - (2 : ℂ) • BeyondKappaQLS.ketBra b₀ b₀) ∧
    BeyondKappaQLS.palais b₀ b₁ *ᵥ b₀ = b₁ ∧
    (∀ v : ι → ℂ, star b₀ ⬝ᵥ v = 0 → star b₁ ⬝ᵥ v = 0 → BeyondKappaQLS.palais b₀ b₁ *ᵥ v = v) ∧
    BeyondKappaQLS.palais b₀ b₁ ∈ unitaryGroup ι ℂ ∧ (BeyondKappaQLS.palais b₀ b₁).det = 1 ∧
    ∀ V : Matrix ι ι ℂ, V *ᵥ b₀ = b₁ →
      (∀ v : ι → ℂ, star b₀ ⬝ᵥ v = 0 → star b₁ ⬝ᵥ v = 0 → V *ᵥ v = v) →
      V ∈ unitaryGroup ι ℂ → V.det = 1 → V = BeyondKappaQLS.palais b₀ b₁ := by
  exact BeyondKappaQLS.lemma_5 b₀ b₁ h₀ h₁ hli hreal
