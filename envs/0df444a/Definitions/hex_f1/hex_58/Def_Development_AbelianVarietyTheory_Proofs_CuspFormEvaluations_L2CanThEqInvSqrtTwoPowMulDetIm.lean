-- Prove2me | Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_L2CanThEqInvSqrtTwoPowMulDetIm
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_L2CanThEqInvSqrtTwoPowMulDetIm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:26:04.045054+00:00
-- url     : https://prove2.me/theorems/f158afaa-523f-5bab-843b-ad4b60b256f1
-- title:
--   L2 Can Th Eq Inv Sqrt Two Pow Mul Det Im
-- statement:
--   Definitions and structural lemmas for L2 Can Th Eq Inv Sqrt Two Pow Mul Det Im, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/L2CanThEqInvSqrtTwoPowMulDetIm.lean

import Mathlib
import Definitions.hex_bc.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CubeIcoMeas
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Theorems.hex_db.hex_4a.Thm_GlobalTheory_CanTh_im_hermForm_imInv
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply


set_option autoImplicit false
open Complex Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Real
namespace GlobalTheory.CanTh
noncomputable section
variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
variable (τ) in

def realPt : (Fin g ⊕ Fin g → ℝ) →ₗ[ℝ] (Fin g → ℂ) where
  toFun p := (fun i => (p (.inl i) : ℂ)) + τ *ᵥ fun i => (p (.inr i) : ℂ)
  map_add' p q := by
    funext i
    simp only [mulVec, dotProduct, Pi.add_apply, ofReal_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c p := by
    funext i
    simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_mul,
      RingHom.id_apply, real_smul, mul_add, Finset.mul_sum, mul_left_comm]
theorem realPt_apply (p : Fin g ⊕ Fin g → ℝ) :
    realPt τ p = (fun i => (p (.inl i) : ℂ)) + τ *ᵥ fun i => (p (.inr i) : ℂ) := rfl
theorem realPt_injective (hs : τ.IsSymm) (hp : (τ.map Complex.im).PosDef) :
    Function.Injective (realPt τ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp0
  rw [realPt_apply] at hp0
  have him : ∀ i, ∑ j, (τ i j).im * p (.inr j) = 0 := by
    intro i
    have := congrArg (fun z => (z i).im) hp0
    simpa [mulVec, dotProduct] using this
  have hu : (fun i => p (.inr i)) = 0 := by
    by_contra hne
    have hpos := hp.dotProduct_mulVec_pos hne
    have hzero : (τ.map Complex.im) *ᵥ (fun i => p (.inr i)) = 0 := by
      funext i
      simpa [mulVec, dotProduct] using him i
    rw [hzero] at hpos
    simp at hpos
  have hu' : ∀ j, p (.inr j) = 0 := fun j => congrFun hu j
  have hre : ∀ i, p (.inl i) = 0 := by
    intro i
    have := congrArg (fun z => (z i).re) hp0
    simpa [mulVec, dotProduct, hu'] using this
  funext j
  rcases j with i | i
  · exact hre i
  · exact hu' i
variable (hs : τ.IsSymm) (hp : (τ.map Complex.im).PosDef)
  (φ : EuclideanSpace ℂ (Fin g) ≃ₗ[ℂ] (Fin g → ℂ))
def realCoord : (Fin g ⊕ Fin g → ℝ) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin g) :=
  ((realPt τ).linearEquivOfInjective (realPt_injective hs hp) (by
    simp [Module.finrank_pi_fintype, mul_two])).trans (φ.symm.restrictScalars ℝ)
theorem apply_realCoord (p : Fin g ⊕ Fin g → ℝ) : φ (realCoord hs hp φ p) = realPt τ p := by
  simp [realCoord]
def sumBasis : Module.Basis (Fin g ⊕ Fin g) ℝ (EuclideanSpace ℂ (Fin g)) :=
  (Pi.basisFun ℝ _).map (realCoord hs hp φ)
def perBasis : Module.Basis (Fin (2 * Fintype.card (Fin g))) ℝ (EuclideanSpace ℂ (Fin g)) :=
  (sumBasis hs hp φ).reindex (finSumFinEquiv.trans (finCongr (by simp [two_mul])))
theorem mem_lat_perBasis (y : EuclideanSpace ℂ (Fin g)) :
    y ∈ lat (perBasis hs hp φ) ↔
      ∃ m : Fin g ⊕ Fin g → ℤ, y = realCoord hs hp φ fun j => (m j : ℝ) := by
  have hsum : ∀ m : Fin g ⊕ Fin g → ℤ,
      ∑ j, m j • sumBasis hs hp φ j = realCoord hs hp φ fun j => (m j : ℝ) := by
    intro m
    have hm : (fun j => (m j : ℝ)) = ∑ j, (m j : ℝ) • Pi.single j (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    simp only [sumBasis, Module.Basis.map_apply, Pi.basisFun_apply]
    rw [hm, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Int.cast_smul_eq_zsmul]
  show y ∈ Submodule.span ℤ (Set.range (perBasis hs hp φ)) ↔ _
  rw [perBasis, Module.Basis.range_reindex, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [← hc, hsum]⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [hsum, hm]⟩
variable (hφ : ∀ v w, Hf v w = hermForm (imInv τ) (φ v) (φ w))
include hφ in

theorem im_Hf_realCoord (p q : Fin g ⊕ Fin g → ℝ) :
    (Hf (realCoord hs hp φ p) (realCoord hs hp φ q)).im =
      ∑ i, p (.inr i) * q (.inl i) - ∑ i, p (.inl i) * q (.inr i) := by
  rw [hφ, apply_realCoord, apply_realCoord, realPt_apply, realPt_apply, im_hermForm_imInv hs hp]
  simp [dotProduct]
def torus (a b : Fin g → ℝ) : GT (Fin g) where
  b := perBasis hs hp φ
  integral x y hx hy := by
    obtain ⟨m, rfl⟩ := (mem_lat_perBasis hs hp φ x).1 hx
    obtain ⟨n, rfl⟩ := (mem_lat_perBasis hs hp φ y).1 hy
    refine ⟨∑ i, m (.inr i) * n (.inl i) - ∑ i, m (.inl i) * n (.inr i), ?_⟩
    rw [im_Hf_realCoord hs hp φ hφ]
    push_cast
    rfl
  perfect f := by
    let e : Fin g ⊕ Fin g → lat (perBasis hs hp φ) := fun j =>
      ⟨_, (mem_lat_perBasis hs hp φ _).2 ⟨Pi.single j 1, rfl⟩⟩
    refine ⟨_, (mem_lat_perBasis hs hp φ _).2
      ⟨Sum.elim (fun i => -f (e (.inr i))) fun i => f (e (.inl i)), rfl⟩, fun y => ?_⟩
    obtain ⟨n, hn⟩ := (mem_lat_perBasis hs hp φ y).1 y.2
    have hy : y = ∑ j, n j • e j := by
      apply Subtype.ext
      simp only [hn, e, AddSubmonoidClass.coe_finset_sum, Submodule.coe_smul_of_tower,
        ← map_zsmul, ← map_sum]
      congr 1
      funext j
      simp [Pi.single_apply]
    rw [hn, im_Hf_realCoord hs hp φ hφ, hy, map_sum]
    simp [mul_comm]
  ka y := cexp (((π * ∑ i, (realCoord hs hp φ).symm y (.inl i) * (realCoord hs hp φ).symm y (.inr i) +
    2 * π * (∑ i, a i * (realCoord hs hp φ).symm y (.inl i) -
      ∑ i, b i * (realCoord hs hp φ).symm y (.inr i)) : ℝ) : ℂ) * I)
  ka_abs _ _ := norm_exp_ofReal_mul_I _
variable (a b : Fin g → ℝ)
end
end GlobalTheory.CanTh


