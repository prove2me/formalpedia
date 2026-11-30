-- Prove2me | solution 1 for GlobalTheory.ThFr.IsProportional.isMatched
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:54:34.146169+00:00
-- url     : https://prove2.me/submissions/bb362d28-b37e-43df-bc67-27fc76fa337b

import Mathlib
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_7c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceFiniteIndex
import Definitions.hex_11.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChangeOfNormalisation
import Definitions.hex_2f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_EntireEqZeroOrEqZeroOfMulEqZero
import Definitions.hex_2c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FromBlocksMapIntCastMemSymplecticGroup
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
import Definitions.hex_a2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LatDen
import Definitions.hex_16.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsProportionalOfSqLaw
import Theorems.hex_1f.hex_9c.Thm_GlobalTheory_ThFr_hermForm_Hm_indep
import Theorems.hex_d3.hex_88.Thm_GlobalTheory_ThFr_exists_canFn_ne_zero
import Theorems.hex_30.hex_9b.Thm_GlobalTheory_ThFr_canFn_add_per
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField Matrix Complex
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd hermForm)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory.CanTh (canTh canMult translConst)
namespace GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {X}
variable (idx : Fin g ≃ X.Ψ × Fin r)
section Laws
variable {bas bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {x : Frame X.Ψ r}
variable (hs : IsSympl X bas) (hx : x ∈ X.dom)
include hs hx
end Laws
section Symplectic
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G.Key ReciprocityTheory.ChartRestriction.G.Key.Chi
variable (bas bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ)
variable {bas bas'} (hs : IsSympl X bas) (hs' : IsSympl X bas')
include hs hs'
variable {x : Frame X.Ψ r} (hx : x ∈ X.dom)
include hx
end Symplectic
section Proportional
variable {idx} {bas bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {κ : ℂ} {a b a' b' : Fin g → ℝ}
variable (hs : IsSympl X bas) (hs' : IsSympl X bas')
include hs hs'
private theorem chartRestrictionData_dom_nonempty : X.dom.Nonempty := by
  choose P hP hG using X.signature
  refine ⟨fun τ => P τ, fun τ => ⟨hP τ, fun i => ?_⟩⟩
  have hd : dmin X.Gm (fun τ => P τ) τ i = ∏ j : Fin i, ((sgn X.p0 j : ℝ) : ℂ) := by
    unfold dmin lminor
    rw [show mat (fun τ => P τ) τ = P τ from rfl, hG τ,
      show Fin.castLE (Nat.le_of_lt_succ i.isLt) = ⇑(Fin.castLEEmb (Nat.le_of_lt_succ i.isLt)) from rfl,
      Matrix.submatrix_diagonal_embedding, Matrix.det_diagonal]
    rfl
  have h1 : ∀ a, sgn X.p0 a * sgn X.p0 a = 1 := fun a => by
    unfold sgn
    split_ifs <;> norm_num
  rw [hd, ← Complex.ofReal_prod, Complex.ofReal_re, Fin.prod_univ_eq_prod_range (fun j => sgn X.p0 j), psgn,
    ← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun a _ => h1 a), Finset.prod_const_one]
  exact one_pos
end Proportional
end
end GlobalTheory.ThFr
end

set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd hermForm)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory.CanTh (canTh canMult translConst)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {X}
variable (idx : Fin g ≃ X.Ψ × Fin r)
variable {idx} {bas bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {κ : ℂ} {a b a' b' : Fin g → ℝ}
variable (hs : IsSympl X bas) (hs' : IsSympl X bas')
include hs hs'
namespace GlobalTheory.ThFr
namespace IsProportional
theorem _root_.solution (h : IsProportional X idx κ bas a b bas' a' b') :
    IsMatched X bas a b bas' a' b' := by
  refine ⟨hs, hs', fun l => ?_⟩
  obtain ⟨x, hx⟩ := chartRestrictionData_dom_nonempty hs hs'
  obtain ⟨μ, -, hf⟩ := h x hx
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    obtain ⟨w, hw⟩ := exists_canFn_ne_zero idx hs' hx a' b'
    exact hw (by rw [hf w, zero_mul])
  obtain ⟨z, hz⟩ := exists_canFn_ne_zero idx hs hx a b
  have e1 := canFn_add_per idx hs hx a b l z
  have e2 := canFn_add_per idx hs' hx a' b' l z
  rw [hf, hf, hermForm_Hm_indep idx hs hs' hx, hermForm_Hm_indep idx hs hs' hx, e1] at e2
  have key : ∀ {L1 L2 E F : ℂ}, μ * (L1 * E * F) = L2 * E * (μ * F) → E ≠ 0 → F ≠ 0 → L1 = L2 := by
    intro L1 L2 E F he hE hF
    have h0 : (L1 - L2) * (μ * E * F) = 0 := by linear_combination he
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact sub_eq_zero.1 h1
    · exact absurd h1 (mul_ne_zero (mul_ne_zero hμ0 hE) hF)
  exact key e2 (Complex.exp_ne_zero _) hz
end IsProportional
end GlobalTheory.ThFr
