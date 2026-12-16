-- Prove2me | Definitions.hex_a2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchubGamApply
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchubGamApply
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:51:56.677665+00:00
-- url     : https://prove2.me/theorems/a28bd6df-86d3-504f-9e20-524eb73162ad
-- title:
--   Schub Gam Apply
-- statement:
--   Definitions and structural lemmas for Schub Gam Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SchubGamApply.lean

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_4b.hex_3c.Thm_GlobalTheory_AllWt_conj_mem
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_d8.hex_1a.Thm_GlobalTheory_ModelSum_HasModel_sum
import Theorems.hex_d8.hex_36.Thm_GlobalTheory_ProjVar_Var_HasVal_sum
import Theorems.hex_c1.hex_5c.Thm_GlobalTheory_ThetaModelGroup_RegAt_sum
import Theorems.hex_94.hex_49.Thm_GlobalTheory_ZH_FrameNorm_Reg_sum
import Theorems.hex_46.hex_40.Thm_GlobalTheory_ZH_PowSec_Reg_sum
import Theorems.hex_21.hex_bd.Thm_GlobalTheory_ZH_SecValue_ValM_sum
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric
open Classical
namespace GlobalTheory.Schubert
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def flagRoot {H : Host E} (Dw : Datum H) (x : Root Dw.mult) :
    MvPolynomial (GlobalTheory.AllWt.Psi H × Fin (Dw.p + Dw.q)) ℝ :=
  if h : x.1 (H.rt : E) = H.rt0 then
    X (⟨x.1, h⟩, ⟨x.2, by have h1 : (x.2 : ℕ) < Dw.mult x.1 := x.2.2; have h2 := GlobalTheory.PointChern.mult_of_mem Dw h; omega⟩)
  else
    -X (⟨conjEmb x.1, GlobalTheory.AllWt.conj_mem h⟩,
      ⟨Dw.p + (Dw.q - 1 - x.2), by have h1 : (x.2 : ℕ) < Dw.mult x.1 := x.2.2; have h2 := GlobalTheory.PointChern.mult_of_not_mem Dw h; omega⟩)
def flagMap {H : Host E} (Dw : Datum H) :
    MvPolynomial (Root Dw.mult) ℝ →ₐ[ℝ] MvPolynomial (GlobalTheory.AllWt.Psi H × Fin (Dw.p + Dw.q)) ℝ :=
  aeval (flagRoot Dw)
def flagLin (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) : MvPolynomial (ι × Fin N) ℝ →ₗ[ℝ] ℝ :=
  ((-1 : ℝ) ^ Formalism.DegreeFormula.dimFl ι N) • ∑ σ : ι → Equiv.Perm (Fin N),
    (∏ τ, ((Equiv.Perm.sign (σ τ) : ℤ) : ℝ)) • lcoeff ℝ (Formalism.DegreeFormula.permExp σ)
def schubGam {H : Host E} (Dw : Datum H) : MvPolynomial ((E →+* ℂ) × ℕ) ℝ →ₗ[ℝ] ℝ :=
  flagLin (GlobalTheory.AllWt.Psi H) (Dw.p + Dw.q) ∘ₗ (flagMap Dw).toLinearMap ∘ₗ
    LinearMap.mulRight ℝ (fibrePoint Dw.mult) ∘ₗ (chernRoots Dw.mult).toLinearMap
def admitted (H : Host E) (Dw : Datum H) (Θ : MvPolynomial ((E →+* ℂ) × ℕ) ℝ →ₗ[ℝ] ℝ) : Prop :=
  (∀ (τ : GlobalTheory.AllWt.Psi H) (k : ℕ), 1 ≤ k → ∀ P, Θ (GlobalTheory.PointChern.relPoly τ k * P) = 0) ∧
  (∀ (τ : E →+* ℂ) (P : MvPolynomial ((E →+* ℂ) × ℕ) ℝ), Θ ((X (τ, 0) - 1) * P) = 0) ∧
  (∀ (τ : E →+* ℂ) (k : ℕ), Dw.mult τ < k → ∀ P : MvPolynomial ((E →+* ℂ) × ℕ) ℝ, Θ (X (τ, k) * P) = 0) ∧
  (∀ d : (E →+* ℂ) × ℕ →₀ ℕ, (d.sum fun x i => x.2 * i) ≠ Fintype.card (GlobalTheory.AllWt.Psi H) * (Dw.p * Dw.q) →
    Θ (monomial d 1) = 0)
end GlobalTheory.Schubert


