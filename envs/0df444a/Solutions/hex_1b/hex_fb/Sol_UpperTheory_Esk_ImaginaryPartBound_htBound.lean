-- Prove2me | solution 1 for UpperTheory.Esk.ImaginaryPartBound.htBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:18:21.269341+00:00
-- url     : https://prove2.me/submissions/2e628e6c-d60a-4d4b-bb01-0357d9c17c5a

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof
import Theorems.hex_11.hex_a7.Thm_UpperTheory_Esk_ImaginaryPartBound_rep_spec
import Theorems.hex_b5.hex_bc.Thm_UpperTheory_Esk_ImaginaryPartBound_htY_e
import Theorems.hex_f6.hex_60.Thm_UpperTheory_Esk_ImaginaryPartBound_e_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.ImaginaryPartBound
theorem _root_.solution (hE : E0d) (hD : D.Ax) (a : Gf) (Cm : ℝ) (hCm : ∀ s, s ≠ 0 → ∀ x, D.hf s (x * a⁻¹) ≤ Cm * D.hf s x)
    (γ : PG F) (ω : D.Om) (z : D.Xs) (hfix : γ • z = z) (h10 : γ.out 1 0 ≠ 0) (hT : γ • ω ∈ T D a ω) :
    D.HtY ![0, 1] (ω, z) ^ 2 ≤ Cm := by
  obtain ⟨-, h2, -, h4, h5, -⟩ := hE F I Gf D hD
  have he : (![0, 1] : Fin 2 → F) ≠ 0 := e_ne
  have hγ : ((γ.out : GL (Fin 2) F) : PG F) = γ := by
    exact QuotientGroup.out_eq' γ
  have hB := h2 _ he γ.out (ω, z)
  rw [hγ] at hB
  have hsm : γ • ((ω, z) : D.Y) = (γ • ω, z) := by rw [Prod.smul_mk, hfix]
  rw [hsm] at hB
  have he0 : (![0, 1] ᵥ* γ.out.val) 0 * (![0, 1] : Fin 2 → F) 1
      - (![0, 1] ᵥ* γ.out.val) 1 * (![0, 1] : Fin 2 → F) 0 ≠ 0 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h10
  have hprod := h5 _ _ he0 (ω, z)
  rw [← hB] at hprod
  have hpos1 := h4 _ he (ω, z)
  have hpos2 := h4 _ he (γ • ω, z)
  obtain ⟨h, hh, hω⟩ := hT
  have hq : ((D.rep ω * h * a : Gf) : Gf ⧸ D.H) = ((D.rep (γ • ω) : Gf) : Gf ⧸ D.H) := by
    rw [rep_spec D]; exact hω.symm
  have hf1 : D.hf ![0, 1] (D.rep (γ • ω)) = D.hf ![0, 1] (D.rep ω * h * a) := by
    have := hD.lev _ he (D.rep ω * h * a) _ (QuotientGroup.eq.mp hq)
    rwa [mul_inv_cancel_left] at this
  have hf2 : D.hf ![0, 1] (D.rep ω) ≤ Cm * D.hf ![0, 1] (D.rep ω * h * a) := by
    have := hCm _ he (D.rep ω * h * a)
    rwa [mul_inv_cancel_right, hD.lev _ he _ h hh] at this
  simp only [htY_e D] at hprod hpos1 hpos2 ⊢
  rw [hf1] at hprod hpos2
  have hP0 : 0 ≤ ∏ v, |((z : X I) v).1.im| := Finset.prod_nonneg fun _ _ => abs_nonneg _
  have k1 : (∏ v, |((z : X I) v).1.im|) * D.hf ![0, 1] (D.rep ω)
      ≤ Cm * ((∏ v, |((z : X I) v).1.im|) * D.hf ![0, 1] (D.rep ω * h * a)) := by
    nlinarith [mul_le_mul_of_nonneg_left hf2 hP0]
  have hCm0 : 0 ≤ Cm := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_neg_of_pos hneg hpos2]
  nlinarith [mul_le_mul_of_nonneg_right k1 hpos1.le, mul_le_mul_of_nonneg_left hprod hCm0]
end UpperTheory.Esk.ImaginaryPartBound
