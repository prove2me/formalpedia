-- Prove2me | solution 1 for GlobalTheory.SlopeGalois.sum_dual_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:18:20.170067+00:00
-- url     : https://prove2.me/submissions/289ebd54-4d5b-43b8-82a1-a9223ef18c54

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_0a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeSlopeSqSpan
import Definitions.hex_ea.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeOfGaloisStable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt Module TensorProduct Matrix GlobalTheory.SlopeExt
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SlopeGalois
namespace GlobalTheory.SlopeGalois
theorem _root_.solution {K K' ι : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
    [Fintype ι] [DecidableEq ι] [DecidableEq (K' ≃ₐ[K] K')] (b : Basis ι ℚ K') (s : K' ≃ₐ[K] K') :
    ∑ r, s ((Algebra.traceForm ℚ K').dualBasis (traceForm_nondegenerate ℚ K') b r) * b r =
      if s = 1 then 1 else 0 := by
  classical
  set d := (Algebra.traceForm ℚ K').dualBasis (traceForm_nondegenerate ℚ K') b with hd
  let A : Matrix ι (K' →ₐ[ℚ] ℂ) ℂ := fun r ρ => ρ (d r)
  let B : Matrix (K' →ₐ[ℚ] ℂ) ι ℂ := fun ρ r => ρ (b r)
  have hAB : A * B = 1 := by
    ext r t
    rw [Matrix.mul_apply]
    have e : ∑ ρ : K' →ₐ[ℚ] ℂ, A r ρ * B ρ t = algebraMap ℚ ℂ (Algebra.trace ℚ K' (d r * b t)) := by
      rw [trace_eq_sum_embeddings]
      exact Finset.sum_congr rfl fun ρ _ => (map_mul ρ _ _).symm
    rw [e, ← Algebra.traceForm_apply, hd, LinearMap.BilinForm.apply_dualBasis_left, Matrix.one_apply]
    by_cases h : r = t
    · rw [if_pos h, if_pos h.symm, map_one]
    · rw [if_neg h, if_neg (Ne.symm h), map_zero]
  have e : ι ≃ (K' →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis b, AlgHom.card])
  have hBA : B * A = 1 := (Matrix.mul_eq_one_comm_of_equiv e).1 hAB
  let φ : K' →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let ψ : K' →ₐ[ℚ] ℂ := φ.comp ((s : K' →+* K').toRatAlgHom)
  have key : φ (∑ r, s (d r) * b r) = (1 : Matrix (K' →ₐ[ℚ] ℂ) (K' →ₐ[ℚ] ℂ) ℂ) φ ψ := by
    rw [← hBA, Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_mul, mul_comm]; rfl
  apply φ.injective
  show φ _ = φ _
  rw [key]
  split_ifs with h
  · have : φ = ψ := by subst h; ext x; rfl
    rw [← this, Matrix.one_apply_eq, map_one]
  · rw [map_zero, Matrix.one_apply_ne]
    intro h'
    exact h (AlgEquiv.ext fun x => (φ.injective (AlgHom.congr_fun h' x)).symm)
end GlobalTheory.SlopeGalois
