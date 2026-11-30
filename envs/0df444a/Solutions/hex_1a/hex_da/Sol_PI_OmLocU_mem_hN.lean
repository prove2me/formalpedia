-- Prove2me | solution 1 for PI.OmLocU.mem_hN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:16:56.272493+00:00
-- url     : https://prove2.me/submissions/fed869fb-307d-4b39-8420-8c64af0c96b0

import Mathlib
import Definitions.hex_61.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_IsCompactSpanRange
import Definitions.hex_70.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CrossMSmulRight
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory Topology
  Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
  (Λ : Set (Fin n → E))
namespace PI.OmLocU
theorem _root_.solution (ϖ : Fv F v) (h0 : ϖ ≠ 0) (a k : ℕ) (z : HermR (Fv F v) σ a) :
    z ∈ hN σ v ϖ a k ↔ ∀ i j, ∃ c ∈ OEv (E := E) v,
      (z : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)) i j = sc (E := E) v (ϖ ^ (k + 1)) * c := by
  have ht : ϖ ^ (k + 1) ≠ 0 := pow_ne_zero _ h0
  unfold hN PI.VolStabSW.smulSub
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩ i j
    refine ⟨(w : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)) i j, hw i j, ?_⟩
    show ((ϖ ^ (k + 1)) • (w : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E))) i j = _
    rw [Matrix.smul_apply, Algebra.smul_def]
    rfl
  · intro h
    choose c hc hzc using h
    refine ⟨(ϖ ^ (k + 1))⁻¹ • z, ?_, ?_⟩
    · intro i j
      show ((ϖ ^ (k + 1))⁻¹ • (z : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E))) i j ∈ OEv (E := E) v
      rw [Matrix.smul_apply, hzc i j, Algebra.smul_def, ← mul_assoc]
      have e : algebraMap (Fv F v) (Fv F v ⊗[F] E) (ϖ ^ (k + 1))⁻¹ * sc (E := E) v (ϖ ^ (k + 1)) = 1 := by
        show algebraMap (Fv F v) (Fv F v ⊗[F] E) (ϖ ^ (k + 1))⁻¹ *
          algebraMap (Fv F v) (Fv F v ⊗[F] E) (ϖ ^ (k + 1)) = 1
        rw [← map_mul, inv_mul_cancel₀ ht, map_one]
      rw [e, one_mul]
      exact hc i j
    · show (ϖ ^ (k + 1)) • ((ϖ ^ (k + 1))⁻¹ • z) = z
      rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
end PI.OmLocU
