-- Prove2me | solution 1 for PI.OmLocU.mem_uniformizer_hermitian_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:19:25.411545+00:00
-- url     : https://prove2.me/submissions/032093d1-680c-4600-a754-34e832bbdfde

import Mathlib
import Definitions.hex_c4.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_UnifExHolds
import Definitions.hex_83.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MemUniformizerHermitianIdeal
import Theorems.hex_3c.hex_1b.Thm_PI_OmLocU_smul_eq_sc
import Theorems.hex_17.hex_93.Thm_PI_OmLocU_sc_mul
import Theorems.hex_36.hex_29.Thm_PI_OmLocU_sc_one
import Theorems.hex_d0.hex_fd.Thm_PI_VolStabSW_coe_hermSMul
import Theorems.hex_ff.hex_68.Thm_PI_VolStabSW_mem_smulSub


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
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmLocU
theorem _root_.solution (ϖ : Fv F v) (h0 : ϖ ≠ 0) (a : ℕ) (z : HermR (Fv F v) σ a) :
    z ∈ hN σ v ϖ a 0 ↔ ∀ i j, (z : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)) i j ∈ PO (E := E) v ϖ := by
  unfold hN
  rw [PI.VolStabSW.mem_smulSub]
  constructor
  · rintro ⟨p, hp, rfl⟩ i j
    refine ⟨(p : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)) i j, hp i j, ?_⟩
    rw [PI.VolStabSW.coe_hermSMul, Matrix.smul_apply, pow_one, smul_eq_sc]
  · intro hz
    refine ⟨ϖ⁻¹ • z, ?_, ?_⟩
    · intro i j
      obtain ⟨c, hc, e⟩ := hz i j
      show ((ϖ⁻¹ • z : HermR (Fv F v) σ a) : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)) i j ∈ OEv (E := E) v
      rw [PI.VolStabSW.coe_hermSMul, Matrix.smul_apply, e, smul_eq_sc, ← mul_assoc, sc_mul,
        inv_mul_cancel₀ h0, sc_one, one_mul]
      exact hc
    · rw [pow_one, smul_smul, mul_inv_cancel₀ h0, one_smul]
end PI.OmLocU
