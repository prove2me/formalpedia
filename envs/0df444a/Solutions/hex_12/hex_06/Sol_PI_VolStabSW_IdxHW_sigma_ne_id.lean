-- Prove2me | solution 1 for PI.VolStabSW.IdxHW.sigma_ne_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:11:50.213963+00:00
-- url     : https://prove2.me/submissions/99a514fc-1fdc-467c-9c5f-15325677b1ed

import Mathlib
import Definitions.hex_f3.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensIdxA
import Definitions.hex_c4.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensIdxC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolFromSW
  IsLocalRing
open PI.VolStabSW.IdxHW
namespace PI.VolStabSW.IdxHW
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) : ∃ x : E, σ x ≠ x := by
  by_contra h
  push Not at h
  have hc := hCM.2.1
  let w : InfinitePlace E := Classical.arbitrary _
  have hcw : w.IsComplex := hc.isComplex w
  apply InfinitePlace.not_isReal_iff_isComplex.2 hcw
  rw [InfinitePlace.isReal_iff]
  ext x
  simp only [ComplexEmbedding.conjugate_coe_eq]
  have h1 := hCM.2.2.2 w.embedding x
  rw [h x] at h1
  exact h1.symm
end PI.VolStabSW.IdxHW
