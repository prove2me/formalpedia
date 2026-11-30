-- Prove2me | solution 1 for PI.OmLocU.isCompact_span_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:53:53.010096+00:00
-- url     : https://prove2.me/submissions/7dc7a365-4f6b-4a07-a0be-e688ca188f9b

import Mathlib
import Definitions.hex_83.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MemUniformizerHermitianIdeal
import Definitions.hex_c1.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementA
import Definitions.hex_61.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_IsCompactSpanRange
import Theorems.hex_d8.hex_89.Thm_ReciprocityTheory_GeneralLinearIntegers_GeneralLinearIntegersOpenCompact_isCompact_integers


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
  (v : HeightOneSpectrum (𝓞 F))
namespace PI.OmLocU
theorem _root_.solution {ι M : Type} [Fintype ι] [AddCommGroup M] [Module (Fv F v) M]
    [TopologicalSpace M] [ContinuousAdd M] [ContinuousSMul (Fv F v) M] (w : ι → M) :
    IsCompact ((Submodule.span (v.adicCompletionIntegers F) (Set.range w) :
      Submodule (v.adicCompletionIntegers F) M) : Set M) := by
  have : CompactSpace (v.adicCompletionIntegers F) :=
    isCompact_iff_compactSpace.mp (ReciprocityTheory.GeneralLinearIntegers.GeneralLinearIntegersOpenCompact.isCompact_integers v)
  have hc : Continuous (fun c : ι → v.adicCompletionIntegers F => ∑ i, ((c i : Fv F v)) • w i) :=
    continuous_finsetSum _ fun i _ =>
      (continuous_subtype_val.comp (continuous_apply i)).smul continuous_const
  have e : ((Submodule.span (v.adicCompletionIntegers F) (Set.range w) :
      Submodule (v.adicCompletionIntegers F) M) : Set M) =
      Set.range (fun c : ι → v.adicCompletionIntegers F => ∑ i, ((c i : Fv F v)) • w i) := by
    ext x
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    rfl
  rw [e]
  exact isCompact_range hc
end PI.OmLocU
