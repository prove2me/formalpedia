-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GunrVol.fv_sc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:57:05.866729+00:00
-- url     : https://prove2.me/submissions/9f3f5556-0542-40f2-826e-a4bb32300d9f

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_c3.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SelfDualVol
import Definitions.hex_04.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeVolumeUnramified

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrVol
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct
open PositivityTheory.SiegelWeilFormula.Gunr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] finFE
attribute [local instance] isModTopA
attribute [local instance] isTopRingA
namespace GlobalTheory.CompanionTheory.GunrVol
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) : SecondCountableTopology (Fv F v) := by
  have : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := F)
  have : TopologicalSpace.SeparableSpace (Fv F v) :=
    TopologicalSpace.SeparableSpace.of_denseRange _ (HeightOneSpectrum.denseRange_algebraMap F v)
  exact UniformSpace.secondCountable_of_separable (Fv F v)
end GlobalTheory.CompanionTheory.GunrVol
