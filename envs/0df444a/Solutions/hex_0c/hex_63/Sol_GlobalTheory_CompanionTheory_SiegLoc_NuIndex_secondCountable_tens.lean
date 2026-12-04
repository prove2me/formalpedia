-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegLoc.NuIndex.secondCountable_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:50:12.1939+00:00
-- url     : https://prove2.me/submissions/399da2d7-f76d-4051-98ee-d7c5e4782b56

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_7a.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_SelfDualMeasureSFinite
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_f3.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityLevelFormula
import Theorems.hex_f0.hex_ba.Thm_GlobalTheory_CompanionTheory_SiegLoc_NuIndex_exists_coord_homeo
import Theorems.hex_78.hex_f4.Thm_LocMassOrdSF_secondCountable_Fv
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegLoc GlobalTheory.CompanionTheory.SiegLoc.NuIndex
open MeasureTheory
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {d : ℕ} (bs : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))
include bs
namespace GlobalTheory.CompanionTheory.SiegLoc.NuIndex
theorem _root_.solution : SecondCountableTopology (Fv F v ⊗[F] E) := by
  obtain ⟨h, -⟩ := exists_coord_homeo bs v
  haveI : SecondCountableTopology (Fv F v) := LocMassOrdSF.secondCountable_Fv v
  exact h.isInducing.secondCountableTopology
end GlobalTheory.CompanionTheory.SiegLoc.NuIndex
