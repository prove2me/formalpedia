-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegLoc.NuIndex.nuLev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:49:56.249482+00:00
-- url     : https://prove2.me/submissions/cf8287b6-fc18-4444-a102-16ab2e11f27b

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_7a.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_SelfDualMeasureSFinite
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_f3.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityLevelFormula
import Theorems.hex_1a.hex_fa.Thm_GlobalTheory_CompanionTheory_SiegLoc_NuIndex_multiplicity_hermitian_level
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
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
namespace GlobalTheory.CompanionTheory.SiegLoc.NuIndex
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gunr.NuLev := by
  intro F E _ _ _ _ _ σ M n d J T bs v ψv S σS ϖ ε hG lam L hlam hL k X hX
  exact multiplicity_hermitian_level hG lam L hlam hL k X hX
end GlobalTheory.CompanionTheory.SiegLoc.NuIndex
