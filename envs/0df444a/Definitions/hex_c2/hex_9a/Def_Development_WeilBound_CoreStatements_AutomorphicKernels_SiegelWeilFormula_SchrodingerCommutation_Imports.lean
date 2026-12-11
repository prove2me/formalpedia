-- Prove2me | Definitions.hex_c2.hex_9a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SchrodingerCommutation_Imports
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SchrodingerCommutation_Imports
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T05:24:05.113052+00:00
-- url     : https://prove2.me/theorems/c29a090c-fcc0-588d-892d-d5bceb0d6b29
-- title:
--   Imports
-- statement:
--   Definitions and structural lemmas for Imports, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SchrodingerCommutation/Imports.lean

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_1f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryCharacterTrivialOfSiegelStatement
import Definitions.hex_28.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOriginStatement
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
namespace PositivityTheory.SiegelWeilFormula.tweyl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (d : SD σ)
end PositivityTheory.SiegelWeilFormula.tweyl


