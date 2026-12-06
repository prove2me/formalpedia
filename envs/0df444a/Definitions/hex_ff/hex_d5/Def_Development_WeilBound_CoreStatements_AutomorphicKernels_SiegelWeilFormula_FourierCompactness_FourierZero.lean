-- Prove2me | Definitions.hex_ff.hex_d5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_FourierZero
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_FourierZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:03:46.634608+00:00
-- url     : https://prove2.me/theorems/ffd55208-1c7b-5efb-942e-5b5dbed5de63
-- title:
--   Fourier Zero
-- statement:
--   Definitions and structural lemmas for Fourier Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FourierCompactness/FourierZero.lean

import Definitions.hex_76.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ArchimedeanJacquetFirstTerm_ArchimedeanWhittakerTrace_LZfcCore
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
namespace PositivityTheory.SiegelWeilFormula.kfour
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end PositivityTheory.SiegelWeilFormula.kfour
end


