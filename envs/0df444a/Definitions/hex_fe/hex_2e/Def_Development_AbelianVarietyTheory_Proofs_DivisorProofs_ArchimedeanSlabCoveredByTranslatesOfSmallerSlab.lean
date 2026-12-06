-- Prove2me | Definitions.hex_fe.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSlabCoveredByTranslatesOfSmallerSlab
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSlabCoveredByTranslatesOfSmallerSlab
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:00:14.431018+00:00
-- url     : https://prove2.me/theorems/fe2e732c-55cb-5bc7-bc36-0999ad54292e
-- title:
--   Archimedean Slab Covered By Translates Of Smaller Slab
-- statement:
--   Definitions and structural lemmas for Archimedean Slab Covered By Translates Of Smaller Slab, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSlabCoveredByTranslatesOfSmallerSlab.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Definitions.hex_c9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMixedSymm
import Definitions.hex_91.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentApproximation_AddDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix ENNReal
open scoped Classical
open GlobalTheory.ArchDecay
noncomputable section
namespace GlobalTheory.ArchDecay.SlabCover
open IsDedekindDomain.HeightOneSpectrum
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.ArchDecay.SlabCover
namespace GlobalTheory.ArchDecay.SlabCover
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.ArchDecay.SlabCover
namespace GlobalTheory.ArchDecay
open GlobalTheory.ArchDecay.SlabCover
end GlobalTheory.ArchDecay


