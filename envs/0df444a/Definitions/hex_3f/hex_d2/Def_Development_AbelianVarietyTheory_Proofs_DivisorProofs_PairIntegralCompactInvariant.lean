-- Prove2me | Definitions.hex_3f.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairIntegralCompactInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairIntegralCompactInvariant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T22:19:17.358479+00:00
-- url     : https://prove2.me/theorems/3fd23781-4f4d-5a9a-86f2-a9c8c6ba3c92
-- title:
--   Pair Integral Compact Invariant
-- statement:
--   Definitions and structural lemmas for Pair Integral Compact Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairIntegralCompactInvariant.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ef.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatible
import Definitions.hex_86.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairLocalFinitePlacesProductStatement
import Definitions.hex_76.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseAdeleExtInfiniteFinite
import Definitions.hex_60.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitUnitaryIdempotentTendstoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
namespace GlobalTheory.TailFix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.TailFix


