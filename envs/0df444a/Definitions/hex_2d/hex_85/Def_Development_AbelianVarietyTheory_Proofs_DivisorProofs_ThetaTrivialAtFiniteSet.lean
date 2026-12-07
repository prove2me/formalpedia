-- Prove2me | Definitions.hex_2d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTrivialAtFiniteSet
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTrivialAtFiniteSet
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:14:36.795265+00:00
-- url     : https://prove2.me/theorems/2d85b1b0-7190-5fec-bae9-2d06a7fca430
-- title:
--   Theta Trivial At Finite Set
-- statement:
--   Definitions and structural lemmas for Theta Trivial At Finite Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTrivialAtFiniteSet.lean

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_d6.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicPlaceDecomposition
import Definitions.hex_fc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryActionSchwartzInfStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
namespace GlobalTheory.PureStabFin
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.PureStabFin


