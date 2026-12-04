-- Prove2me | Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtAlgebraMapSgnAdSubOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtAlgebraMapSgnAdSubOne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T16:13:50.687161+00:00
-- url     : https://prove2.me/theorems/eea4fe35-9ed0-51ea-9259-2debd4357ce7
-- title:
--   At Algebra Map Sgn Ad Sub One
-- statement:
--   Definitions and structural lemmas for At Algebra Map Sgn Ad Sub One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AtAlgebraMapSgnAdSubOne.lean

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
namespace GlobalTheory.RealLift
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU Classical
section SignAdele
variable {F : Type} [Field F] [NumberField F]
def sgnAd (w : InfinitePlace F) : AF F :=
  (((fun v : InfinitePlace F => (if v = w then -1 else 1 : v.Completion)) : Ainf F), (1 : Af F))
variable {E : Type} [Field E] [NumberField E] [Algebra F E]
end SignAdele
end GlobalTheory.RealLift


