-- Prove2me | Definitions.hex_82.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallUnitaryPreservesSchwartzSupport
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallUnitaryPreservesSchwartzSupport
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T20:53:43.833049+00:00
-- url     : https://prove2.me/theorems/82426125-787a-5933-999b-2e9292b14ec1
-- title:
--   Small Unitary Preserves Schwartz Support
-- statement:
--   Definitions and structural lemmas for Small Unitary Preserves Schwartz Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallUnitaryPreservesSchwartzSupport.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
noncomputable section
open scoped Matrix TensorProduct
namespace GlobalTheory.WeilSmallAct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (F) in

def inlA : Ainf F →ₗ[F] AF F := LinearMap.inl F (Ainf F) (Af F)
variable (F) in

def infOne : AF F := ((1 : Ainf F), (0 : Af F))
variable (F) in

def finA (y : Af F) : AF F := ((0 : Ainf F), y)
end GlobalTheory.WeilSmallAct
namespace GlobalTheory.WeilSmallAct
end GlobalTheory.WeilSmallAct


