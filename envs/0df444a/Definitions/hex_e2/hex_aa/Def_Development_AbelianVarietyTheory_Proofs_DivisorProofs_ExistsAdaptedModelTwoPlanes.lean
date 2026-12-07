-- Prove2me | Definitions.hex_e2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedModelTwoPlanes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedModelTwoPlanes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:54:57.562422+00:00
-- url     : https://prove2.me/theorems/e2aa661c-93eb-54cf-b4c6-688847e93024
-- title:
--   Exists Adapted Model Two Planes
-- statement:
--   Definitions and structural lemmas for Exists Adapted Model Two Planes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdaptedModelTwoPlanes.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_cf.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroRestrictionNonzeroContinuousStatement
import Definitions.hex_c2.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRestrictionAndProductStatement
import Definitions.hex_21.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictionPreservesAdelicSchwartzStatement
import Definitions.hex_79.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanesDoubleRestrictionModelStatement
import Definitions.hex_a0.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanesDarbouxReorderingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace GlobalTheory.ThK.AdaptEv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ThK.AdaptEv
namespace GlobalTheory.ThK.AdaptEv
end GlobalTheory.ThK.AdaptEv


