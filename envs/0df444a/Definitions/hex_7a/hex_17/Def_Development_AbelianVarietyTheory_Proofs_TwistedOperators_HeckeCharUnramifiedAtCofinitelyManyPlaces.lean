-- Prove2me | Definitions.hex_7a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharUnramifiedAtCofinitelyManyPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharUnramifiedAtCofinitelyManyPlaces
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T16:36:24.820305+00:00
-- url     : https://prove2.me/theorems/7a174131-77b9-5955-980d-9a10c219b523
-- title:
--   Hecke Char Unramified At Cofinitely Many Places
-- statement:
--   Definitions and structural lemmas for Hecke Char Unramified At Cofinitely Many Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeCharUnramifiedAtCofinitelyManyPlaces.lean

import Mathlib
import Definitions.hex_a9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsReading
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HeckeFinRam
end GlobalTheory.HeckeFinRam


