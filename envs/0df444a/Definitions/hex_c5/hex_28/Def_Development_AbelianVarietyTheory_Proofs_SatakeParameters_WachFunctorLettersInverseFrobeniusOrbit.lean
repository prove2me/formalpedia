-- Prove2me | Definitions.hex_c5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WachFunctorLettersInverseFrobeniusOrbit
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_WachFunctorLettersInverseFrobeniusOrbit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T02:23:43.263335+00:00
-- url     : https://prove2.me/theorems/c528719b-547f-5003-ae9d-1ab351f21ef9
-- title:
--   Wach Functor Letters Inverse Frobenius Orbit
-- statement:
--   Definitions and structural lemmas for Wach Functor Letters Inverse Frobenius Orbit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WachFunctorLettersInverseFrobeniusOrbit.lean

import Mathlib
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_f3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompletionEmbeddingsSingleFrobeniusOrbitStatement
import Definitions.hex_2f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobGIsArithFrobAndSignStatement
import Definitions.hex_f8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUniqueEmbeddingRestrictsToWachLetterUnramiStatement
import Definitions.hex_6a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUniqueEmbeddingReadsGaloisElementStatement
import Definitions.hex_63.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodDatumFrobeniusRestrictHostFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
namespace GlobalTheory.HTW.Rec
end GlobalTheory.HTW.Rec


