-- Prove2me | Definitions.hex_ee.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysOnOfIsCrys
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysOnOfIsCrys
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:58:53.153625+00:00
-- url     : https://prove2.me/theorems/ee06a2c5-4d48-50d6-ba82-52460b807f38
-- title:
--   Is Crys On Of Is Crys
-- statement:
--   Definitions and structural lemmas for Is Crys On Of Is Crys, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCrysOnOfIsCrys.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_5a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTheoremModule
import Definitions.hex_83.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
namespace GlobalTheory.CrysOnLevel
end GlobalTheory.CrysOnLevel


