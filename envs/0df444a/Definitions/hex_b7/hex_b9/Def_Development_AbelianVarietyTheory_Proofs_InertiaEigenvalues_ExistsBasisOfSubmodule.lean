-- Prove2me | Definitions.hex_b7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisOfSubmodule
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisOfSubmodule
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T18:27:05.736072+00:00
-- url     : https://prove2.me/theorems/b7b96df5-af63-51f9-9043-f7e3d6911119
-- title:
--   Exists Basis Of Submodule
-- statement:
--   Definitions and structural lemmas for Exists Basis Of Submodule, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBasisOfSubmodule.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeAlgebraMapOC
import Definitions.hex_6b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisMemIffNormLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
namespace GlobalTheory.Cyc.LatBasis
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.Cyc.LatBasis


