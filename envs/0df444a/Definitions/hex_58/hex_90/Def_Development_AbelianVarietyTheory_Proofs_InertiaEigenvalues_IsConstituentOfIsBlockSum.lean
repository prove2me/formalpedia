-- Prove2me | Definitions.hex_58.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsConstituentOfIsBlockSum
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsConstituentOfIsBlockSum
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:19:14.178063+00:00
-- url     : https://prove2.me/theorems/58909582-6484-5c04-963b-b330f82983ca
-- title:
--   Is Constituent Of Is Block Sum
-- statement:
--   Definitions and structural lemmas for Is Constituent Of Is Block Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsConstituentOfIsBlockSum.lean

import Mathlib
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_c6.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockJumpCount
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_b8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockCharactersCrystallineOfRules
import Definitions.hex_9e.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysInclusion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.PtCore
namespace GlobalTheory.ChiOneEnl
open GlobalTheory.IndefiniteRowSideFullHecke
end GlobalTheory.ChiOneEnl
end


