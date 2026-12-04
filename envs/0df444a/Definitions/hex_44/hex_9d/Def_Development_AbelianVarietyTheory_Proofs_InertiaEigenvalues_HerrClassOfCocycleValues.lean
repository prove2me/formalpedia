-- Prove2me | Definitions.hex_44.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrClassOfCocycleValues
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrClassOfCocycleValues
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T14:17:39.911736+00:00
-- url     : https://prove2.me/theorems/449d9073-dbcb-5776-8a4f-ef66942c4d42
-- title:
--   Herr Class Of Cocycle Values
-- statement:
--   Definitions and structural lemmas for Herr Class Of Cocycle Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HerrClassOfCocycleValues.lean

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictJumps
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.CrystallineBase
namespace GlobalTheory.NL.HerrClassUniq
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.NL.HerrClassUniq


