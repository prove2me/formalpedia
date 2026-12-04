-- Prove2me | Definitions.hex_79.hex_23.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKName
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzKName
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T06:30:12.114485+00:00
-- url     : https://prove2.me/theorems/79238a4f-2a87-5817-805d-d91928dc351a
-- title:
--   Dz KName
-- statement:
--   Definitions and structural lemmas for Dz KName, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzKName.lean

import Mathlib
import Definitions.hex_1b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCuspidalCharacterOfRegularCharacterGLn
import Definitions.hex_cd.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GreenCuspidalCharsByRegularCharsProof
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial GlobalTheory.CuspGL
open scoped Classical
set_option linter.style.haveILetI false
noncomputable section
namespace DiscreteGroups.sglob.DzType.Kon
open GlobalTheory.GreenRegular
end DiscreteGroups.sglob.DzType.Kon


