-- Prove2me | Definitions.hex_5d.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SubAdm
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SubAdm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:34:19.917842+00:00
-- url     : https://prove2.me/theorems/5df305a2-a32d-5d1a-98c3-d06515f0e812
-- title:
--   Sub Adm
-- statement:
--   Definitions and structural lemmas for Sub Adm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/SubAdm.lean

import Definitions.hex_d8.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_LocTower
import Definitions.hex_b6.hex_53.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_AdmCrys
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace UpperTheory.Gal.Seam
variable {l : ℕ} [Fact l.Prime]
end UpperTheory.Gal.Seam


