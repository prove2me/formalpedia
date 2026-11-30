-- Prove2me | Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeIsRootOfSimpleRootPointedEtaleNbhd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeIsRootOfSimpleRootPointedEtaleNbhd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:43:21.486764+00:00
-- url     : https://prove2.me/theorems/e8697017-94d9-5aa1-abaa-f57e131b176b
-- title:
--   Exists Le Is Root Of Simple Root Pointed Etale Nbhd
-- statement:
--   Definitions and structural lemmas for Exists Le Is Root Of Simple Root Pointed Etale Nbhd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeIsRootOfSimpleRootPointedEtaleNbhd.lean

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_ab.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveResidueCompEtaleHenselian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
noncomputable section
namespace GlobalTheory.Henselisation
namespace StageHensel
variable {R : Type} [CommRing R] [IsLocalRing R]
end StageHensel
end GlobalTheory.Henselisation
end


