-- Prove2me | Definitions.hex_03.hex_5d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_CoeNeTo6
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_CoeNeTo6
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:42:30.429386+00:00
-- url     : https://prove2.me/theorems/035da569-aa70-526b-bc3a-a3a2eba7bdfc
-- title:
--   Coe Ne To6
-- statement:
--   Definitions and structural lemmas for Coe Ne To6, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/LocalComparison/CoeNeTo6.lean

import Definitions.hex_af.hex_9d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_CoeTo1
import Theorems.hex_aa.hex_76.Thm_UpperTheory_Lit_Cmp_locTied6
import Theorems.hex_e1.hex_13.Thm_UpperTheory_Lit_Cmp_locTied_of6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
instance UpperTheory.Lit.Cmp.coeNeTo6 {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} :
    CoeTail (Nonempty (LocTied l P AI)) (Nonempty (LocTied6 l P AI)) := ⟨UpperTheory.Lit.Cmp.locTied6 l P AI⟩
instance UpperTheory.Lit.Cmp.coeNeTo1 {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} :
    CoeTail (Nonempty (LocTied6 l P AI)) (Nonempty (LocTied l P AI)) := ⟨UpperTheory.Lit.Cmp.locTied_of6 l P AI⟩


