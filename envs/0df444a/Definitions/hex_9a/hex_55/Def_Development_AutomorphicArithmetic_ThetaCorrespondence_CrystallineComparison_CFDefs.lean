-- Prove2me | Definitions.hex_9a.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFDefs
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFDefs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:51:07.360611+00:00
-- url     : https://prove2.me/theorems/9a558b29-697a-5e3a-b084-789ca9d80ca8
-- title:
--   CFDefs
-- statement:
--   Definitions and structural lemmas for CFDefs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/CFDefs.lean

import Definitions.hex_81.hex_4f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_ZD
import Definitions.hex_48.hex_32.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_InclDone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.CmpTie
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
def castCrystalline (l : ℕ) [Fact l.Prime] : Per.Bcris l ≃+* Reformulated.AutPerF.Bcris l (Cmp6.OC l) := RingEquiv.refl _
def castDeRham (l : ℕ) [Fact l.Prime] : Per.BdR l ≃+* Reformulated.AutPerF.BdR l (Cmp6.OC l) := RingEquiv.refl _
def castDeRhamPlus (l : ℕ) [Fact l.Prime] : Per.BdRp l ≃+* Reformulated.AutPerF.BdRPlus l (Cmp6.OC l) := RingEquiv.refl _
abbrev equivCrystalline (l : ℕ) [Fact l.Prime] : Per.Bcris l ≃+* Per6.Bcris l := (castCrystalline l).trans (Cmp6.cBc l)
abbrev equivDeRham (l : ℕ) [Fact l.Prime] : Per.BdR l ≃+* Per6.BdR l := (castDeRham l).trans (Cmp6.cD l)
abbrev equivDeRhamPlus (l : ℕ) [Fact l.Prime] : Per.BdRp l ≃+* Per6.BdRp l := (castDeRhamPlus l).trans (Cmp6.cP l)
end Formalism.BasicNotions.CmpTie


