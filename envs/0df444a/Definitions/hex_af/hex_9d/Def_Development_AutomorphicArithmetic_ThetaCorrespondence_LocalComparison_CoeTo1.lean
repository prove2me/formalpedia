-- Prove2me | Definitions.hex_af.hex_9d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_CoeTo1
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_CoeTo1
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:09:53.57798+00:00
-- url     : https://prove2.me/theorems/af9d0fbb-6db5-5281-8faf-cbe6d9fd454d
-- title:
--   Coe To1
-- statement:
--   Definitions and structural lemmas for Coe To1, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/LocalComparison/CoeTo1.lean

import Definitions.hex_44.hex_20.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_LocTied6
import Definitions.hex_91.hex_f6.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_LocTiedOf6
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
noncomputable section
open Formalism.BasicNotions
def Formalism.BasicNotions.LocTied.to6 {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI) : LocTied6 l P AI :=
  Classical.choice (UpperTheory.Lit.Cmp.locTied6 l P AI ⟨T⟩)
def Formalism.BasicNotions.LocTied6.to1 {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (T : LocTied6 l P AI) : LocTied l P AI :=
  Classical.choice (UpperTheory.Lit.Cmp.locTied_of6 l P AI ⟨T⟩)
instance UpperTheory.Lit.Cmp.coeTo6 {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} :
    CoeTail (LocTied l P AI) (LocTied6 l P AI) := ⟨LocTied.to6⟩
instance UpperTheory.Lit.Cmp.coeTo1 {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} :
    CoeTail (LocTied6 l P AI) (LocTied l P AI) := ⟨LocTied6.to1⟩
end


