-- Prove2me | Definitions.hex_c7.hex_27.Def_Development_AutomorphicArithmetic_CharacterBoxes_DivinNOfHypV
-- name    : Development_AutomorphicArithmetic_CharacterBoxes_DivinNOfHypV
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:04:47.632436+00:00
-- url     : https://prove2.me/theorems/c7272110-259b-5b8a-af53-7f5d16447cf0
-- title:
--   Divin NOf Hyp V
-- statement:
--   Definitions and structural lemmas for Divin NOf Hyp V, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/DivinNOfHypV.lean

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_80.hex_ef.Def_Development_AutomorphicArithmetic_CharacterBoxes_ExistsPageN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.Top
open Formalism.BasicNotions Formalism.MainNotions
def HypV {eps : ℝ} (Fm : FamCore eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, VVle (Fm.D x i).host.E (Fm.D x i).R.t (Real.sqrt (Fm.L x i).sc.b)
def FamilyClassConnected (ℰ : FamClass) : Prop :=
  ∃ eD eL ε₁ : ℝ, 0 < ε₁ ∧ ∀ eps : ℝ, 0 < eps → eps < ε₁ →
    ∃ Fm : FamP eps, ℰ Fm ∧ ∃ K cHH eK CL x0 : ℝ, ∀ x ≥ x0, x ∈ Fm.Win → ChainTied Fm eD eL K cHH eK CL x
end UpperTheory.Top
end


