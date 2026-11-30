-- Prove2me | Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T16:47:27.678047+00:00
-- url     : https://prove2.me/theorems/f5f9140b-6540-50b5-a8da-356ec975e5bb
-- title:
--   Character Finite Level Zero Of Forms
-- statement:
--   Definitions and structural lemmas for Character Finite Level Zero Of Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/CharacterFiniteLevelZeroOfForms.lean

import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
namespace Formalism.L2.Forms
open Formalism.BasicNotions
end Formalism.L2.Forms
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms
def ChiFin0 {D : D7} {u : D.what₂.Word} (T : Forms0 D u) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ i (hi : i ≤ D.R.m) (h0 : i = 0) (x : (T.cls i hi h0).lev.U),
    (((T.cls i hi h0).lev.chi x : ℂˣ) : ℂ) ^ n = 1 ∧
      ∃ r : D.what₂.LL, D.what₂.embLL r = (((T.cls i hi h0).lev.chi x : ℂˣ) : ℂ)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
end


