-- Prove2me | Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
-- name    : Formalism_LocalToGlobal_GlobalTheory_DivPassageP
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T07:47:19.51615+00:00
-- url     : https://prove2.me/theorems/92d3be7c-4e92-5ccf-9796-bbdd9e84146a
-- title:
--   Div Passage P
-- statement:
--   Definitions and structural lemmas for Div Passage P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/DivPassageP.lean

import Definitions.hex_71.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassage
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_07.hex_41.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Transfer
import Definitions.hex_b2.hex_dd.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MapScale
import Definitions.hex_0c.hex_80.Def_Lemmata_GeneralBFactThirdAlt_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.L2.Indef
section SlopeTestRemainingChoices
variable {K : Type} [Field K] [NumberField K]
namespace LevelAmb
variable [StarRing K] {D0 D1 : ℕ} (A : LevelAmb K D0 D1)
end LevelAmb
end SlopeTestRemainingChoices
section Trivial
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
def trivAmb (S : IndefData Df) : LevelAmb K S.D S.D where
  Dg := S.D
  Xg := S.XE
  Rg := S.RR
  ep0 := 1
  ep1 := 1
  S := Unit
  fS := inferInstance
  es := fun _ => 1
  nS := fun _ => 1
  nbar := 1
  G := 1
  h0 := 1
  h1 := 1
  ι0 := 1
  ι1 := 1
end Trivial
end Formalism.L2.GlobalTheoryTheory.DivPassage


