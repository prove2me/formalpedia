-- Prove2me | Definitions.hex_3e.hex_ac.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_UnramifiedTwist
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_UnramifiedTwist
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T09:50:02.094821+00:00
-- url     : https://prove2.me/theorems/3eac4389-7637-50b3-89f7-6adbb8012709
-- title:
--   Unramified Twist
-- statement:
--   Definitions and structural lemmas for Unramified Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/UnramifiedTwist.lean

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
namespace UpperTheory.TNZ
namespace UnramifiedTwist
end UnramifiedTwist
end UpperTheory.TNZ


