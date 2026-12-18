-- Prove2me | Definitions.hex_e5.hex_90.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSumList
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSumList
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T09:54:05.535128+00:00
-- url     : https://prove2.me/theorems/e5906aa0-834b-5610-98e2-7a9276076431
-- title:
--   PSum List
-- statement:
--   Definitions and structural lemmas for PSum List, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSumList.lean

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
namespace P_sumList
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
end P_sumList
end UpperTheory.TNZ


