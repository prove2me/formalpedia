-- Prove2me | Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:50:36.843184+00:00
-- url     : https://prove2.me/theorems/b1576e15-76f7-468f-b79f-ba535fec3bd0
-- title:
--   Has Sat At Const One
-- statement:
--   Definitions and structural lemmas for Has Sat At Const One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSatAtConstOne.lean

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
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
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.Mem.Chr GlobalTheory.LFun
namespace GlobalTheory.UnitaryBC
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
end GlobalTheory.UnitaryBC
end


