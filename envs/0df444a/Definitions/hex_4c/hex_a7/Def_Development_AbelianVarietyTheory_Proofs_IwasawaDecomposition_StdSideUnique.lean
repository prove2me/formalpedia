-- Prove2me | Definitions.hex_4c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdSideUnique
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdSideUnique
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:34:08.10308+00:00
-- url     : https://prove2.me/theorems/4ca739b9-9753-5dda-bc96-d00078231fc7
-- title:
--   Std Side Unique
-- statement:
--   Definitions and structural lemmas for Std Side Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StdSideUnique.lean

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Col Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.StdUnique
variable {D : D7} {V : HSp D} (c : CoefA V) (hc : c.Is)
include hc
omit hc
end GlobalTheory.Mem.StdUnique
end


