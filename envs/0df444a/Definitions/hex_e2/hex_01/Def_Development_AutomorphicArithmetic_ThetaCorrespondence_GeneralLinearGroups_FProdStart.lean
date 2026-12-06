-- Prove2me | Definitions.hex_e2.hex_01.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FProdStart
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FProdStart
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T23:09:30.607686+00:00
-- url     : https://prove2.me/theorems/e201ccc8-50c8-5b1c-bf7b-45d9016c0ee2
-- title:
--   FProd Start
-- statement:
--   Definitions and structural lemmas for FProd Start, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/FProdStart.lean

import Mathlib
import Definitions.hex_3b.hex_85.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FirstIn
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_69.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleOfClsGLEqSingle
import Definitions.hex_13.hex_5c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FZfirst
import Definitions.hex_98.hex_04.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FFirstProd
import Definitions.hex_f1.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FRedUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas UpperTheory.Lit.Red
section
open GlobalTheory.LocGL.SupportRing
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end


