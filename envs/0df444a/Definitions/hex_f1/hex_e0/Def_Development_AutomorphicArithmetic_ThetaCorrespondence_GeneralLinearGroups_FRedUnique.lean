-- Prove2me | Definitions.hex_f1.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FRedUnique
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FRedUnique
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T20:06:27.119458+00:00
-- url     : https://prove2.me/theorems/f1e0f2fc-9d91-5cf2-a32b-4bda1a65c0b6
-- title:
--   FRed Unique
-- statement:
--   Definitions and structural lemmas for FRed Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/FRedUnique.lean

import Mathlib
import Definitions.hex_3b.hex_85.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FirstIn
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_ab.hex_6e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FDecompL
import Definitions.hex_66.hex_c3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_ParIndSingle
import Definitions.hex_bc.hex_4d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FMultOne
import Definitions.hex_7b.hex_86.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FSocle
import Definitions.hex_7d.hex_ee.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas UpperTheory.Lit.Red
namespace UpperTheory.Lit.Full.RedU
universe u v w
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end UpperTheory.Lit.Full.RedU


