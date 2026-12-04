-- Prove2me | Definitions.hex_a6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCochainOfDeRhamCoboundary
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCochainOfDeRhamCoboundary
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:41:16.789112+00:00
-- url     : https://prove2.me/theorems/a6068cd4-a19a-5eda-8967-1729293b0c62
-- title:
--   Continuous Cochain Of De Rham Coboundary
-- statement:
--   Definitions and structural lemmas for Continuous Cochain Of De Rham Coboundary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCochainOfDeRhamCoboundary.lean

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_00.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalExactSequenceContinuityAllTheories
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst GlobalTheory.PMon TensorProduct Module
open scoped Formalism.Per
noncomputable section
open Formalism Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.ExpImage GlobalTheory.FundCont Filter Topology
namespace GlobalTheory.ContDR
end GlobalTheory.ContDR


