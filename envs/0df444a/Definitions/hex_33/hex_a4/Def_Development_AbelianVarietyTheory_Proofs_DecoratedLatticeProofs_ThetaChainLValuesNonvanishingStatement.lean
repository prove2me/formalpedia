-- Prove2me | Definitions.hex_33.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainLValuesNonvanishingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainLValuesNonvanishingStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T18:20:21.920481+00:00
-- url     : https://prove2.me/theorems/33a44c9e-94b9-513e-9a2f-d7b1e44fbae3
-- title:
--   Theta Chain LValues Nonvanishing Statement
-- statement:
--   Definitions and structural lemmas for Theta Chain LValues Nonvanishing Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainLValuesNonvanishingStatement.lean

import Mathlib
import Definitions.hex_d1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainLValuesNonvanishing
import Definitions.hex_72.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ParBoundW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar


