-- Prove2me | Definitions.hex_92.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiGroupHaarIsMulRightInvariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiGroupHaarIsMulRightInvariantStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T06:56:12.6487+00:00
-- url     : https://prove2.me/theorems/92b707cc-470b-5dde-b08a-45b1b5d80ef7
-- title:
--   Fourier Jacobi Group Haar Is Mul Right Invariant Statement
-- statement:
--   Definitions and structural lemmas for Fourier Jacobi Group Haar Is Mul Right Invariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierJacobiGroupHaarIsMulRightInvariantStatement.lean

import Mathlib
import Definitions.hex_cc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiGroupHaarIsMulRightInvariant
import Definitions.hex_37.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLastX
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar


