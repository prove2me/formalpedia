-- Prove2me | Definitions.hex_4e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurL2PairingRealFiniteTranslateStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurL2PairingRealFiniteTranslateStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T21:52:35.911723+00:00
-- url     : https://prove2.me/theorems/4e5f6b32-39a2-544b-8b49-463e87d428d2
-- title:
--   Schur L2 Pairing Real Finite Translate Statement
-- statement:
--   Definitions and structural lemmas for Schur L2 Pairing Real Finite Translate Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurL2PairingRealFiniteTranslateStatement.lean

import Mathlib
import Definitions.hex_fc.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurL2PairingRealFiniteTranslate
import Definitions.hex_eb.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwoMulRankWLt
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift


