-- Prove2me | Definitions.hex_81.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDoubledLagrangianOfRationalUnitaryFrame
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDoubledLagrangianOfRationalUnitaryFrame
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T21:39:58.340955+00:00
-- url     : https://prove2.me/theorems/8146a25c-0181-51fc-8f03-9c852d22b932
-- title:
--   Exists Doubled Lagrangian Of Rational Unitary Frame
-- statement:
--   Definitions and structural lemmas for Exists Doubled Lagrangian Of Rational Unitary Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDoubledLagrangianOfRationalUnitaryFrame.lean

import Mathlib
import Definitions.hex_b3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameOfFst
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
open GlobalTheory.RawLift GlobalTheory.SWLagTerms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.SWLagTerms.LagrangianFrames
section Blocks
variable {K : Type} [Field K] [StarRing K] {n : Type} [Fintype n] [DecidableEq n]
end Blocks
section Blocks2
variable {K : Type} [Field K] [StarRing K] {n : Type} [Fintype n] [DecidableEq n]
end Blocks2
variable {D : D7}
end GlobalTheory.SWLagTerms.LagrangianFrames


