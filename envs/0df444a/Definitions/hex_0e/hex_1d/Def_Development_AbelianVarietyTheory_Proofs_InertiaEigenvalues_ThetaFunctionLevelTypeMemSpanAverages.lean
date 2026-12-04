-- Prove2me | Definitions.hex_0e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLevelTypeMemSpanAverages
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLevelTypeMemSpanAverages
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T21:08:54.709944+00:00
-- url     : https://prove2.me/theorems/0e1de4b6-6cb0-5970-8ec6-411cb331c870
-- title:
--   Theta Function Level Type Mem Span Averages
-- statement:
--   Definitions and structural lemmas for Theta Function Level Type Mem Span Averages, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaFunctionLevelTypeMemSpanAverages.lean

import Mathlib
import Definitions.hex_36.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisOAdd
import Definitions.hex_ef.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanKilledUnionAveragesStatement
import Definitions.hex_d1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MirabolicDetCharacterFunctionConjStatement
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
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
namespace GlobalTheory.DownLift.GenFinite.LiftOp
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
end GlobalTheory.DownLift.GenFinite.LiftOp
namespace GlobalTheory.DownLift.GenFinite
open LiftOp
end GlobalTheory.DownLift.GenFinite


