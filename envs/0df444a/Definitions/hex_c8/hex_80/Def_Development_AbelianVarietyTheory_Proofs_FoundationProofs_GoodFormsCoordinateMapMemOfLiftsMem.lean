-- Prove2me | Definitions.hex_c8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodFormsCoordinateMapMemOfLiftsMem
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodFormsCoordinateMapMemOfLiftsMem
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T16:47:25.924242+00:00
-- url     : https://prove2.me/theorems/c8801bf3-6d99-5b35-b3b7-e1292403faf3
-- title:
--   Good Forms Coordinate Map Mem Of Lifts Mem
-- statement:
--   Definitions and structural lemmas for Good Forms Coordinate Map Mem Of Lifts Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GoodFormsCoordinateMapMemOfLiftsMem.lean

import Mathlib
import Definitions.hex_27.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodLiftOnto
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EOpEqAsAlgebraHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Lev GlobalTheory.OnTies
open Formalism.IndefR.Mult Formalism.IndefR.Cx
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TraceIncl
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
end GlobalTheory.TraceIncl


