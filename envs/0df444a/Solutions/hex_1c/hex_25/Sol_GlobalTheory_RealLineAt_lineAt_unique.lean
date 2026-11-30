-- Prove2me | solution 1 for GlobalTheory.RealLineAt.lineAt_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:04:40.857171+00:00
-- url     : https://prove2.me/submissions/96f90b3a-0aae-48e1-a037-7a74970852c7

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_28.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealChartInfiniteAdelesCmType
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_RealLineAt_exists_inverse_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RealLineAt
namespace GlobalTheory.RealLineAt
theorem _root_.solution (D : D7) : LineAtUnique D := by
  intro θ hθ m n τ z L L' hL hL'
  obtain ⟨σ, hσ⟩ := exists_inverse_chart hθ
  refine AddMonoidHom.ext fun t => ?_
  funext i j
  refine sub_eq_zero.1 (hσ.ext _ ?_ fun τ' => ?_)
  · have e1 : finPart D (L t i j) = 0 := congrFun (congrFun (hL.2.1 t) i) j
    have e2 : finPart D (L' t i j) = 0 := congrFun (congrFun (hL'.2.1 t) i) j
    rw [RingHom.map_sub, e1, e2, sub_zero]
  · have e : θ τ' (infPart D (L t i j)) = θ τ' (infPart D (L' t i j)) :=
      congrFun (congrFun ((hL.2.2 t τ').trans (hL'.2.2 t τ').symm) i) j
    rw [RingHom.map_sub, RingHom.map_sub, e, sub_self]
end GlobalTheory.RealLineAt
