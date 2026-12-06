-- Prove2me | solution 1 for GlobalTheory.WeilAdm.finIdem_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T00:09:10.573227+00:00
-- url     : https://prove2.me/submissions/8f271622-f71a-4501-9d93-e9078a9003cf

import Mathlib
import Definitions.hex_5d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedSpaceVecPairAsAdeles
import Definitions.hex_b7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleLinearEquivMapsOpenFiniteSubgroupToOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix ENNReal Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.WeilAdm

theorem solution (F : Type) [Field F] [NumberField F] (a : AdeleRing (𝓞 F) F) :
    finIdem F * a = (0, a.2) := by
  apply Prod.ext
  · show (0 : InfiniteAdeleRing F) * a.1 = 0; exact zero_mul _
  · show (1 : FiniteAdeleRing (𝓞 F) F) * a.2 = a.2; exact one_mul _
