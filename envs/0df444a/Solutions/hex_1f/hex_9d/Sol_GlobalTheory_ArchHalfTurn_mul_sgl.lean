-- Prove2me | solution 1 for GlobalTheory.ArchHalfTurn.mul_sgl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:38:55.223836+00:00
-- url     : https://prove2.me/submissions/38673429-88a6-4f9c-9a09-4085d7ff0d1e

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_ed.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCharacterMinusOne
import Theorems.hex_4a.hex_12.Thm_GlobalTheory_ArchHalfTurn_sgl_apply_self
import Theorems.hex_4e.hex_2c.Thm_GlobalTheory_ArchHalfTurn_sgl_apply_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchHalfTurn
namespace GlobalTheory.ArchHalfTurn
theorem _root_.solution {F : Type} [Field F] (y : InfiniteAdeleRing F) (v : InfinitePlace F) (c : v.Completion) :
    y * sgl v c = sgl v (y v * c) := by
  funext w
  show y w * sgl v c w = sgl v (y v * c) w
  by_cases h : w = v
  · subst h; rw [sgl_apply_self, sgl_apply_self]
  · rw [sgl_apply_ne _ h, sgl_apply_ne _ h, mul_zero]
end GlobalTheory.ArchHalfTurn
