-- Prove2me | solution 1 for GlobalTheory.T.exists_adelicRep_extending_archimedeanSchwartzRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:29:14.196791+00:00
-- url     : https://prove2.me/submissions/4a9b49d8-2c61-4bac-8ccb-1e5f22ffe727

import Mathlib
import Definitions.hex_cd.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicRepExtendingArchimedeanSchwartzRep
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fc.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicRepExtendingArchimedeanSchwartzRepStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_27.hex_f4.Thm_GlobalTheory_SliceExt_exists_rep_pure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (G : Type) [Group G]
    (ρ : G →* (SInf F κ →L[ℂ] SInf F κ)),
    ∃ ω₀ : G →* Module.End ℂ ((κ → AF F) → ℂ), ∀ (g : G) (f : SInf F κ) (h : (κ → Af F) → ℂ),
      ω₀ g (pureA F f h) = pureA F (ρ g f) h := by
  first | exact @GlobalTheory.SliceExt.exists_rep_pure | exact GlobalTheory.SliceExt.exists_rep_pure | (intros; apply GlobalTheory.SliceExt.exists_rep_pure <;> assumption)
end _root_.GlobalTheory.T
