-- Prove2me | solution 2 for GlobalTheory.SobLoc.adj_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:45:18.842311+00:00
-- url     : https://prove2.me/submissions/a39e6247-2988-4a32-a99f-652c118567ae

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_e3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIteratedOneParameterSubgroups
import Definitions.hex_19.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralLeOfExpandingStatement
import Definitions.hex_c2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeMulSetIntegralImage2OfForallLeStatement
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupSecondKindCoordinatesNearOneStatement
import Definitions.hex_ca.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevIteratedOneParameterSubgroupsWordsStatement
import Definitions.hex_d0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSobolevInequalityAdelicUnitary
import Theorems.hex_a4.hex_52.Thm_GlobalTheory_SobLoc_adj_apply
import Theorems.hex_a3.hex_33.Thm_GlobalTheory_AutFunCompare_adj_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SobLoc
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.SobLoc
theorem _root_.solution {Hm : ι → Mt n} (hd : ∀ τ, (Hm τ).det ≠ 0) {u : ι → Mt n} (hu : u ∈ UG Hm) :
    adj Hm u * u = 1 ∧ u * adj Hm u = 1 := by
  have h : ∀ τ, adj Hm u τ * u τ = 1 := fun τ => by
    have h1 : (u τ)ᴴ * Hm τ * u τ = Hm τ := hu τ
    rw [adj_apply, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (u τ)ᴴ, h1,
      Matrix.nonsing_inv_mul _ (hd τ).isUnit]
  exact ⟨funext h, funext fun τ => mul_eq_one_comm.1 (h τ)⟩
end GlobalTheory.SobLoc
