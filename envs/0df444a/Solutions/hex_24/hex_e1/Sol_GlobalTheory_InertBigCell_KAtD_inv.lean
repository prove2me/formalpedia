-- Prove2me | solution 1 for GlobalTheory.InertBigCell.KAtD_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:34:52.380072+00:00
-- url     : https://prove2.me/submissions/e1d03057-5cbf-40bf-89c7-7bd0309ed6b3

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_62.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToDoubledFirstFactorBigCellInertPlace
import Theorems.hex_12.hex_f5.Thm_GlobalTheory_InertBigCell_at_mul_left
import Theorems.hex_70.hex_d0.Thm_GlobalTheory_InertBigCell_at_neg
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertBigCell
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {d : ℕ} {W : Spc F E d} {v : Pl F}
open GlobalTheory.InertDbl
namespace GlobalTheory.InertBigCell
theorem _root_.solution {g : UD σ W} (hg : g ∈ KAtD σ W v) : g⁻¹ ∈ KAtD σ W v := by
  have e : matD g⁻¹ * matD g = 1 := (g.1).inv_val
  refine ⟨?_, fun z hz => ⟨(hg.2 z hz).2, by rw [inv_inv]; exact (hg.2 z hz).1⟩⟩
  rw [show matD g⁻¹ - 1 = -(matD g⁻¹ * (matD g - 1)) by rw [Matrix.mul_sub, e, Matrix.mul_one]; abel]
  exact at_neg (at_mul_left hg.1 _)
end GlobalTheory.InertBigCell
