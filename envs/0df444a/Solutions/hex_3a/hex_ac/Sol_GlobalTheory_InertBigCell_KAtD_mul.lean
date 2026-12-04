-- Prove2me | solution 1 for GlobalTheory.InertBigCell.KAtD_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:34:13.327506+00:00
-- url     : https://prove2.me/submissions/b67eb14d-a1c3-4400-95bc-799d3bc4f7b7

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_62.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToDoubledFirstFactorBigCellInertPlace
import Theorems.hex_13.hex_dc.Thm_GlobalTheory_InertBigCell_at_mul_right
import Theorems.hex_e4.hex_5a.Thm_GlobalTheory_InertBigCell_at_add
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
theorem _root_.solution {g h : UD σ W} (hg : g ∈ KAtD σ W v) (hh : h ∈ KAtD σ W v) : g * h ∈ KAtD σ W v := by
  have e1 : matD (g * h) = matD g * matD h := rfl
  have e2 : matD (g * h)⁻¹ = matD h⁻¹ * matD g⁻¹ := by rw [_root_.mul_inv_rev]; rfl
  refine ⟨?_, fun z hz => ?_⟩
  · rw [e1, show matD g * matD h - 1 = (matD g - 1) * matD h + (matD h - 1) by noncomm_ring]
    exact at_add (at_mul_right hg.1 _) hh.1
  · rw [e1, e2, ← mulVec_mulVec, ← mulVec_mulVec]
    exact ⟨(hg.2 _ (hh.2 z hz).1).1, (hh.2 _ (hg.2 z hz).2).2⟩
end GlobalTheory.InertBigCell
