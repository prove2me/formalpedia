-- Prove2me | solution 2 for GlobalTheory.SplitDetCharF.det_mul_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:45:29.662925+00:00
-- url     : https://prove2.me/submissions/6ef928e5-8616-48b9-ab5d-d4db6fcd7034

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_73.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebra
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.SplitDetCharF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.SplitDetCharF
theorem _root_.solution (hJ : IsHermND σ J) (g : GAF σ J) :
    (mtF σ J g).det * cAF σ (mtF σ J g).det = 1 := by
  have h : Formalism.UG.cT (sigR (AF F) σ) (mtF σ J g) * JR (F := F) (AF F) J * mtF σ J g = JR (F := F) (AF F) J := g.2
  have hu : IsUnit (JR (F := F) (AF F) J).det := by
    have := ((Ne.isUnit hJ.2).map (inclR (F := F) (AF F)))
    rwa [RingHom.map_det] at this
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Formalism.UG.cT, Matrix.det_transpose, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det] at h2
  refine hu.mul_left_cancel ?_
  change (JR (F := F) (AF F) J).det * ((mtF σ J g).det * sigR (AF F) σ (mtF σ J g).det) = _
  linear_combination h2
end GlobalTheory.SplitDetCharF
