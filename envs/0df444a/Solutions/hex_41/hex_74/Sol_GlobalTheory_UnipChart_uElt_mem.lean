-- Prove2me | solution 1 for GlobalTheory.UnipChart.uElt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:47:30.84521+00:00
-- url     : https://prove2.me/submissions/db2d79f9-fa26-428d-bf89-27f4c39c0cae

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinatesInverse
import Definitions.hex_3a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHyperbolicPlaneRestrictedForm
import Definitions.hex_af.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalCoordinateHomeomorph
import Theorems.hex_aa.hex_19.Thm_GlobalTheory_UnipChart_Hyp_u_x
import Theorems.hex_71.hex_0c.Thm_GlobalTheory_UnipChart_Hyp_u_i
import Theorems.hex_0b.hex_3c.Thm_GlobalTheory_UnipChart_mat_uElt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipChart
open GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.MatEq GlobalTheory.ThK.UnipDom.Inverse
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {d b : ℕ} {J : Matrix (Fin d) (Fin d) E} {J₁ : Matrix (Fin b) (Fin b) E} {H : Plane E d b}
namespace GlobalTheory.UnipChart
theorem _root_.solution {W : Spc F E d} (h : Hyp σ W.J J₁ H) (β : Fin b → AE F E) (c : AE F E)
    (hc : c + cA σ c = -fA σ J₁ β β) : uElt h β c hc ∈ unip σ W H := by
  refine Subgroup.subset_closure ⟨h.u_x β c, fun z => ⟨-fA σ W.J (incM F H.ι *ᵥ z) (incM F H.ι *ᵥ β), ?_⟩⟩
  rw [mat_uElt, h.u_i, neg_smul, sub_eq_add_neg]
end GlobalTheory.UnipChart
