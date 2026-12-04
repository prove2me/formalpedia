-- Prove2me | solution 1 for GlobalTheory.SplitDetCharF.cutDet_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:15:21.089809+00:00
-- url     : https://prove2.me/submissions/cabdb0c2-2dca-4ebc-adf2-dd5093406741

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_73.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebra
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
import Theorems.hex_1b.hex_3c.Thm_GlobalTheory_SplitDetCharF_cut_eq
import Theorems.hex_56.hex_50.Thm_GlobalTheory_SplitDetCharF_cutDet_val
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_SplitDetCharF_det_supp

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
theorem _root_.solution (ε : AEF F E) (h1 : ε * ε = ε) {e : AEF F E} (a1 : ε * e = e) (a2 : ε * cAF σ e = 0)
    {g : GAF σ J} {x : (AEF F E)ˣ} (hg : SuppAtF σ e J g) (hx : IsDetAtF σ e J g x) : cutDet σ J ε h1 g = x := by
  refine Units.ext ?_
  rw [cutDet_val, hx]
  exact cut_eq a1 a2 (det_supp hg)
end GlobalTheory.SplitDetCharF
