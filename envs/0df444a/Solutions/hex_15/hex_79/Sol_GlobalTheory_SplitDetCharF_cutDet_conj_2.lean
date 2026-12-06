-- Prove2me | solution 2 for GlobalTheory.SplitDetCharF.cutDet_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:47:09.611191+00:00
-- url     : https://prove2.me/submissions/5b8b2f4d-30f6-4f7a-9d0f-34a1aee05642

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_73.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebra
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
import Theorems.hex_b9.hex_7c.Thm_GlobalTheory_SplitDetCharF_cut_mul
import Theorems.hex_33.hex_a4.Thm_GlobalTheory_SplitDetCharF_det_mul_conj
import Theorems.hex_56.hex_50.Thm_GlobalTheory_SplitDetCharF_cutDet_val
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_SplitDetCharF_det_supp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
theorem _root_.solution (hJ : IsHermND σ J) (ε : AEF F E) (h1 : ε * ε = ε) {e : AEF F E} (he : e * e = e)
    (a1 : ε * e = 0) (a2 : ε * cAF σ e = cAF σ e) {g : GAF σ J} {x : (AEF F E)ˣ} (hg : SuppAtF σ e J g)
    (hx : IsDetAtF σ e J g x) : (cutDet σ J ε h1 g : AEF F E) * cAF σ x = 1 := by
  have hx' : (x : AEF F E) = e * (mtF σ J g).det + (1 - e) := hx
  have e2 : cAF σ e * cAF σ e = cAF σ e := by rw [← RingHom.map_mul, he]
  have e5 : cAF σ x = cAF σ e * cAF σ (mtF σ J g).det + (1 - cAF σ e) := by
    rw [hx', RingHom.map_add, RingHom.map_mul, RingHom.map_sub, RingHom.map_one]
  rw [cutDet_val, e5]
  exact cut_mul e2 a1 a2 (det_supp hg) (det_mul_conj hJ g)
end GlobalTheory.SplitDetCharF
