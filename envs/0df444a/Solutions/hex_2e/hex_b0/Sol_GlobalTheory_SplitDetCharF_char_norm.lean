-- Prove2me | solution 1 for GlobalTheory.SplitDetCharF.char_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:04:33.559053+00:00
-- url     : https://prove2.me/submissions/130fdba0-ed9a-45d4-800e-fd587ba2442b

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_73.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebra
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
import Theorems.hex_0c.hex_7d.Thm_GlobalTheory_SplitDetCharF_algebraMap_norm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_48.hex_7a.Thm_GlobalTheory_WeilM_IsQuad_algebraMap_norm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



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
theorem _root_.solution (hc : IsCMExt F E σ) {χ : (AEF F E)ˣ →* Circle} {m : ℕ} (h : ResEtaF χ m) (x x' : (AEF F E)ˣ)
    (hx : (x' : AEF F E) = cAF σ x) : χ x * χ x' = 1 := by
  obtain ⟨⟨η, hη⟩, h1⟩ := h
  have e : x * x' = idFF F E (Units.map (Algebra.norm (AF F) : AEF F E →* AF F) x) := by
    refine Units.ext ?_
    rw [Units.val_mul, hx]
    exact (algebraMap_norm hc (x : AEF F E)).symm
  rw [← map_mul, e, h1 η hη, hη.2.2.1 x, one_pow]
end GlobalTheory.SplitDetCharF
