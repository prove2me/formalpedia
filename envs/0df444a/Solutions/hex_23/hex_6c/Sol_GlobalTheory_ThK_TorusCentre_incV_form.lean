-- Prove2me | solution 1 for GlobalTheory.ThK.TorusCentre.incV_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:25:29.982727+00:00
-- url     : https://prove2.me/submissions/2dca9704-9ba2-4aca-88aa-63be1b289e59

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsSkew
import Theorems.hex_e5.hex_7e.Thm_GlobalTheory_ThK_TorusCentre_cA_incV
import Theorems.hex_34.hex_ed.Thm_GlobalTheory_ThK_TorusCentre_incM_mulVec
import Theorems.hex_98.hex_36.Thm_GlobalTheory_ThK_TorusCentre_incV_dot
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.TorusCentre
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.TorusCentre
theorem _root_.solution {d : ℕ} (J : Matrix (Fin d) (Fin d) E) (a b : Fin d → E) :
    incV F a ⬝ᵥ incM F J *ᵥ (fun i => (cA σ).toRingHom (incV F b i)) = inclR (F := F) (AF F) (form σ J a b) := by
  rw [cA_incV, incM_mulVec, incV_dot, form]
end GlobalTheory.ThK.TorusCentre
