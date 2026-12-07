-- Prove2me | solution 2 for GlobalTheory.PlaneLeviExt.T_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:22:55.671238+00:00
-- url     : https://prove2.me/submissions/b21e1672-e1e1-486a-bd21-5fccf750d4b7

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
import Theorems.hex_07.hex_f7.Thm_GlobalTheory_PlaneLeviExt_incM_mul
import Theorems.hex_df.hex_8c.Thm_GlobalTheory_PlaneLeviExt_coframe_mul_frame
import Theorems.hex_ce.hex_71.Thm_GlobalTheory_PlaneLeviExt_incM_one
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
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
noncomputable section
open GlobalTheory GlobalTheory.PlaneLeviExt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d d₁ : ℕ}
variable {hd : d = d₁ + 2} {H' : Plane E d d₁}
namespace GlobalTheory.PlaneLeviExt
theorem _root_.solution (hu : IsUnit (sq hd H')) : incM F (coframe hd H') * incM F (frame H') = 1 := by
  rw [← incM_mul, coframe_mul_frame hd H' hu, incM_one]
end GlobalTheory.PlaneLeviExt
