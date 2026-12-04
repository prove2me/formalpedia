-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.prV_comb_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:51:44.378867+00:00
-- url     : https://prove2.me/submissions/2ae00934-c36f-442a-a765-a85ac8d31434

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Theorems.hex_6c.hex_56.Thm_Formalism_MainNotions_Gaps_LevGap_comb_apply
import Theorems.hex_00.hex_f0.Thm_Formalism_MainNotions_Gaps_LevGap_tmul_mem_tensInt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d3.hex_4e.Thm_Formalism_UG_P_afsplit_prV_tmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
variable {E : Type} [Field E] [NumberField E] [Algebra F E]
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution {ι : Type} [Fintype ι] (e : ι → 𝓞 E) (a : ι → 𝔸) (ha : ∀ l, a l ∈ intAd F)
    (v : HeightOneSpectrum (𝓞 F)) :
    prV (E := E) v (comb 𝔸 (fun l => algebraMap (𝓞 E) E (e l)) a) ∈ intV E v := by
  rw [comb_apply, map_sum]
  refine sum_mem fun l _ => ?_
  rw [Formalism.UG.P.afsplit_prV_tmul]
  exact tmul_mem_tensInt _ (e l) (ha l v)
end Formalism.MainNotions.Gaps.LevGap
