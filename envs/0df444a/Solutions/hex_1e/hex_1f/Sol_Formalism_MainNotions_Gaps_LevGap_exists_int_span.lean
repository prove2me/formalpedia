-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.exists_int_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:04:37.734221+00:00
-- url     : https://prove2.me/submissions/17ec45ab-6075-4351-86d7-2c3756c3cecd

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8d.hex_ca.Thm_Formalism_UG_P_sf_den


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
theorem _root_.solution : ∃ e : Fin (Module.finrank F E) → 𝓞 E,
    Submodule.span F (Set.range fun l => algebraMap (𝓞 E) E (e l)) = ⊤ := by
  set b := Module.finBasis F E
  obtain ⟨d, hd, -, hdi⟩ := Formalism.UG.P.sf_den (fun l => b l)
  refine ⟨fun l => ⟨d * b l, hdi l⟩, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ l, b.repr (d⁻¹ * x) l • (d * b l) := by
    simp_rw [← mul_smul_comm]
    rw [← Finset.mul_sum, b.sum_repr, mul_inv_cancel_left₀ hd]
  rw [hx]
  exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
end Formalism.MainNotions.Gaps.LevGap
