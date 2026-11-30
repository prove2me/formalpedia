-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.DecInf.exists_near_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:46:05.942199+00:00
-- url     : https://prove2.me/submissions/176e0df6-92d2-4eb3-8594-b8410aa5dec7

import Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_64.hex_05.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_KernelCondition
import Definitions.hex_68.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_KFiniteVectorsInGeneratedSubmodule
import Definitions.hex_43.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_ExistsNearSmooth
import Theorems.hex_80.hex_ba.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_exists_kfin_near
import Theorems.hex_40.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_kfin_mem_genSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.DecInf
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
    {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {v₀ : T.V}
    (hlam : S7.IsHCParam lam) (hgap : StdGap ε lam) (hP : IsPsiFor ε lam T Ψ) (hv₀ : v₀ ≠ 0)
    (Ws : List (List (Matrix (Fin n) (Fin n) ℂ))) (hWs : ∀ w ∈ Ws, ∀ X ∈ w, inG ε X)
    (u : Hlam ε Ψ v₀) (hu : IsSmoothVecU ε (sigLam ε Ψ v₀) u) {e : ℝ} (he : 0 < e) :
    ∃ x ∈ genSub (smE ε (rreg ε)) (datumV ε Ψ v₀),
      ∃ hx : ((x : smD ε (rreg ε)) : L2 ε) ∈ Hlam ε Ψ v₀,
        nuJ (sigLam ε Ψ v₀) Ws (u - ⟨((x : smD ε (rreg ε)) : L2 ε), hx⟩) < e := by
  obtain ⟨x, hxK, hxe⟩ := exists_kfin_near hlam hgap hP hv₀ Ws hWs u hu he
  obtain ⟨y, hy, hyx⟩ := kfin_mem_genSub hlam hgap hP hv₀ x hxK
  have hyH : ((y : smD ε (rreg ε)) : L2 ε) ∈ Hlam ε Ψ v₀ := by rw [hyx]; exact x.2
  refine ⟨y, hy, hyH, ?_⟩
  have hxy : (⟨((y : smD ε (rreg ε)) : L2 ε), hyH⟩ : Hlam ε Ψ v₀) = x := Subtype.ext hyx
  rw [hxy]
  exact hxe
end ReciprocityTheory.ChartRestriction.DS.DecInf
