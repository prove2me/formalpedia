-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.HeightGrowth.adicAbv_absNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:07:30.126323+00:00
-- url     : https://prove2.me/submissions/a46c537d-2765-4b85-a3de-08298128cb12

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_79.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_LeftInv
import Definitions.hex_bb.hex_94.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Counting
import Definitions.hex_dd.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PGrowth
import Theorems.hex_a7.hex_c4.Thm_PositivityTheory_Rg_BcB_CG_HeightGrowth_adicAbv_eq_zpow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.HeightGrowth
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.CG.HeightGrowth
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) :
    NumberField.HeightOneSpectrum.adicAbv E w ((Ideal.absNorm w.asIdeal : ℕ) : E) ≤
      ((Ideal.absNorm w.asIdeal : ℕ) : ℝ)⁻¹ := by
  set N := Ideal.absNorm w.asIdeal
  have hN1 : 1 < N := HeightOneSpectrum.one_lt_absNorm w
  have hmem : ((N : ℕ) : 𝓞 E) ∈ w.asIdeal := Ideal.absNorm_mem _
  have hlt := (FinitePlace.norm_lt_one_iff_mem E w _).2 hmem
  rw [FinitePlace.norm_embedding, map_natCast] at hlt
  have hne : ((N : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨z, hz⟩ := adicAbv_eq_zpow w hne
  rw [hz] at hlt ⊢
  have hN : (1 : ℝ) < N := by exact_mod_cast hN1
  have hz0 : z < 0 := by
    by_contra h
    push_neg at h
    exact absurd hlt (not_lt.2 (one_le_zpow₀ hN.le h))
  calc (N : ℝ) ^ z ≤ (N : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hN.le (by omega)
    _ = _ := zpow_neg_one _
end PositivityTheory.Rg.BcB.CG.HeightGrowth
