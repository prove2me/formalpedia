-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.levg_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:15:19.473948+00:00
-- url     : https://prove2.me/submissions/39b944e6-752f-42b9-bc52-c2372e3cacb0

import Mathlib
import Definitions.hex_a3.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsOfGrading
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ba.hex_24.Thm_Formalism_MainNotions_CrystallineLiftingInputs_v_padicInt
import Theorems.hex_4d.hex_a8.Thm_Formalism_MainNotions_RamifiedCoefficientChains_natCast_le_withTop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution {l : ℕ} [Fact l.Prime] (P : LocPrime l) (H : LocHW l P) (K LL : FinExt l)
    (hg : Good K 1 LL) :
    ∃ z : ℤ_[l], (((H.W K 1 LL hg).χΓ (H.W K 1 LL hg).gam : (↥(OL LL))ˣ) : ↥(OL LL)) =
      algebraMap ℤ_[l] ↥(OL LL) z ∧ (((P.PD K).p : ℕ) : ℤ_[l]) ∣ z - 1 := by
  have hp : (P.PD K).p = l := P.PD_p K
  have hs : (H.W K 1 LL hg).s = 1 := H.W_s K 1 LL hg
  obtain ⟨g, hgg⟩ := (H.W K 1 LL hg).resΓ_onto (H.W K 1 LL hg).gam
  have hχ := (H.W K 1 LL hg).χΓ_res g
  rw [hgg] at hχ
  have hint : IsIntegral ℤ_[l] (algebraMap ℚ_[l] ↥LL.1 ((P.PD K).χ g : ℚ_[l])) := by
    rw [← hχ]
    exact (((H.W K 1 LL hg).χΓ (H.W K 1 LL hg).gam : (↥(OL LL))ˣ) : ↥(OL LL)).2
  have hint' : IsIntegral ℤ_[l] ((P.PD K).χ g : ℚ_[l]) :=
    (isIntegral_algebraMap_iff (algebraMap ℚ_[l] ↥LL.1).injective).1 hint
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint'
  have hzLL : algebraMap ℤ_[l] ↥LL.1 z = algebraMap ↥(OL LL) ↥LL.1
      (((H.W K 1 LL hg).χΓ (H.W K 1 LL hg).gam : (↥(OL LL))ˣ) : ↥(OL LL)) := by
    rw [hχ, ← hz, ← IsScalarTower.algebraMap_apply]
  refine ⟨z, ?_, ?_⟩
  · apply Subtype.val_injective
    exact hzLL.symm
  · have hgen := (H.W K 1 LL hg).gam_gen
    rw [hs, ← hzLL] at hgen
    have hz1 : z - 1 ≠ 0 := by
      intro h0
      have : algebraMap ℤ_[l] ↥LL.1 z - 1 = 0 := by
        rw [← map_one (algebraMap ℤ_[l] ↥LL.1), ← map_sub, h0, map_zero]
      rw [this, AddValuation.map_zero] at hgen
      exact WithTop.top_ne_natCast 1 hgen
    have hval : (z - 1).valuation = 1 := by
      have h1 := Formalism.MainNotions.CrystallineLiftingInputs.v_padicInt P LL (z - 1) hz1
      rw [map_sub, map_one, hgen] at h1
      exact le_antisymm (Formalism.MainNotions.RamifiedCoefficientChains.natCast_le_withTop h1.ge) (Formalism.MainNotions.RamifiedCoefficientChains.natCast_le_withTop h1.le)
    have e := PadicInt.unitCoeff_spec hz1
    rw [hval, pow_one] at e
    rw [hp]
    exact ⟨_, by rw [e, mul_comm]⟩
end Formalism.MainNotions.UnusedSlot80
