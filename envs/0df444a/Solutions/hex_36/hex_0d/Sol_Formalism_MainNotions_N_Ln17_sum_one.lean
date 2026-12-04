-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln17.sum_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:45:59.360519+00:00
-- url     : https://prove2.me/submissions/b999c136-4ce0-4097-96a3-b02ca8030a79

import Mathlib
import Definitions.hex_33.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGaloisExtendingAlgHom
import Definitions.hex_3c.hex_a8.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcPropositionAlternative
import Definitions.hex_5a.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LiftsAtThickLetterType
import Definitions.hex_cd.hex_87.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcSetupTheorem
import Definitions.hex_22.hex_0d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLengthBoundTheorem
import Definitions.hex_64.hex_4a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CocycleClassesExponent
import Definitions.hex_83.hex_57.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SumPadicValIntWindowLe
import Definitions.hex_f3.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLenLeOneOfNoThick
import Definitions.hex_65.hex_a1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_JumpsOfSurjectiveLatticeMap
import Definitions.hex_33.hex_f7.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsAdicCompleteOfIdealPowLe
import Definitions.hex_65.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcStructuresThreeHold
import Definitions.hex_f1.hex_0d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LogbHBNonneg
import Theorems.hex_72.hex_28.Thm_Formalism_MainNotions_N_Ln17_sumOneW
import Theorems.hex_d7.hex_15.Thm_Formalism_MainNotions_N_Ln17_coresAt
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_ca.hex_77.Thm_Formalism_MainNotions_N_Ln17_isAdicComplete_integers_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Module
open Formalism.MainNotions.N.FrobeniusPowerSeries (LiftsAt InFF InLpp)
variable (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
namespace Formalism.MainNotions.N.Ln17
theorem _root_.solution {CR CA CB CK : ℝ} (hU : AdmBoundsB D HW F Cm CR CA CB CK) (hJ : UsedJ D HW F)
    (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hG : Good K 1 LL) (hK : CaseA K LL)
    [NeZero (Module.finrank ℚ_[l] ↥(K0 K))] [Fintype (↥K.1 →ₐ[ℚ_[l]] ↥LL.1)]
    (T₁ T₂ : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (f : LatHom T₁.L T₂.L) (b w S η m : ℕ)
    (up : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Bool) (size Mi hi : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ℕ)
    (hB : HypB ((D.loc l).PD K) ((HW l).W K 1 LL hG) T₁ T₂ f b w S η m up size Mi hi)
    (R : ℕ) (hR : 1 ≤ R) (hOne : One b η R up size) :
    ∃ (e : ℕ) (Z : Finset (↥(GK K) → T₂.V)),
      (e : ℝ) ≤ 18 * Sg l b w S η size + 3 * (R : ℝ) ^ 2 * ((S : ℝ) + 1 +
        Real.logb l (2 * (Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size : ℝ))) + 1 ∧
      Z.card ≤ (R + 1) * Module.finrank ℚ_[l] ↥(K0 K) * m ∧ (∀ z ∈ Z, z ∈ latticeFiniteCocycles ((D.loc l).PD K) T₂.L) ∧
      ExpIn ((D.loc l).PD K) f Z e := by
  have hp : ((D.loc l).PD K).p = l := (D.loc l).PD_p K
  have hl : 11 ≤ l := by
    have h11 := hB.1
    rwa [hp] at h11
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal ↥(OL LL)) ↥(OL LL) := isAdicComplete_integers_local l LL
  have h := sumOneW ((HW l).W K 1 LL hG) (coresAt D HW F Cm hU hJ l K LL hG hK hl) f hB R hR hOne
  rw [hp] at h
  exact h
end Formalism.MainNotions.N.Ln17
