-- Prove2me | solution 1 for GlobalTheory.BCAllPlaces.allTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:46:25.376469+00:00
-- url     : https://prove2.me/submissions/953dc52e-16e5-4ffe-803d-aef221e4de53

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeE
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_20.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepBaseChangeTwist
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
noncomputable section
open GlobalTheory GlobalTheory.BCAllPlaces
open Formalism.MainNotions.SumRepresentations.At GlobalTheory.TwistLG GlobalTheory.BCGal
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N) (i : N.Loc)
namespace GlobalTheory.BCAllPlaces
theorem _root_.solution (hGal : TieGal N A) {a : ℕ} (ρ : Formalism.ConjugateSelfDual.G H.E N.Om →* GL (Fin a) (Qbar (N.l i)))
    (χ : Formalism.ConjugateSelfDual.G H.E N.Om →* GL (Fin 1) (Qbar (N.l i))) (cρ : ContQ N i ρ) (cχ : ContQ N i χ)
    {L M : ∀ w, A.LP w} (hρ : ∀ w, WDok N A i ρ w ∧ A.wdOf i ρ w = L w)
    (hχ : ∀ w, WDok N A i χ w ∧ A.wdOf i χ w = M w) :
    ∀ w, WDok N A i (twGL ρ (Matrix.GeneralLinearGroup.det.comp χ)) w ∧
      A.wdOf i (twGL ρ (Matrix.GeneralLinearGroup.det.comp χ)) w = A.lpChar (L w) (M w) := by
  obtain ⟨-, -, -, htw⟩ := hGal.2.2.2 i
  have ht := htw a ρ χ cρ cχ
  intro w
  refine ⟨?_, ?_⟩
  · by_cases hw : w ∈ placesOver H.E (N.l i)
    · exact Or.inr ((ht.1 w hw ((hχ w).1.resolve_left (not_not.2 hw))).2
        ((hρ w).1.resolve_left (not_not.2 hw)))
    · exact Or.inl hw
  · rw [ht.2.1 w (hρ w).1 (hχ w).1, (hρ w).2, (hχ w).2]
end GlobalTheory.BCAllPlaces
