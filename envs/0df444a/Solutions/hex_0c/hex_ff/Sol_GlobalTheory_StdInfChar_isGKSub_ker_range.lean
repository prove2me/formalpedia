-- Prove2me | solution 1 for GlobalTheory.StdInfChar.isGKSub_ker_range
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:24:28.715572+00:00
-- url     : https://prove2.me/submissions/19ad838b-2644-494b-9a68-281ac70bec05

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_ba.hex_d5.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorPowUpperVanishHolds
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ac.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoefExtendsHolomorphically
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothCycOfKFinSmooth
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlRelationsOnKFiniteVectorsStatement
import Definitions.hex_bf.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitesimalCharacterFactor
import Theorems.hex_1f.hex_9f.Thm_GlobalTheory_StdInfChar_isGKSub_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
noncomputable section
open GlobalTheory GlobalTheory.StdInfChar
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
theorem solution (hσ : IsGKSub ε σ (kFinVec ε σ)) {φ : Module.End ℂ (kFinVec ε σ)}
    (hφ : IsGKHom ε σ σ φ) : IsGKSub ε σ ((LinearMap.ker φ).map (kFinVec ε σ).subtype) ∧
      IsGKSub ε σ ((LinearMap.range φ).map (kFinVec ε σ).subtype) := by
  have h0 : ∀ X, dRep σ X 0 = 0 := fun X => by simp [dRep]
  refine ⟨isGKSub_map hσ _ (fun κ hκ v w e hv => Subtype.ext ?_) (fun X hX v w e hv => Subtype.ext ?_),
    isGKSub_map hσ _ ?_ ?_⟩
  · rw [hφ.1 κ hκ v w e, LinearMap.mem_ker.1 hv]; simp
  · rw [hφ.2 X hX v w e, LinearMap.mem_ker.1 hv]; simp [h0]
  · rintro κ hκ _ w e ⟨v, rfl⟩
    exact ⟨⟨_, hσ.kStable κ hκ _ v.2⟩, Subtype.ext ((hφ.1 κ hκ v _ rfl).trans e.symm)⟩
  · rintro X hX _ w e ⟨v, rfl⟩
    exact ⟨⟨_, hσ.lieStable X hX _ v.2⟩, Subtype.ext ((hφ.2 X hX v _ rfl).trans e.symm)⟩
