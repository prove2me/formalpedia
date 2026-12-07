-- Prove2me | solution 2 for GlobalTheory.T.classTerm_eq_volume_mul_orbitalIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:35:50.15187+00:00
-- url     : https://prove2.me/submissions/e7eff793-ceca-4a09-9b06-fb653bf5521b

import Mathlib
import Definitions.hex_3c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassTermEqVolumeMulOrbitalIntegral
import Definitions.hex_9c.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_NonFieldTypeVanishing
import Definitions.hex_d5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassTermEqVolumeMulOrbitalIntegralStatement
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_ed.hex_08.Thm_GlobalTheory_ClassUnfold_hasClassInt_of_hasOrbInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H] (Γ : Subgroup H) [DiscreteTopology Γ] (γ : H), γ ∈ Γ → IsMulCommutative (cent γ) → ∀ (μ : Measure H) [μ.IsHaarMeasure] (dt : Measure (cent γ)) [dt.IsHaarMeasure] (𝓣 : Set (cent γ)), IsFundamentalDomain (Γ.subgroupOf (cent γ)) 𝓣 dt → dt 𝓣 < ⊤ → ∀ (f : H → ℂ) (c : ℂ), Continuous f → HasCompactSupport f → HasOrbInt μ γ dt f c → ∀ 𝓕 : Set H, IsFundamentalDomain Γ 𝓕 μ → GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt.HasClassInt Γ μ 𝓕 γ f (dt.real 𝓣 * c) := by
  first | exact @GlobalTheory.ClassUnfold.hasClassInt_of_hasOrbInt | exact GlobalTheory.ClassUnfold.hasClassInt_of_hasOrbInt | (intros; apply GlobalTheory.ClassUnfold.hasClassInt_of_hasOrbInt <;> assumption)
end _root_.GlobalTheory.T
