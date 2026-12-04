-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition.exists_isLeviPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:31:30.197203+00:00
-- url     : https://prove2.me/submissions/ffe8b83b-87dd-4d1d-9be6-4f2defbc82e3

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
import Theorems.hex_92.hex_97.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ParabolicLeviDecomposition_ParabLevi_exists_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.SmGL GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.SplitWeil Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped NNReal
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition
variable (F : Type) [Field F] [NumberField F] (r : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F)))
variable {F r S} (P : ∀ v : S, ParabLevi (Fv F v.1) r)
namespace GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition
theorem _root_.solution {K : Subgroup (GS F r S)} (h : ∀ x, ∃ q ∈ QS P, ∃ k ∈ K, x = q * k) :
    ∃ μ, IsLeviPart P K μ := by
  have : ∀ x, ∃ m : MS P, ∃ n ∈ NS P, ∃ k ∈ K, x = m * n * k := fun x => by
    obtain ⟨q, hq, k, hk, rfl⟩ := h x
    choose m hm n hn e using fun v => (P v).exists_mul (hq v trivial)
    exact ⟨⟨m, fun v _ => hm v⟩, n, fun v _ => hn v, k, hk, congrArg (· * k) (funext e)⟩
  choose μ hμ using this
  exact ⟨μ, hμ⟩
end GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition
