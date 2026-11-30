-- Prove2me | solution 1 for GlobalTheory.CountSteps.quot_slope_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:11:41.292882+00:00
-- url     : https://prove2.me/submissions/a6acb07a-0e56-4134-aaa1-703bdb968cb8

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_38.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualPropertiesStatement
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorantsStatement
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Theorems.hex_35.hex_04.Thm_GlobalTheory_CountSteps_isSat_of_le
import Theorems.hex_e3.hex_45.Thm_Formalism_HN_hnStep_spec
import Theorems.hex_83.hex_3b.Thm_Formalism_HN_satBasic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open GlobalTheory GlobalTheory.CountSteps
variable {R V E : Type} [Ring R] [AddCommGroup V] [Module R V] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ρ : V →+ E} {L : Submodule R V}
namespace GlobalTheory.CountSteps
theorem _root_.solution (hL : IsLat ρ L) (θ : ℝ) {N : Submodule R V} (h1 : hnStep ρ L θ < N) (h2 : N ≤ L) :
    Formalism.F.slope (Formalism.F.quot (zl ρ N) (zl ρ (hnStep ρ L θ))) < θ := by
  obtain ⟨hsat, -, -, hmax⟩ := hnStep_spec R V E ρ L hL θ
  obtain ⟨hsub, -, hsatEq, -, -, -, -, -⟩ := satBasic R V E ρ L hL
  obtain ⟨-, -, -, -, -, -, -, hq⟩ := satBasic R V E ρ N (hsub N h2)
  obtain ⟨hrk, hrkle, hdeg⟩ := hq _ (isSat_of_le hsat h1.le h2)

  have hne : rk ρ (hnStep ρ L θ) ≠ rk ρ N := fun h => h1.ne (hsatEq _ _ hsat h1.le h2 h.symm).symm
  have hlt : (rk ρ (hnStep ρ L θ) : ℝ) < rk ρ N := by exact_mod_cast lt_of_le_of_ne hrkle hne
  have key := hmax N h1 h2
  unfold Formalism.F.slope
  rw [hrk, hdeg, Nat.cast_sub hrkle, div_lt_iff₀ (by linarith)]
  exact key
end GlobalTheory.CountSteps
