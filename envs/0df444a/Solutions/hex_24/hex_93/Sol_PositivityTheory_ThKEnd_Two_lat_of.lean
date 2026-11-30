-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.lat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:48:29.230819+00:00
-- url     : https://prove2.me/submissions/38f9eee4-c8b6-47b7-9899-9019448a809d

import Definitions.hex_0e.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_ClosedEmb
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Definitions.hex_84.hex_63.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SiegelSetsSL2AdelicTie
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_32.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_NonarchFiniteAdeleRing
import Theorems.hex_16.hex_dc.Thm_PositivityTheory_ThKEnd_Two_ball_cpt
import Theorems.hex_61.hex_8d.Thm_PositivityTheory_ThKEnd_Two_small_ad
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e4.hex_99.Thm_GroundTheory_Global_discreteTopology_principalSubgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory Topology Filter Matrix NumberField IsDedekindDomain GroundTheory.Global
open scoped Pointwise MatrixGroups
variable (K : Type) [Field K] [NumberField K]
variable {K}
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (Φ : R ≃+* AdeleRing (𝓞 K) K)
  (hΦ : Continuous Φ) (hΦ' : Continuous Φ.symm) {inc : K →+* R} (hi : ∀ x, Φ (inc x) = algebraMap K _ x)
include hΦ hΦ' hi
namespace PositivityTheory.ThKEnd.Two
theorem _root_.solution : Lat (inc.toAddMonoidHom.toMultiplicative).range := by
  refine ⟨?_, ?_, ?_⟩
  · have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
    have : Countable (Multiplicative K) := this
    exact (Set.countable_range _).to_subtype
  · have := discreteTopology_principalSubgroup K
    have k : ∀ x : (inc.toAddMonoidHom.toMultiplicative).range, Φ x.1.toAdd ∈ AdeleRing.principalSubgroup (𝓞 K) K := by
      rintro ⟨_, y, rfl⟩
      exact ⟨y.toAdd, (hi _).symm⟩
    exact DiscreteTopology.of_continuous_injective (f := fun x => (⟨_, k x⟩ : AdeleRing.principalSubgroup (𝓞 K) K))
      (Continuous.subtype_mk (hΦ.comp (continuous_toAdd.comp continuous_subtype_val)) k) fun x y h =>
        Subtype.ext (Φ.injective (congrArg Subtype.val h))
  · obtain ⟨L, -, b, -, D, hD⟩ := small_ad (K := K) _ univ_mem
    refine ⟨_, ((ball_cpt D L b).image hΦ').image continuous_ofAdd, fun x => ?_⟩
    obtain ⟨ξ, h⟩ := hD (Φ x.toAdd)
    rw [← hi, ← map_add] at h
    exact ⟨_, ⟨.ofAdd ξ, rfl⟩, _, ⟨_, h, Φ.symm_apply_apply _⟩, rfl⟩
end PositivityTheory.ThKEnd.Two
