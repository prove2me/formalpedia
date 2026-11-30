-- Prove2me | solution 1 for PositivityTheory.Xgn.A_flatten_many.span_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:26:09.827259+00:00
-- url     : https://prove2.me/submissions/ba1a73a6-291a-4db8-add8-80fc65e27b98

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_34.hex_01.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XCoherentGens
import Definitions.hex_15.hex_43.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_X_join_model
import Definitions.hex_07.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFlattenMany
import Theorems.hex_5e.hex_37.Thm_PositivityTheory_Xgn_A_flatten_many_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_flatten_many
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
variable {V : Type} [AddCommGroup V] [Module Ω V]
namespace PositivityTheory.Xgn.A_flatten_many
theorem _root_.solution (R : Subalgebra O Ω) (S : Set V) (hS : Submodule.span Ω S = ⊤) {M : ℕ} (v : Fin M → V)
    (p : Ω) (h : spanOver R S = spanOver R (Set.range fun l => p • v l)) :
    Submodule.span Ω (Set.range v) = ⊤ := by
  rw [eq_top_iff, ← hS, Submodule.span_le]
  intro e he
  have h1 := mem_span R he (one_mem R)
  rw [one_smul, h] at h1
  have h2 : spanOver R (Set.range fun l => p • v l) ≤ (Submodule.span Ω (Set.range v)).toAddSubgroup := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨a, -, _, ⟨l, rfl⟩, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
  exact h2 h1
end PositivityTheory.Xgn.A_flatten_many
