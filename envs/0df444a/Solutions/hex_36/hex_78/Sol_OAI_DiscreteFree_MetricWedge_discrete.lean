-- Prove2me | solution 1 for OAI.DiscreteFree.MetricWedge.discrete
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T11:06:59.995622+00:00
-- url     : https://prove2.me/submissions/295479f6-af7d-4890-a63b-4850e72030a9

-- Generated from openai/math@1581d4c lean/OAI/Analysis/LipschitzFree/RetainedWedge.lean:L37-L52
-- (upload_full_project.md Phase 4): solution for node OAI.DiscreteFree.MetricWedge.discrete. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_3f.hex_71.Def_DiscreteLipschitzFree
import Definitions.hex_22.hex_69.Def_OAI_Analysis_LipschitzFree_PortGraphs
import Definitions.hex_fd.hex_95.Def_OAI_Analysis_LipschitzFree_RenormingModel
import Definitions.hex_c9.hex_7a.Def_OAI_Analysis_LipschitzFree_Model
import Definitions.hex_d0.hex_c3.Def_OAI_Analysis_LipschitzFree_Parameters
import Definitions.hex_98.hex_70.Def_OAI_Analysis_LipschitzFree_BoxLabels
import Definitions.hex_ce.hex_58.Def_OAI_Analysis_LipschitzFree_MetricClosure
import Definitions.hex_33.hex_36.Def_OAI_Analysis_LipschitzFree_MetricBlock
import Definitions.hex_4f.hex_27.Def_OAI_Analysis_LipschitzFree_Attachment
import Definitions.hex_18.hex_5b.Def_OAI_Analysis_LipschitzFree_Words
import Definitions.hex_5f.hex_ce.Def_OAI_Analysis_LipschitzFree_StatePaths
import Definitions.hex_16.hex_d9.Def_OAI_Analysis_LipschitzFree_SignedTests
import Definitions.hex_02.hex_95.Def_OAI_Analysis_LipschitzFree_GraphWalks
import Definitions.hex_0d.hex_6a.Def_OAI_Analysis_LipschitzFree_Evaluation
import Definitions.hex_d4.hex_76.Def_OAI_Analysis_LipschitzFree_Coordinates
import Definitions.hex_78.hex_ae.Def_OAI_Analysis_LipschitzFree_AffineWeights
import Definitions.hex_2b.hex_ac.Def_OAI_Analysis_LipschitzFree_LabelBumps
import Definitions.hex_45.hex_29.Def_OAI_Analysis_LipschitzFree_ScalarTests
import Definitions.hex_fa.hex_71.Def_OAI_Analysis_LipschitzFree_FiniteQuotients
import Definitions.hex_8c.hex_e6.Def_OAI_Analysis_LipschitzFree_GraphGirth
import Definitions.hex_22.hex_e6.Def_OAI_Analysis_LipschitzFree_ColorCounting
import Definitions.hex_5c.hex_78.Def_OAI_Analysis_LipschitzFree_GraphColoring
import Definitions.hex_8c.hex_0c.Def_OAI_Analysis_LipschitzFree_BlockObstruction
import Definitions.hex_60.hex_9c.Def_OAI_Analysis_LipschitzFree_Functor
import Definitions.hex_0a.hex_63.Def_OAI_Analysis_LipschitzFree_Wedge
import Definitions.hex_17.hex_eb.Def_OAI_Analysis_LipschitzFree_RetainedWedge
import Theorems.hex_0f.hex_b9.Thm_OAI_DiscreteFree_MetricWedge_separated

-- ---- from OAI.Analysis.LipschitzFree.RetainedWedge ----
-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
namespace OAI

/-!
# Separated metric wedges and bounded finite-component retracts
-/

noncomputable section
open scoped BigOperators ENNReal

noncomputable section
namespace DiscreteFree.MetricWedge
open scoped Classical BigOperators
universe u
variable (M : ℕ → Type u) [∀ n, MetricSpace (M n)] (o : ∀ n, M n)

theorem discrete (sep : ∀ n (x y : M n), x ≠ y → 1 ≤ dist x y) :
    DiscreteTopology (Point M o) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  have hball : Metric.ball x 1 = {x} := by
    ext y
    constructor
    · intro hy
      apply Set.mem_singleton_iff.mpr
      by_contra h
      have hh := separated M o sep y x h
      exact (not_lt_of_ge hh) hy
    · rintro rfl
      simp
  rw [← hball]
  exact Metric.isOpen_ball

end DiscreteFree.MetricWedge
end

end

end OAI

-- ---- platform node ----
open OAI OAI.DiscreteFree OAI.DiscreteFree.MetricWedge
open scoped BigOperators ENNReal
open scoped Classical BigOperators


theorem solution.{u} : type_of% @_root_.OAI.DiscreteFree.MetricWedge.discrete.{u} := @_root_.OAI.DiscreteFree.MetricWedge.discrete.{u}
