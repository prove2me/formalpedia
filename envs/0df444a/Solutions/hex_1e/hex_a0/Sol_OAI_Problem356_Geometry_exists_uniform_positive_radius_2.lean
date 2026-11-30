-- Prove2me | solution 2 for OAI.Problem356.Geometry.exists_uniform_positive_radius
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-18T22:34:30.165277+00:00
-- url     : https://prove2.me/submissions/03ece545-b1c7-460d-b503-c527a844261b

-- Generated from openai/math@1581d4c lean/OAI/Analysis/CoulombTransport/NeighborhoodCertificate.lean:L13-L31
-- (upload_full_project.md Phase 4): solution for node OAI.Problem356.Geometry.exists_uniform_positive_radius. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_dd.hex_ab.Def_CoulombCounterexample
import Definitions.hex_aa.hex_91.Def_OAI_Analysis_CoulombTransport_AxisHessian
import Definitions.hex_96.hex_c1.Def_OAI_Analysis_CoulombTransport_BranchCoupling
import Definitions.hex_e4.hex_da.Def_OAI_Analysis_CoulombTransport_CoulombEstimates
import Definitions.hex_8c.hex_12.Def_OAI_Analysis_CoulombTransport_BranchSeparation
import Definitions.hex_b8.hex_24.Def_OAI_Analysis_CoulombTransport_GraphBridge
import Definitions.hex_a3.hex_dd.Def_OAI_Analysis_CoulombTransport_DualCertificate
import Definitions.hex_1f.hex_17.Def_OAI_Analysis_CoulombTransport_OptimalLocalization
import Definitions.hex_ad.hex_4e.Def_OAI_Analysis_CoulombTransport_Calibration
import Definitions.hex_9f.hex_44.Def_OAI_Analysis_CoulombTransport_CertificateAttainment
import Definitions.hex_f6.hex_b4.Def_OAI_Analysis_CoulombTransport_SplitMeasure
import Definitions.hex_e5.hex_a7.Def_OAI_Analysis_CoulombTransport_PartitionLabel
import Definitions.hex_17.hex_ab.Def_OAI_Analysis_CoulombTransport_CenterCertificate
import Definitions.hex_db.hex_bb.Def_OAI_Analysis_CoulombTransport_CommonBranches
import Definitions.hex_68.hex_ab.Def_OAI_Analysis_CoulombTransport_DensityMeasure
import Definitions.hex_2f.hex_09.Def_OAI_Analysis_CoulombTransport_ComponentPotential
import Definitions.hex_eb.hex_77.Def_OAI_Analysis_CoulombTransport_LocalImplicit
import Definitions.hex_ff.hex_6d.Def_OAI_Analysis_CoulombTransport_HessianCLM
import Definitions.hex_b3.hex_c9.Def_OAI_Analysis_CoulombTransport_CoulombCalculus
import Definitions.hex_3c.hex_86.Def_OAI_Analysis_CoulombTransport_StationaryEquation
import Definitions.hex_08.hex_ed.Def_OAI_Analysis_CoulombTransport_HessianMatrix
import Definitions.hex_83.hex_85.Def_OAI_Analysis_CoulombTransport_CoulombCoercivity
import Definitions.hex_1f.hex_26.Def_OAI_Analysis_CoulombTransport_LocalCertificate
import Definitions.hex_e6.hex_6d.Def_OAI_Analysis_CoulombTransport_StationaryMap
import Definitions.hex_f0.hex_45.Def_OAI_Analysis_CoulombTransport_LocalBranchMeasure
import Definitions.hex_10.hex_5e.Def_OAI_Analysis_CoulombTransport_SmoothPushforward

-- ---- from OAI.Analysis.CoulombTransport.NeighborhoodCertificate ----
namespace OAI

universe uIndex uX

noncomputable section

open Filter Metric Set

namespace Problem356.Geometry

/-- A finite family of positive radii admits a common positive lower bound,
including when the indexing type is empty. -/
theorem exists_uniform_positive_radius {ι : Type uIndex} [Finite ι]
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ r i := by
  classical
  let := Fintype.ofFinite ι
  let s : Finset ℝ := insert 1 (Finset.univ.image r)
  have hs : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨s.min' hs, ?_, ?_⟩
  · apply (Finset.lt_min'_iff s hs).2
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · norm_num
    · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hr i
  · intro i
    exact Finset.min'_le s (r i) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))

end Problem356.Geometry

end

end OAI

-- ---- platform node ----
open OAI OAI.Problem356 OAI.Problem356.Geometry
open Filter Metric Set


theorem solution.{uIndex} : type_of% @_root_.OAI.Problem356.Geometry.exists_uniform_positive_radius.{uIndex} := @_root_.OAI.Problem356.Geometry.exists_uniform_positive_radius.{uIndex}
