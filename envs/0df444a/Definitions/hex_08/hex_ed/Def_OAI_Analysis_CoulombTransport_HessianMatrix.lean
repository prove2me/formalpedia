-- Prove2me | Definitions.hex_08.hex_ed.Def_OAI_Analysis_CoulombTransport_HessianMatrix
-- name    : OAI_Analysis_CoulombTransport_HessianMatrix
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T19:02:06.733168+00:00
-- url     : https://prove2.me/theorems/08edb3cd-7975-4165-a9a2-2720a9770ed8
-- title:
--   Unit axis vectors in $\mathbb{R}^3$
-- statement:
--   For $k\in\{0,1,2\}$ the axis vector $e_k\in\mathbb{R}^3$ is the $k$-th standard basis vector. It satisfies
--   $$
--   |e_k|=1,\qquad\langle e_k,v\rangle=v_k,\qquad e_k\ne0 .
--   $$
--
--   The local Coulomb branches are attached to the axis vectors $(1,0,0)$ and $(0,1,0)$, which are outer centers of the construction.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/CoulombTransport/HessianMatrix.lean

-- Generated from openai/math@1581d4c lean/OAI/Analysis/CoulombTransport/HessianMatrix.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the CoulombCounterexample mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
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

namespace OAI

noncomputable section
open scoped RealInnerProductSpace
open Matrix

namespace Problem356.CoulombCalculus

/-- Unit coordinate vector for either local Coulomb branch. -/
def axisVector (k : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single k 1

@[simp] theorem norm_axisVector (k : Fin 3) : ‖axisVector k‖ = 1 := by
  simp [axisVector]

@[simp] theorem inner_axisVector (k : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪axisVector k, v⟫ = v k := by
  simp [axisVector, EuclideanSpace.inner_single_left]

@[simp] theorem axisVector_ne_zero (k : Fin 3) : axisVector k ≠ 0 := by
  intro h
  have hn := norm_axisVector k
  rw [h, norm_zero] at hn
  norm_num at hn

end Problem356.CoulombCalculus

namespace Problem356.GeometryJets

open CoulombCalculus

end Problem356.GeometryJets

end

end OAI


