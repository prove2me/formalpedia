-- Prove2me | Definitions.hex_09.hex_81.Def_OAI_Analysis_TriangularHilbert_IntMax
-- name    : OAI_Analysis_TriangularHilbert_IntMax
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T00:12:27.813822+00:00
-- url     : https://prove2.me/theorems/0981c519-3c10-4c94-ba88-b50128fd0b07
-- title:
--   Discrete Hardy–Littlewood maximal function on a finite set of integers
-- statement:
--   Let $D\subset\mathbb Z$ be finite and $f:\mathbb Z\to\mathbb R$.
--
--   1. **Support radius.** $\mathrm{supportRadius}(D,n)=\max_{m\in D}|m-n|$.
--   2. **Averages.** $\mathrm{intAverage}(D,f,n,r)=\dfrac1{2r+1}\sum_{m\in D,\,|m-n|\le r}f(m)$.
--   3. **Maximal function.**
--   $$
--   \mathrm{intMax}(D,f,n)=\max_{0\le r\le\mathrm{supportRadius}(D,n)}\mathrm{intAverage}(D,f,n,r).
--   $$
--   Radii beyond the support radius only lower the average of a nonnegative function, so this finite maximum is the centred discrete maximal function of $f\mathbf 1_D$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/TriangularHilbert/IntMax.lean

-- Generated from openai/math@1581d4c lean/OAI/Analysis/TriangularHilbert/IntMax.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the TriangularHilbert mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_7e.hex_52.Def_TriangularHilbert
import Definitions.hex_a9.hex_bb.Def_OAI_Analysis_TriangularHilbert_Gaussian
import Definitions.hex_3c.hex_48.Def_OAI_Analysis_TriangularHilbert_MeshMass
import Definitions.hex_d6.hex_ef.Def_OAI_Analysis_TriangularHilbert_GaussianMoments
import Definitions.hex_36.hex_9d.Def_OAI_Analysis_TriangularHilbert_SignedWindowScalar
import Definitions.hex_4d.hex_c5.Def_OAI_Analysis_TriangularHilbert_MatrixSupport
import Definitions.hex_11.hex_d8.Def_OAI_Analysis_TriangularHilbert_Support
import Definitions.hex_91.hex_b7.Def_OAI_Analysis_TriangularHilbert_WeightedGram
import Definitions.hex_ee.hex_c8.Def_OAI_Analysis_TriangularHilbert_WeightedStar
import Definitions.hex_0e.hex_86.Def_OAI_Analysis_TriangularHilbert_GroupedGaussian
import Definitions.hex_e8.hex_ac.Def_OAI_Analysis_TriangularHilbert_HeatStar
import Definitions.hex_fc.hex_f4.Def_OAI_Analysis_TriangularHilbert_HeatCost
import Definitions.hex_50.hex_0a.Def_OAI_Analysis_TriangularHilbert_NormBounds
import Definitions.hex_fa.hex_50.Def_OAI_Analysis_TriangularHilbert_HeatInsert
import Definitions.hex_fc.hex_fc.Def_OAI_Analysis_TriangularHilbert_GaussianDom
import Definitions.hex_ab.hex_d4.Def_OAI_Analysis_TriangularHilbert_PlaneChart
import Definitions.hex_8d.hex_19.Def_OAI_Analysis_TriangularHilbert_PlaneDom
import Definitions.hex_a0.hex_04.Def_OAI_Analysis_TriangularHilbert_HeatBound
import Definitions.hex_19.hex_7b.Def_OAI_Analysis_TriangularHilbert_GramDeriv
import Definitions.hex_c4.hex_6a.Def_OAI_Analysis_TriangularHilbert_PlaneIntegral
import Definitions.hex_51.hex_1c.Def_OAI_Analysis_TriangularHilbert_PlaneDissipation
import Definitions.hex_6f.hex_e3.Def_OAI_Analysis_TriangularHilbert_SignedTraceOrder
import Definitions.hex_6b.hex_83.Def_OAI_Analysis_TriangularHilbert_MassPlane
import Definitions.hex_22.hex_0b.Def_OAI_Analysis_TriangularHilbert_SignedConvolution
import Definitions.hex_04.hex_e1.Def_OAI_Analysis_TriangularHilbert_RankJump
import Definitions.hex_47.hex_92.Def_OAI_Analysis_TriangularHilbert_ZeroStar
import Definitions.hex_dc.hex_55.Def_OAI_Analysis_TriangularHilbert_StarJump
import Definitions.hex_bc.hex_d8.Def_OAI_Analysis_TriangularHilbert_InitialAlgebra
import Definitions.hex_c2.hex_82.Def_OAI_Analysis_TriangularHilbert_InitialPlane
import Definitions.hex_aa.hex_58.Def_OAI_Analysis_TriangularHilbert_TotalJump
import Definitions.hex_e1.hex_8b.Def_OAI_Analysis_TriangularHilbert_IntWeak
import Definitions.hex_00.hex_b5.Def_OAI_Analysis_TriangularHilbert_StrongLayer

namespace OAI

section
namespace TriangularHilbert
open scoped BigOperators
noncomputable section

def supportRadius (D : Finset ℤ) (n : ℤ) : ℕ := D.sup (fun m => (m-n).natAbs)

def intAverage (D : Finset ℤ) (f : ℤ → ℝ) (n : ℤ) (r : ℕ) : ℝ :=
  (∑ m ∈ D ∩ intInterval n r, f m)/(2*(r:ℝ)+1)

def intMax (D : Finset ℤ) (f : ℤ → ℝ) (n : ℤ) : ℝ :=
  (Finset.range (supportRadius D n+1)).sup' (by exact ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩) (intAverage D f n)

end
end TriangularHilbert
end

end OAI


