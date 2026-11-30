-- Prove2me | Definitions.hex_e8.hex_14.Def_OAI_Analysis_DirectCrouzeix_SupportNets
-- name    : OAI_Analysis_DirectCrouzeix_SupportNets
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T05:20:14.186604+00:00
-- url     : https://prove2.me/theorems/e814f720-d413-4fbe-accb-2f1559cdd5ca
-- title:
--   Support function of a planar set
-- statement:
--   Identify $\mathbb{C}$ with $\mathbb{R}^2$ and write $\langle\nu,z\rangle_{\mathbb{R}}=\operatorname{Re}(\overline{\nu}z)$ for the real inner product. For a set $K\subseteq\mathbb{C}$ and a direction $\nu\in\mathbb{C}$, the support function of $K$ is
--   $$h_K(\nu)=\sup_{z\in K}\langle\nu,z\rangle_{\mathbb{R}}.$$
--   For a unit vector $\nu$ and a nonempty bounded set $K$, the closed half-plane $\{z:\langle\nu,z\rangle_{\mathbb{R}}\le h_K(\nu)\}$ is the smallest closed half-plane with outer normal $\nu$ that contains $K$.
--
--   For compact nonempty $K$ the supremum is attained, and $h_K(\nu)\le M$ for every unit $\nu$ when $K$ lies in the closed disc of radius $M$. A compact convex set is the intersection of its supporting half-planes, and testing only finitely many directions gives a quantitative version: if $K$ is compact, convex and contained in the disc of radius $M$, the directions $\mu$ form a $\delta$-net of the unit circle, and $|z|\le L$ satisfies $\langle\mu,z\rangle_{\mathbb{R}}\le h_K(\mu)+\delta$ for every net direction $\mu$, then $z$ lies within distance $\delta(1+L+M)$ of $K$. This is how a compact convex set, such as a numerical range, is approximated from outside by finitely many half-planes, before these half-planes are smoothed into exponential sums.
--
--   **Formalization Note** $h_K(\nu)$ is `convexSupport K ν`, Mathlib's `sSup` of the image of $K$ under $z\mapsto\langle\nu,z\rangle_{\mathbb{R}}$. Lean's `sSup` on $\mathbb{R}$ returns $0$ for the empty set and for sets that are not bounded above, so $h_K(\nu)$ is a genuine supremum only when $K$ is nonempty and the image is bounded above (for example when $K$ is compact and nonempty).
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/DirectCrouzeix/SupportNets.lean

-- Generated from openai/math@1581d4c lean/OAI/Analysis/DirectCrouzeix/SupportNets.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the DirectCrouzeix mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_10.hex_69.Def_DirectCrouzeix
import Definitions.hex_52.hex_ec.Def_OAI_Analysis_DirectCrouzeix_PositiveBlocks
import Definitions.hex_b9.hex_37.Def_OAI_Analysis_DirectCrouzeix_Resolvent
import Definitions.hex_1a.hex_62.Def_OAI_Analysis_DirectCrouzeix_PolynomialCalculus
import Definitions.hex_b8.hex_03.Def_OAI_Analysis_DirectCrouzeix_HilbertSchmidt
import Definitions.hex_3e.hex_43.Def_OAI_Analysis_DirectCrouzeix_SingularPairs
import Definitions.hex_29.hex_32.Def_OAI_Analysis_DirectCrouzeix_Sharpness
import Definitions.hex_70.hex_77.Def_OAI_Analysis_DirectCrouzeix_CircleFourier
import Definitions.hex_0f.hex_15.Def_OAI_Analysis_DirectCrouzeix_BoundaryEnergy
import Definitions.hex_d8.hex_d4.Def_OAI_Analysis_DirectCrouzeix_PolynomialEnergy
import Definitions.hex_3c.hex_a5.Def_OAI_Analysis_DirectCrouzeix_CompactIntegrals
import Definitions.hex_bf.hex_61.Def_OAI_Analysis_DirectCrouzeix_DividedDifferences
import Definitions.hex_2d.hex_d7.Def_OAI_Analysis_DirectCrouzeix_TaylorFourier
import Definitions.hex_4d.hex_1c.Def_OAI_Analysis_DirectCrouzeix_FaberPolynomials
import Definitions.hex_94.hex_ff.Def_OAI_Analysis_DirectCrouzeix_BoundaryKernel
import Definitions.hex_ba.hex_9a.Def_OAI_Analysis_DirectCrouzeix_KernelContraction
import Definitions.hex_91.hex_ee.Def_OAI_Analysis_DirectCrouzeix_FaberEnergy
import Definitions.hex_b9.hex_39.Def_OAI_Analysis_DirectCrouzeix_FaberCalculus
import Definitions.hex_11.hex_a7.Def_OAI_Analysis_DirectCrouzeix_NormalFamilies
import Definitions.hex_4d.hex_22.Def_OAI_Analysis_DirectCrouzeix_ExtremalEmbedding
import Definitions.hex_04.hex_1b.Def_OAI_Analysis_DirectCrouzeix_DiskMapping
import Definitions.hex_3a.hex_9d.Def_OAI_Analysis_DirectCrouzeix_PoissonBoundary
import Definitions.hex_a6.hex_2d.Def_OAI_Analysis_DirectCrouzeix_HarmonicReflection
import Definitions.hex_c7.hex_28.Def_OAI_Analysis_DirectCrouzeix_HolomorphicReflection
import Definitions.hex_eb.hex_a8.Def_OAI_Analysis_DirectCrouzeix_ConformalCollar
import Definitions.hex_8a.hex_fb.Def_OAI_Analysis_DirectCrouzeix_AnalyticCharts
import Definitions.hex_3a.hex_e2.Def_OAI_Analysis_DirectCrouzeix_ExponentialLevels
import Definitions.hex_81.hex_d1.Def_OAI_Analysis_DirectCrouzeix_InverseExterior

namespace OAI

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator Kronecker

noncomputable section

open MeasureTheory Set Filter Metric

open scoped Topology Interval ENNReal NNReal ComplexConjugate

noncomputable section

open Filter Metric Set

open scoped Topology ComplexConjugate

noncomputable section

open Set Filter Metric

open scoped Topology ComplexConjugate

noncomputable section

open Set Filter Metric

open scoped Topology ComplexConjugate

noncomputable section

open Set Filter Metric

open scoped Topology ComplexConjugate

noncomputable section

open Set Filter Metric

open scoped Topology ComplexConjugate

noncomputable section

open Set Filter Metric

open scoped Topology ComplexConjugate

namespace DirectCrouzeix.Geometry

def convexSupport (K : Set ℂ) (ν : ℂ) : ℝ := sSup ((fun z => inner ℝ ν z) '' K)

end DirectCrouzeix.Geometry

noncomputable section

open Set

open scoped ComplexConjugate Matrix

namespace DirectCrouzeix.Geometry

end DirectCrouzeix.Geometry

end

end

end

end

end

end

end

end

end

end OAI


