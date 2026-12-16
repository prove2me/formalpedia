-- Prove2me | Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
-- name    : Chemotaxis_Paper2_IntervalDomainC2Extraction
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:53:27.905702+00:00
-- url     : https://prove2.me/theorems/00806d5b-eda0-517f-bc0f-5e46050f7fe3
-- title:
--   Ordinary derivatives from interior twice continuous differentiability
-- statement:
--   Let $U\subseteq\mathbb R$ be open and let $f\colon\mathbb R\to\mathbb R$ be $C^2$ on $U$. For every $x\in U$, both ordinary limits exist and satisfy
--   $$
--   \lim_{h\to0}\frac{f(x+h)-f(x)}{h}=f'(x),\qquad
--   \lim_{h\to0}\frac{f'(x+h)-f'(x)}{h}=f''(x).
--   $$
--
--   This auxiliary result supplies ordinary first and second derivatives at interior points from local $C^2$ regularity.
-- source:
--   Chemotaxis/Paper2/IntervalDomainC2Extraction.lean, lines 21-36, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option maxSynthPendingDepth 3

section
open Topology
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
/-- **`C²`-to-`HasDerivAt` pair (interior).**  On an open set, a `C²` function
has the first two derivatives at every point as genuine `HasDerivAt` facts. -/
theorem contDiffOn_two_hasDerivAt_pair
    {f : ℝ → ℝ} {s : Set ℝ} (hopen : IsOpen s)
    (hf : ContDiffOn ℝ 2 f s) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt f (deriv f x) x ∧
      HasDerivAt (deriv f) (deriv (deriv f) x) x := by
  -- `f` is differentiable at `x`.
  have hf1 : DifferentiableAt ℝ f x :=
    (hf.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hx)
  -- `deriv f` is `C¹` on the open set, hence differentiable at `x`.
  have hderiv_c1 : ContDiffOn ℝ 1 (deriv f) s :=
    hf.deriv_of_isOpen hopen (by norm_num)
  have hf2 : DifferentiableAt ℝ (deriv f) x :=
    (hderiv_c1.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hx)
  exact ⟨hf1.hasDerivAt, hf2.hasDerivAt⟩
end Chemotaxis.MinPersistenceAtoms
end
end


