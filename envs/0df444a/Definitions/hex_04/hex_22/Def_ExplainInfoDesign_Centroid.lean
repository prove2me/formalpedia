-- Prove2me | Definitions.hex_04.hex_22.Def_ExplainInfoDesign_Centroid
-- name    : ExplainInfoDesign_Centroid
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:41.864052+00:00
-- url     : https://prove2.me/theorems/042291ec-17e2-5d55-9ff8-a13bdbb410bd
-- title:
--   Centroid of a set of positive volume
-- statement:
--   The **centroid** of $S\subseteq\mathbb R^m$ of positive finite volume is $\mu(S)=\mathrm{Vol}(S)^{-1}\int_S x\,dx$ (Lemma C.1, p. 36; Appendix C.6, p. 39). Under the uniform prior on $[0,1]^m$ it is the posterior mean of a signal sent exactly on $S$.
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Appendix C.5-C.6, pp. 36-39 (PDF 37-40)

import Mathlib
import Definitions.hex_3c.hex_03.Def_ExplainInfoDesign_Environment

open MeasureTheory Set

namespace ExplainInfoDesign

/-- The centroid (centre of mass for the uniform measure) `μ(S) = Vol(S)⁻¹ ∫_S x dx` of a set
`S ⊆ ℝ^m` of positive finite volume (Appendix C.5, Lemma C.1, p. 36; Appendix C.6, p. 39). Under
the uniform prior on `[0, 1]^m` it is the posterior mean of a signal sent exactly on `S`. -/
noncomputable def centroid {m : ℕ} (S : Set (Fin m → ℝ)) : Fin m → ℝ :=
  (volume.real S)⁻¹ • ∫ x in S, x

end ExplainInfoDesign


