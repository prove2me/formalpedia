-- Prove2me | Definitions.hex_6c.hex_3d.Def_Sublemma_Analysis_LinearProjection_defs
-- name    : Sublemma_Analysis_LinearProjection_defs
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T18:40:44.979892+00:00
-- url     : https://prove2.me/theorems/6c3d17b2-4f5f-5f26-bdf1-8e3ab1dc4e59
-- title:
--   Coordinate projection and zero-padding lift on EuclideanSpace
-- statement:
--   Defines coordinate projection $\text{proj} : \mathbb{E}^{n+1} \to \mathbb{E}^n$ dropping the last coordinate and zero-padding lift $\text{lift} : \mathbb{E}^n \to \mathbb{E}^{n+1}$.
-- source:
--   https://github.com/1-13rm0d/sublemma/blob/main/lemmas/Sublemma/Analysis/LinearProjection.lean

import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Sublemma.Analysis.LinearProjection
noncomputable def proj {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (x : EuclideanSpace 𝕜 (Fin (n + 1))) : EuclideanSpace 𝕜 (Fin n) :=
  WithLp.toLp 2 (fun i => x i.castSucc)
noncomputable def lift {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (v : EuclideanSpace 𝕜 (Fin n)) : EuclideanSpace 𝕜 (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun i => v i) 0)
end Sublemma.Analysis.LinearProjection


