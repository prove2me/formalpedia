-- Prove2me | Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
-- name    : SYK_CLT_Quadratic_GaussianQuadraticObservable
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:08:43.02751+00:00
-- url     : https://prove2.me/theorems/123dc039-287c-5a81-8f9e-9336cd20a106
-- title:
--   Gaussian Quadratic Observable
-- statement:
--   Definitions and structural lemmas for Gaussian Quadratic Observable, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianQuadraticObservable.lean

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
namespace SYK.CLT
@[expose] noncomputable def centeredGaussianSquare (x : ℝ) : ℝ :=
  (x ^ 2 - 1) / Real.sqrt 2
@[expose] noncomputable def normalizedQuadraticSum (N q : ℕ) (g : CouplingSpace N q) : ℝ :=
  (Real.sqrt (Fintype.card (InteractionIndex N q) : ℝ))⁻¹ *
    ∑ i : InteractionIndex N q, centeredGaussianSquare (g i)
end SYK.CLT


