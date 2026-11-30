-- Prove2me | Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
-- name    : O3_Stage3Anchor
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:12:28.065874+00:00
-- url     : https://prove2.me/theorems/7c73fdcd-af77-4f82-a705-1d5550693b0c
-- title:
--   Stage3 Anchor
-- statement:
--   Definitions and structural lemmas for Stage3 Anchor, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3Anchor.lean

import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Mathlib.Analysis.SpecialFunctions.Log.Base
set_option autoImplicit true
namespace O3
open Stage3Anchor
noncomputable def AdmissibleInstance.anchorConfig {d : ℕ} {p : ℝ}
    (P : AdmissibleInstance d p) : AnchorConfig d :=
  { q := conjugateExponent p
    x₀ := P.x0
    f₀ := P.f P.x0
    g₀ := P.grad P.x0
    G := lpNorm (conjugateExponent p) (P.grad P.x0)
    M₀ := P.M0 }
def AnchorStatement : Prop :=
  ∀ (p : ℝ) (d : ℕ) (P : AdmissibleInstance d p),
    let cfg := P.anchorConfig
    let N := Nat.ceil (Real.logb 2 (P.L / P.M0))
    P.eps < cfg.G →
    ∃ result,
      runAnchor P.oracle cfg (1 + N) 0 [] = some result ∧
      result.acceptedScale = anchorScale P.M0 result.epoch ∧
      result.acceptedRadius = cfg.G / result.acceptedScale ∧
      result.acceptedPoint =
        anchorProbePoint cfg.q cfg.x₀ cfg.g₀ cfg.G cfg.M₀ result.epoch ∧
      AnchorTest P.f P.x0 cfg.G result.acceptedRadius result.acceptedPoint ∧
      result.acceptedScale < 2 * P.L ∧
      result.acceptedRadius ≤ 2 * P.radius ∧
      result.observations.length ≤ 1 + N ∧
      TraceExact P.oracle result.observations
end O3


