-- Prove2me | Definitions.hex_f1.hex_b7.Def_O3_Stage12AAnchorMachine
-- name    : O3_Stage12AAnchorMachine
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:14:02.36261+00:00
-- url     : https://prove2.me/theorems/f1b7a7a1-f1ae-4864-870e-e19a1719b1ac
-- title:
--   Stage12 AAnchor Machine
-- statement:
--   Definitions and structural lemmas for Stage12 AAnchor Machine, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage12AAnchorMachine.lean

import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
set_option autoImplicit true
namespace O3
noncomputable def anchorPrefixConfig (input : MethodInput d)
    (f0 : ℝ) (g0 : Vec d) (G : ℝ) : AnchorConfig d :=
  { q := conjugateExponent input.p
    x₀ := input.x0
    f₀ := f0
    g₀ := g0
    G := G
    M₀ := input.M0 }
inductive AnchorPrefixState (d : ℕ) where
  | needX0 (input : MethodInput d)
  | anchoring (input : MethodInput d) (f0 : ℝ) (g0 : Vec d)
      (G : ℝ) (epoch : ℕ)
  | earlyDone (input : MethodInput d)
  | accepted (input : MethodInput d) (f0 : ℝ) (g0 : Vec d)
      (G : ℝ) (epoch : ℕ)
noncomputable def anchorPrefixAction : AnchorPrefixState d →
    Action d (AnchorPrefixState d)
  | .needX0 input =>
      .query input.x0 fun observation =>
        let q := conjugateExponent input.p
        let G := lpNorm q observation.gradient
        if G ≤ input.eps then
          .earlyDone input
        else
          .anchoring input observation.value observation.gradient G 0
  | .anchoring input f0 g0 G epoch =>
      let cfg := anchorPrefixConfig input f0 g0 G
      let D := anchorRadius cfg.G cfg.M₀ epoch
      let y := anchorProbePoint cfg.q cfg.x₀ cfg.g₀ cfg.G cfg.M₀ epoch
      .query y fun observation =>
        if observation.value ≤ cfg.f₀ - cfg.G * D / 2 then
          .accepted input f0 g0 G epoch
        else
          .anchoring input f0 g0 G (epoch + 1)
  | .earlyDone input => .done input.x0
  | .accepted input f0 g0 G epoch =>
      let cfg := anchorPrefixConfig input f0 g0 G
      .done (anchorProbePoint cfg.q cfg.x₀ cfg.g₀ cfg.G cfg.M₀ epoch)
noncomputable def anchorPrefixMethod (d : ℕ) : FirstOrderMethod d where
  State := AnchorPrefixState d
  initial := AnchorPrefixState.needX0
  action := anchorPrefixAction
end O3


