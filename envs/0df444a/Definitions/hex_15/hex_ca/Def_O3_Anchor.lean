-- Prove2me | Definitions.hex_15.hex_ca.Def_O3_Anchor
-- name    : O3_Anchor
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:10:23.231275+00:00
-- url     : https://prove2.me/theorems/15ca61be-c6ff-5792-b626-d1a3e4ed62d1
-- title:
--   Anchor
-- statement:
--   Definitions and structural lemmas for Anchor, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Anchor.lean

import Definitions.hex_e0.hex_87.Def_O3_Oracle
set_option autoImplicit true
namespace O3
def LipschitzGradient {d : ℕ} (p q L : ℝ) (grad : Point d → Point d) : Prop :=
  ∀ x y, lpNorm q (grad x - grad y) ≤ L * lpNorm p (x - y)
noncomputable def secantScale {d : ℕ} (p q : ℝ) (grad : Point d → Point d)
    (x₀ z₀ : Point d) : ℝ :=
  lpNorm q (grad z₀ - grad x₀) / lpNorm p (z₀ - x₀)
def FirstOrderConvex {d : ℕ} (f : Point d → ℝ) (grad : Point d → Point d) : Prop :=
  ∀ x y, f x + pairing (grad x) (y - x) ≤ f y
def AnchorTest {d : ℕ} (f : Point d → ℝ) (x₀ : Point d) (G D : ℝ)
    (y : Point d) : Prop :=
  f y ≤ f x₀ - G * D / 2
noncomputable def anchorNormingVector {d : ℕ} (q : ℝ) (g : Vec d) : Vec d :=
  fun i =>
    ((SignType.sign (g i) : ℝ) * |g i| ^ (q - 1)) /
      (lpNorm q g) ^ (q - 1)
noncomputable def anchorScale (M₀ : ℝ) (epoch : ℕ) : ℝ :=
  (2 : ℝ) ^ epoch * M₀
noncomputable def anchorRadius (G M₀ : ℝ) (epoch : ℕ) : ℝ :=
  G / anchorScale M₀ epoch
noncomputable def anchorProbePoint {d : ℕ} (q : ℝ) (x₀ g₀ : Vec d)
    (G M₀ : ℝ) (epoch : ℕ) : Vec d :=
  x₀ - anchorRadius G M₀ epoch • anchorNormingVector q g₀
structure AnchorConfig (d : ℕ) where
  q : ℝ
  x₀ : Vec d
  f₀ : ℝ
  g₀ : Vec d
  G : ℝ
  M₀ : ℝ
structure AnchorResult (d : ℕ) where
  epoch : ℕ
  acceptedScale : ℝ
  acceptedRadius : ℝ
  acceptedPoint : Vec d
  observations : OracleTrace d
noncomputable def runAnchor {d : ℕ} (oracle : PairOracle d) (cfg : AnchorConfig d) :
    ℕ → ℕ → OracleTrace d → Option (AnchorResult d)
  | 0, _, _ => none
  | fuel + 1, epoch, history =>
      let M := anchorScale cfg.M₀ epoch
      let D := anchorRadius cfg.G cfg.M₀ epoch
      let y := anchorProbePoint cfg.q cfg.x₀ cfg.g₀ cfg.G cfg.M₀ epoch
      let observation := oracle.observe y
      let history' := history ++ [observation]
      if oracle.value y ≤ cfg.f₀ - cfg.G * D / 2 then
        some
          { epoch := epoch
            acceptedScale := M
            acceptedRadius := D
            acceptedPoint := y
            observations := history' }
      else runAnchor oracle cfg fuel (epoch + 1) history'
theorem exists_anchor_scale_ge {M₀ L : ℝ} (hM₀ : 0 < M₀) :
    ∃ epoch, L ≤ anchorScale M₀ epoch := by
  obtain ⟨epoch, hepoch⟩ :=
    pow_unbounded_of_one_lt (L / M₀) (by norm_num : (1 : ℝ) < 2)
  refine ⟨epoch, ?_⟩
  rw [anchorScale, ← div_le_iff₀ hM₀]
  exact hepoch.le
noncomputable def anchorScaleCap (M₀ L : ℝ) (hM₀ : 0 < M₀) : ℕ :=
  Nat.find (exists_anchor_scale_ge (L := L) hM₀)
end O3


