-- Prove2me | Definitions.hex_58.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:09:50.623355+00:00
-- url     : https://prove2.me/theorems/5862ef5d-9432-40a4-b289-5c8e4f0d4ed7
-- title:
--   Shift Zero
-- statement:
--   Definitions and structural lemmas for Shift Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftZero.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace GlobalTheory.Et.TrivTors
abbrev triv (n : ℕ) (V : Scheme.{0}) : Scheme.{0} := ∐ fun _ : ZMod n => V
abbrev proj (n : ℕ) (V : Scheme.{0}) : triv n V ⟶ V := Sigma.desc fun _ => 𝟙 V
def shift (n : ℕ) (V : Scheme.{0}) (k : ZMod n) : triv n V ⟶ triv n V :=
  Sigma.desc fun h => Sigma.ι (fun _ : ZMod n => V) (h + k)
def idx (n : ℕ) (V : Scheme.{0}) : C(↥(triv n V), ZMod n) :=
  ⟨fun x => ((sigmaMk (fun _ : ZMod n => V)).symm x).1,
    (continuous_sigma fun _ => continuous_const).comp (sigmaMk (fun _ : ZMod n => V)).symm.continuous⟩
variable {n : ℕ} {V : Scheme.{0}}
end GlobalTheory.Et.TrivTors
end


