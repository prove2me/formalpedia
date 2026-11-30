-- Prove2me | Definitions.hex_7e.hex_67.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_LeafHypothesesConst
-- name    : Development_AbelianVarietyTheory_Counterexamples_RotationExamples_LeafHypothesesConst
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T04:36:09.688819+00:00
-- url     : https://prove2.me/theorems/7e67c8b2-6c6e-5ebe-a278-3b14f33d3768
-- title:
--   Leaf Hypotheses Const
-- statement:
--   Definitions and structural lemmas for Leaf Hypotheses Const, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/LeafHypothesesConst.lean

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw lw)
open Formalism.PairingDivisionLocalBalance (Pl wt HtLe meanInf)
open Formalism.L2.Indef Formalism.L2.Indef.Tree
noncomputable section
namespace GlobalTheory.LeafRestExamples
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K}
def constRecord (Df : DefSide Bs) (n : ℕ) (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ)
    (M : Submodule (𝓞 K) (Fin n → K)) (t : ℕ) : FunData K Df where
  n := n
  X' := X
  M := M
  vmu := fun _ => 0
  Tf := ∅
  dF := fun _ => 0
  m := 2
  rq := fun _ _ => 1
  dl := fun _ => 0
  Sd := ∅
  Se := ∅
  N0 := fun _ _ _ => 0
  zA := fun _ => 1
  zA' := fun _ => 1
  zT := fun _ _ => 1
  zTd := fun _ _ _ => 1
  gT := fun _ _ _ => 0
  ch := fun _ => true
  dd := fun _ => 0
  hd := fun _ => 0
  yy := fun _ => 0
  Sq := Unit
  S0 := ∅
  sv0 := ()
  cc := fun _ => 0
  qq := fun _ => 0
  f := 16
  k := 16
  tt := t
  cl := fun _ _ => 0
  g1 := 0
  g2 := 0
  pd := 0
  pd' := 0
  dE := 0
  Bw := 1
def truncZero (y : ℝ) : ℤ := if 0 ≤ y then ⌊y⌋ else ⌈y⌉
end GlobalTheory.LeafRestExamples


