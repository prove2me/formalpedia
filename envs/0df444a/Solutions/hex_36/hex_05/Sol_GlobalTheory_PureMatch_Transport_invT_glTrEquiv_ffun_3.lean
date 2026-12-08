-- Prove2me | solution 3 for GlobalTheory.PureMatch.Transport.invT_glTrEquiv_ffun
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:03:44.344883+00:00
-- url     : https://prove2.me/submissions/705b97d6-af6a-4b8b-ab6c-203c9a318ddb

import Mathlib
import Definitions.hex_9f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousComplEquivSymm
import Definitions.hex_9b.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaFunctionTransportLocalFieldIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
open GlobalTheory.SplitFlip GlobalTheory.FlipMatch GlobalTheory.FlipMatch.FieldTransport GlobalTheory.PureMatch.Transport
noncomputable section
open GlobalTheory GlobalTheory.PureMatch GlobalTheory.PureMatch.Transport
variable {k k' : Type} [Field k] [Field k'] {A A' D A₂ A₂' D₂ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype D] [DecidableEq D] [Fintype A₂] [DecidableEq A₂] [Fintype A₂'] [DecidableEq A₂'] [Fintype D₂] [DecidableEq D₂]
theorem solution (j : k ≃+* k') (e : D₂ ≃ D) (g : GL D k) :
    (invT (glTrEquiv j e g)).val = trM j e e (invT g).val := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold invT; try unfold glTrEquiv; try unfold val; first | rfl | ring | abel | norm_num | simp_all | grind)
