-- Prove2me | solution 2 for GlobalTheory.TopInv.ite_ctx
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:46:49.925848+00:00
-- url     : https://prove2.me/submissions/116f3c95-d77a-4c54-9719-b271baaa1d1f

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
theorem solution {α : Type} {b c : Prop} {db : Decidable b} {dc : Decidable c} {x y u : α} (h : b ↔ c) (ht : c → x = u) :
    @ite _ b db x y = @ite _ c dc u y := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold ite; first | tauto | simp_all | grind | aesop)
