-- Prove2me | solution 4 for GlobalTheory.ParHeckeSupp.toAD_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:45:01.681629+00:00
-- url     : https://prove2.me/submissions/8f6f3f5b-5c30-480e-a025-1b252076bfe3

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_11.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MonomialOfClean
import Definitions.hex_03.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwoBlockParahoricLowerBlockDetTameCharacter
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_a1.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SupportParahoricBiTransformingLeviDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ParHeckeSupp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
theorem solution (g : GL (Fin (Fintype.card A + Fintype.card D)) k) (x y : A ⊕ D) :
    (toAD k A D g : Matrix (A ⊕ D) (A ⊕ D) k) x y = (g : Matrix _ _ k) (numE x) (numE y) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold numE; first | rfl | simp_all | ring | omega | grind | aesop)
