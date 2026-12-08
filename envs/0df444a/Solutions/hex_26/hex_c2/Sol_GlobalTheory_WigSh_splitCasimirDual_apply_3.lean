-- Prove2me | solution 3 for GlobalTheory.WigSh.splitCasimirDual_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:53:34.400326+00:00
-- url     : https://prove2.me/submissions/632cdfe3-c9ba-415a-8f6a-1280a3f7bf1b

import Mathlib
import Definitions.hex_b8.hex_6f.Def_Formalism_HermitianCurvature_CapelliDeterminantAndBranching
import Definitions.hex_aa.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IrreducibleCapelliModules
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_7b.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Jets_Imports
import Definitions.hex_13.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitCasimirEigenspaceIrreducibleDualStandardStatement
import Definitions.hex_ff.hex_30.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ReducedWignerCoefficientLoweringStatement
import Definitions.hex_c0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WignerExtremeNeZero
import Definitions.hex_77.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PieriLoweringStepGlTensorDualStandard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
noncomputable section
open GlobalTheory GlobalTheory.WigSh
theorem solution {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ}
    (E : Fin (n + 1) → Fin (n + 1) → Module.End ℂ V) (y : PiLp 2 (fun _ : Fin (n + 1) => V))
    (a : Fin (n + 1)) : splitCasimirDual E y a = ∑ c, E a c (y c) := by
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
  | (try unfold splitCasimirDual; first | rfl | simp_all | ring | omega | grind | aesop)
