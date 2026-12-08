-- Prove2me | solution 3 for PositivityTheory.ThKW.rowsL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:23:06.374883+00:00
-- url     : https://prove2.me/submissions/26303f30-30c0-47f6-a2f6-428669b3624c

import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_8d.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsAlt
import Definitions.hex_06.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDualFamilySelfDualHermitianSpace
import Definitions.hex_1e.hex_dd.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_RowsStackRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM
open PositivityTheory PositivityTheory.ThKW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {ξ₀ : E}
theorem solution {m : ℕ} (f : Fin nT → Fin m) (M : Matrix (Fin m) (Fin nS) E) (i j) : rowsL f M i j = M (f i) j := by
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
  | (try unfold rowsL; first | rfl | simp_all | ring | omega | grind | aesop)
