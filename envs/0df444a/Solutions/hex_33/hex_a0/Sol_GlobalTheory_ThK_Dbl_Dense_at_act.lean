-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Dense.at_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:37:11.836423+00:00
-- url     : https://prove2.me/submissions/047f2ad7-d26e-44bd-b029-82dc50362995

import Mathlib
import Definitions.hex_ec.hex_00.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsRealStructure
import Definitions.hex_7b.hex_ac.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_SchwartzDqTendsto
import Definitions.hex_c0.hex_36.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RealInvL
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Dense
open scoped TensorProduct NNReal ENNReal Matrix SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {κ : Type} [Fintype κ]
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
variable {M : Model σ Y W} {ψ : AddChar (AF F) ℂ} {om : Rep σ Y W} {k : UA σ Y.J × UA σ W.J}
namespace GlobalTheory.ThK.Dbl.Dense
theorem _root_.solution (k : UA σ Y.J × UA σ W.J) {u : Matrix (Fin n) (Fin d) (AE F E)} (hu : At (evI F) u) :
    At (evI F) (actAB (cA σ) k u) := fun s hs => by
  rw [actAB, ← Matrix.smul_mul, ← Matrix.mul_smul, hu s hs, Matrix.mul_zero, Matrix.zero_mul]
end GlobalTheory.ThK.Dbl.Dense
