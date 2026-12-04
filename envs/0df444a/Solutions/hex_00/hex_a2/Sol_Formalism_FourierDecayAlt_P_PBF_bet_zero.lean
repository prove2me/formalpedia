-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.bet_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:15:34.799965+00:00
-- url     : https://prove2.me/submissions/b8a22ca1-5d51-4629-8acf-929b70c1be43

import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Definitions.hex_01.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PictureMemLevelZeroClass
import Definitions.hex_00.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormZeroEqSlotPairingOfLe
import Theorems.hex_04.hex_66.Thm_Formalism_FourierDecayAlt_P5_HerA_pairLev_zero_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.Q Formalism.QuantumDeterminants
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
    [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
    {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)} (μ : MeasureTheory.Measure (Mt k r))
    (v : RadSp k r z z' π π') : bet μ 0 v = 0 := by
  unfold bet; exact pairLev_zero_left v _
end Formalism.FourierDecayAlt.P.PBF
