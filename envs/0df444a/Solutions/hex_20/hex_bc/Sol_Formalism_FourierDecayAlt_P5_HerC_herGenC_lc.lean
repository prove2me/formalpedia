-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerC.herGenC_lc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:15:05.114584+00:00
-- url     : https://prove2.me/submissions/36ba4d36-412d-44d1-837e-b9a976e74aa8

import Definitions.hex_9c.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StepFormCptAllOfStepFormAll
import Definitions.hex_ba.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerAnalyticFOfCls
import Definitions.hex_1c.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferWordEntriesMem
import Definitions.hex_92.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpLEqZeroOfEventually
import Theorems.hex_d0.hex_96.Thm_Formalism_FourierDecayAlt_P5_HerC_mul_lc
import Theorems.hex_35.hex_d5.Thm_Formalism_FourierDecayAlt_P5_HerC_op_lc
import Theorems.hex_49.hex_2a.Thm_Formalism_FourierDecayAlt_P5_HerC_neg_lc
import Theorems.hex_85.hex_1a.Thm_Formalism_FourierDecayAlt_P5_HerC_mkPair_mem_preservingAlgebra
import Theorems.hex_7d.hex_c3.Thm_Formalism_FourierDecayAlt_P5_HerC_UUiw_mem
import Theorems.hex_22.hex_f3.Thm_Formalism_FourierDecayAlt_P5_HerA_bT_mem
import Theorems.hex_92.hex_0a.Thm_Formalism_FourierDecayAlt_P5_HerA_io_mem
import Theorems.hex_e6.hex_12.Thm_Formalism_FourierDecayAlt_P5_io_mem
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
variable {P : M.Par} {z z' : Fin (2 * P.r + P.k + 1) → ℂ} {π : Mx P.k P.r → (Wp →L[ℂ] Wp)}
  {π' : Mx P.k P.r → (Wq →L[ℂ] Wq)} {L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r}
  {st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))} {l0 : ℕ} {D : B.RealPlaceData P.k P.r Wp Wq}
namespace Formalism.FourierDecayAlt.P5.HerC
theorem _root_.solution (X : ActualOps P.k P.r z z' π π') (hAL : IsActualLevel X L)
    (hJ : ∀ (F : Mx P.k P.r → (Wq →L[ℂ] Wp)) (Φ : RadSp P.k P.r z z' π π'), JFOKCpt P z z' F →
      IsRadJF P z z' π π' D F Φ → Φ ∈ lcSub P.k P.r z z' π π')
    {i : Fin (P.r + 1)} {Φ : RadSp P.k P.r z z' π π'} (h : HerGenC S P z z' π π' L st l0 D i Φ) :
    Φ ∈ lcSub P.k P.r z z' π π' := by
  have hsite : ∀ l : Fin P.r, (site L l).p ∈ presAlg (lcSub P.k P.r z z' π π') ∧
      (site L l).c ∈ presAlg (lcSub P.k P.r z z' π π') ∧ (site L l).ci ∈ presAlg (lcSub P.k P.r z z' π π') := by
    intro l
    refine ⟨?_, ?_, ?_⟩
    · show L.p l ∈ _
      rw [hAL.1 l]; exact mkPair_mem_preservingAlgebra (op_lc X l 0) (neg_lc (op_lc X l 3))
    · show L.c l ∈ _
      rw [hAL.2.2.1 l]; exact mkPair_mem_preservingAlgebra (op_lc X l 1) (op_lc X l 4)
    · show L.ci l ∈ _
      rw [hAL.2.2.2.1 l]; exact mkPair_mem_preservingAlgebra (op_lc X l 2) (op_lc X l 5)
  induction h with
  | jf F Φ hF hΦ => exact hJ F Φ hF hΦ
  | slice l w a b Φ _ _ ih =>
    obtain ⟨hp, hc, hci⟩ := hsite l
    exact (Formalism.FourierDecayAlt.P5.HerA.bT_mem (site L l) hp hc hci w a b).1 Φ ih
  | waveC l w s Wv Wv' a b Φ _ h1 h2 _ ih =>
    have hm : (Vw (mkP Wv Wv') s w : SlopeTestRemainingChoices S (Pr (RadSp P.k P.r z z' π π'))) ∈
        entSub (presAlg (lcSub P.k P.r z z' π π')) :=
      (entSub _).mul_mem (Formalism.FourierDecayAlt.P5.HerA.io_mem (mkPair_mem_preservingAlgebra (mul_lc h1) (mul_lc h2))) (UUiw_mem s w)
    exact (hm a b).1 Φ ih
  | waveZ w s Wv Wv' a b Φ _ h1 h2 _ ih =>
    have hm : (Vw (mkP Wv Wv') s w : SlopeTestRemainingChoices S (Pr (RadSp P.k P.r z z' π π'))) ∈
        entSub (presAlg (lcSub P.k P.r z z' π π')) :=
      (entSub _).mul_mem (Formalism.FourierDecayAlt.P5.HerA.io_mem (mkPair_mem_preservingAlgebra (mul_lc h1) (mul_lc h2))) (UUiw_mem s w)
    exact (hm a b).1 Φ ih
end Formalism.FourierDecayAlt.P5.HerC
