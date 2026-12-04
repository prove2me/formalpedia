-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PTieH.wordOK_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:11:50.097698+00:00
-- url     : https://prove2.me/submissions/6bcf2b23-e8e5-49c6-a735-c270a3b6833c

import Definitions.hex_66.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelTransport
import Definitions.hex_68.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermMulVecMulVec
import Definitions.hex_3e.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtieLevTransportHerOf
import Theorems.hex_93.hex_f7.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_inv
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_ec.hex_47.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_inv
import Theorems.hex_87.hex_a3.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_inv
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_43.hex_5a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_inv
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PTieH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.PTieB Formalism.FourierDecayAlt.P.PTieL
namespace Formalism.FourierDecayAlt.P.PTieH
theorem _root_.solution {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] {P : M.Par} {z z' : Fin (2 * P.r + P.k + 1) → ℂ} {π : Mx P.k P.r → (Wp →L[ℂ] Wp)}
    {π' : Mx P.k P.r → (Wq →L[ℂ] Wq)} {X : ActualOps P.k P.r z z' π π'} {μ : Measure (Mt P.k P.r)}
    {L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r} {st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))} {l0 j : ℕ}
    {zj zj' : Fin (2 * (P.r - j) + P.k + 1) → ℂ} {πj : Mx P.k (P.r - j) → (Wp →L[ℂ] Wp)}
    {πj' : Mx P.k (P.r - j) → (Wq →L[ℂ] Wq)} {Xj : ActualOps (JC.parLev P j).k (JC.parLev P j).r zj zj' πj πj'}
    {μj : Measure (Mt P.k (P.r - j))} {Lj : R.LevelData (Pr (RadSp P.k (P.r - j) zj zj' πj πj')) (P.r - j)}
    {stj : Fr.Start (Pr (RadSp P.k (P.r - j) zj zj' πj πj'))}
    (hD : IsData P z z' π π' X μ L st l0) (hDj : IsData (JC.parLev P j) zj zj' πj πj' Xj μj Lj stj l0)
    {S : Type} [Fintype S] [DecidableEq S] {w : List (Wd.Letter ℂ S)} (hw : WordOK P z z' π π' st l0 w) :
    WordOK (JC.parLev P j) zj zj' πj πj' stj l0 w := by
  obtain ⟨⟨hA1, hA2, hA3, hA4⟩, hw2, hw3⟩ := hw
  have hq : stj.q = st.q := hDj.2.2.2.2.1.trans hD.2.2.2.2.1.symm
  have hinv : stj.inv = st.inv := hDj.2.2.2.2.2.1.trans hD.2.2.2.2.2.1.symm
  refine ⟨⟨hA1, hA2, fun l hl => ?_, hA4⟩, hw2, hw3⟩
  rw [hq, hinv]
  exact hA3 l hl
end Formalism.FourierDecayAlt.P.PTieH
