-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBPEq.shiftAtR_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:29:17.469485+00:00
-- url     : https://prove2.me/submissions/ff717387-cc74-4c47-b378-e69175d1eeaf

import Definitions.hex_f0.hex_56.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CellIdentityShifted
import Definitions.hex_43.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftAtRExistsEq
import Theorems.hex_65.hex_67.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_up
import Theorems.hex_ee.hex_86.Thm_Formalism_FourierDecayAlt_P_CutBPEq_cell_identity_shifted
import Theorems.hex_b1.hex_db.Thm_Formalism_FourierDecayAlt_P_CutBPEq_shiftAtR_of_parts
import Theorems.hex_6a.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pp
import Theorems.hex_93.hex_d9.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_lower
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBPEq
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TBB Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [instance] WigData.iNp WigData.iIp WigData.iFp WigData.iNm WigData.iIm WigData.iFm
namespace Formalism.FourierDecayAlt.P.CutBPEq
theorem _root_.solution (hW : WigExists) (hPS : PlaceSwapExists) : ∃ c₃ : ℝ, ∀ (P : M.Par) (Wp Wq : Type)
    [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
    (p : KB.Pl P Wp Wq) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (b : ℝ) (n₀ l : ℕ) (A₀ : ℝ),
    (∀ i ∈ Finset.Ico 1 P.k, P.u' (i + 1) + 1 ≤ P.u' i) →
    1 ≤ l → l < P.k → (2 * n₀ + 1 : ℝ) ≤ P.u' l - P.u' (l + 1) → 3 ≤ b →
    (∀ i ∈ Finset.Icc 1 P.k, |P.u' i| ≤ b) →
    (shP P P.u (uPlus P.u' l n₀)).OK → (shP P P.u (uMinus P.u' l n₀)).OK →
    c₃ * ((P.r : ℝ) + 1) ^ 2 * ((P.r : ℝ) * ((2 * P.r + P.k + 1 : ℕ) : ℝ) + 1) ≤ A₀ → B.InCC A₀ 1 f →
    ∃ S : ShiftAtR p f b n₀, S.up = P.u ∧ S.up' = uPlus P.u' l n₀ ∧ S.um = P.u ∧ S.um' = uMinus P.u' l n₀ ∧
      S.pp.l0 = l + 1 ∧ S.pm.l0 = l := by
  obtain ⟨c₃, hc⟩ := shiftAtR_of_parts cell_identity_shifted
  refine ⟨c₃, ?_⟩
  intro P Wp Wq _ _ _ _ _ _ p f b n₀ l A₀ hdec hl1 hlk hposition hb hub hOKp hOKm hA hf
  obtain ⟨-, hz, hz', -, -, -, htype⟩ := p.hP
  obtain ⟨W⟩ := hW P.k P.r p.T.base.z p.T.base.z' Wq p.T.base.π' P.u' l n₀ b hz hz' p.T.base.T_pos
    p.T.base.T'_pos htype hdec hl1 hlk hposition hb hub
  obtain ⟨pp, hpT, hpπ, hpl⟩ := hPS P Wp Wq W.Wqp p (uPlus P.u' l n₀) W.πp (l + 1) W.typeP hOKp (by omega)
    (by omega)
  obtain ⟨pm, hmT, hmπ, hml⟩ := hPS P Wp Wq W.Wqm p (uMinus P.u' l n₀) W.πm l W.typeM hOKm hl1 (le_of_lt hlk)
  obtain ⟨S, h1, h2, h3, h4, h5, h6⟩ := hc P Wp Wq W.Wqp W.Wqm p f b n₀ A₀ P.u (uPlus P.u' l n₀) P.u
    (uMinus P.u' l n₀) pp pm W.Ap W.Am hpT hmT (hpπ ▸ W.equivP) (hmπ ▸ W.equivM) W.polyP W.polyM W.upperP
    W.upperM W.lower hA hf
  exact ⟨S, h1, h2, h3, h4, h5.trans hpl, h6.trans hml⟩
end Formalism.FourierDecayAlt.P.CutBPEq
