-- Prove2me | solution 1 for GlobalTheory.WithRightAction.exists_place_other_right_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:33:16.807391+00:00
-- url     : https://prove2.me/submissions/2cadeaef-7860-430a-bf2a-e2181d0f428c

import Mathlib
import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_30.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsPlaceWithVectors
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WithRightAction
import Theorems.hex_de.hex_a7.Thm_Formalism_FourierDecayAlt_P_HaarMassHermitianCurvature_frameVec_facts
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_34.hex_ba.Thm_Formalism_FourierDecayAlt_P_TLA_M2_g1
import Theorems.hex_94.hex_99.Thm_Formalism_FourierDecayAlt_P_TLA_M2_g2
import Theorems.hex_45.hex_38.Thm_Formalism_FourierDecayAlt_P_TLA_M2_g3
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_da.hex_c0.Thm_Formalism_FourierDecayAlt_P_actual_operators_exist
import Theorems.hex_1f.hex_be.Thm_Formalism_FourierDecayAlt_P_exists_normalized_tower
import Theorems.hex_b6.hex_49.Thm_Formalism_FourierDecayAlt_P_level_start_actual
import Theorems.hex_03.hex_68.Thm_Formalism_FourierDecayAlt_P_top_lift_exists
import Theorems.hex_45.hex_34.Thm_Formalism_FourierDecayAlt_P_type_projectors_exist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open GlobalTheory GlobalTheory.WithRightAction
namespace GlobalTheory.WithRightAction
theorem _root_.solution : ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (P : M.Par) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] (Wq : Type) [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (Wq' : Type) [NormedAddCommGroup Wq'] [InnerProductSpace ℂ Wq'] [FiniteDimensional ℂ Wq'] (p : KB.Pl P Wp Wq) (u u' : ℕ → ℝ) (π'' : B.Mat P.k P.r → (Wq' →L[ℂ] Wq')) (l0 : ℕ), Q.IsPlace (⟨P.k, P.r, P.T, P.T', u, u'⟩ : M.Par) p.T.base.z p.T.base.z' p.T.base.π π'' → 1 ≤ l0 → l0 ≤ P.k → ∃ q : KB.Pl (⟨P.k, P.r, P.T, P.T', u, u'⟩ : M.Par) Wp Wq', q.l0 = l0 ∧ q.T.base.z = p.T.base.z ∧ q.T.base.z' = p.T.base.z' ∧ q.T.base.π = p.T.base.π ∧ q.T.base.π' = π'' ∧ q.ν' = p.ν' ∧ q.m₀ = p.m₀ ∧ KB.InDDplus2 (⟨P.k, P.r, P.T, P.T', u, u'⟩ : M.Par) q.l0 q.T.base Cb q.Θ := by
  obtain ⟨Cb, hCb, hTL⟩ := Formalism.FourierDecayAlt.P.top_lift_exists
  refine ⟨Cb, hCb, ?_⟩
  intro P Wp _ _ _ Wq _ _ _ Wq' _ _ _ p u u' π'' l0 hPl hl1 hl2
  obtain ⟨T, h1, h2, h3, h4, hN⟩ := Formalism.FourierDecayAlt.P.exists_normalized_tower P.k P.r Wp Wq'
    (withRight p.T.base π'' u' hPl.2.2.2.2.2.2)
  change T.base.z = p.T.base.z at h1
  change T.base.z' = p.T.base.z' at h2
  change T.base.π = p.T.base.π at h3
  change T.base.π' = π'' at h4
  have hPT : Q.IsPlace (⟨P.k, P.r, P.T, P.T', u, u'⟩ : M.Par) T.base.z T.base.z' T.base.π T.base.π' := by
    rw [h1, h2, h3, h4]; exact hPl
  have hF : D.IsBaseFrame T.base p.ν' p.m₀ := by
    have := p.hF
    unfold D.IsBaseFrame at this ⊢
    rw [h1, h2]; exact this
  obtain ⟨-, μ, -, -, ⟨-, hμ, -⟩, -⟩ := p.hΘ
  obtain ⟨X⟩ := Formalism.FourierDecayAlt.P.actual_operators_exist _ _ _ _ _ _ _ hPT
  obtain ⟨L, st, g1, g2, g3, g4, g5, g6⟩ := Formalism.FourierDecayAlt.P.level_start_actual _ _ _ _ _ _ _ hPT X l0
  have hD : P5.IsData (⟨P.k, P.r, P.T, P.T', u, u'⟩ : M.Par) T.base.z T.base.z' T.base.π T.base.π' X μ L st l0 :=
    ⟨hPT, hμ, g1, g2, g3, g4, g5, g6⟩
  obtain ⟨f1, f2, f3⟩ := Formalism.FourierDecayAlt.P.HaarMassHermitianCurvature.frameVec_facts T.base p.ν' p.m₀ hF
  obtain ⟨Θ, hI, hC⟩ := hTL Wp Wq' (⟨P.k, P.r, P.T, P.T', u, u'⟩ : M.Par) T.base X μ L st l0 hl1 hl2 hD
  obtain ⟨TP⟩ := Formalism.FourierDecayAlt.P.type_projectors_exist Wp Wq' (⟨P.k, P.r, P.T, P.T', u, u'⟩ : M.Par)
    T.base.z T.base.z' T.base.π T.base.π' (p.m₀.mulVec p.ν') hPT f1 f2 f3
  exact ⟨⟨l0, T, p.ν', p.m₀, Θ, TP, ⟨hl1, hl2, p.hl.2.2⟩, hN, hF, hPT, ⟨X, μ, L, st, hD, hI⟩⟩,
    rfl, h1, h2, h3, h4, rfl, rfl, hC⟩
end GlobalTheory.WithRightAction
