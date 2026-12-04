-- Prove2me | Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WithRightAction
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_WithRightAction
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T19:12:33.97151+00:00
-- url     : https://prove2.me/theorems/55db450e-7b99-5568-a649-b23b5b6babe5
-- title:
--   With Right Action
-- statement:
--   Definitions and structural lemmas for With Right Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WithRightAction.lean

import Mathlib
import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_30.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsPlaceWithVectors
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Theorems.hex_f6.hex_fc.Thm_Formalism_FourierDecayAlt_P_B2x3_haarG
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_cc.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_z_mem
import Theorems.hex_08.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx3_F_z_mem
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace GlobalTheory.WithRightAction
noncomputable def withRight {k r : ℕ} {Wp Wq Wq' : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [NormedAddCommGroup Wq'] [InnerProductSpace ℂ Wq']
    (Bs : B.RealPlaceData k r Wp Wq) (π'' : B.Mat k r → (Wq' →L[ℂ] Wq')) (u' : ℕ → ℝ)
    (h : Q.IsType k r Bs.z' π'' u') : B.RealPlaceData k r Wp Wq' :=
  { z := Bs.z, z' := Bs.z', π := Bs.π, π' := π'', μG := Bs.μG, μW := Bs.μW, μN := Bs.μN, μW' := Bs.μW',
    μsec := Bs.μsec, χ := Bs.χ, k_pos := Bs.k_pos, z_mem := Bs.z_mem, z'_mem := Bs.z'_mem, T_pos := Bs.T_pos,
    T'_pos := Bs.T'_pos, π_rep := Bs.π_rep, π'_rep := h.2.1, π_unitary := Bs.π_unitary, π'_unitary := h.2.2.2.1,
    π_cont := Bs.π_cont, π'_cont := h.2.2.1, haarG := Bs.haarG, haarW := Bs.haarW, haarN := Bs.haarN,
    haarW' := Bs.haarW', sec := Bs.sec, χ_smooth := Bs.χ_smooth, χ_supp := Bs.χ_supp, χ_int := Bs.χ_int }
end GlobalTheory.WithRightAction


