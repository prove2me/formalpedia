-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.exhaustion_of_radial_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:22:30.231719+00:00
-- url     : https://prove2.me/submissions/e5755a36-8550-40fa-b682-10b837d32d23

import Definitions.hex_28.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadTopOfParts
import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_14.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaCompactSupport
import Definitions.hex_ba.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBTAsm
import Definitions.hex_d1.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadTopOfRadialExhaustion
import Theorems.hex_bf.hex_55.Thm_Formalism_FourierDecayAlt_P_PBN_isRadOf_congr
import Theorems.hex_4a.hex_7b.Thm_Formalism_FourierDecayAlt_P_PBN_radExists
import Theorems.hex_db.hex_4e.Thm_Formalism_FourierDecayAlt_P_PBN_vecV_eq_of_rad
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_d9.hex_b3.Thm_Formalism_FourierDecayAlt_P_density_constant
import Theorems.hex_11.hex_26.Thm_Formalism_FourierDecayAlt_P_theta_compact_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : PBI.ExhPic → PBI.Exh := by
  intro hPic Wp Wq _ _ _ _ _ _ P p F w X μ L st Cb hD hdd hF hcut e h hh
  obtain ⟨X₀, μ₀, L₀, st₀, hD₀, hTL⟩ := p.hΘ
  obtain ⟨F₁, F₂, hF₁, hF₂, hloc, hpic, hii⟩ :=
    hPic Wp Wq P p F w X μ L st Cb X₀ μ₀ L₀ st₀ hD hD₀ hTL hdd hF hcut e h hh
  obtain ⟨F', hF', hagree, hVeq⟩ := theta_compact_support Wp Wq P p F₁ w e Cb hdd hF₁ hcut
  refine ⟨F₂, hF₂, fun ζ => ?_, hii⟩
  obtain ⟨Φ₁, hΦ₁⟩ := PBN.radExists p hF₁
  have hΘpic := hTL w hcut F₁ hF₁ Φ₁ hΦ₁ e
  have hF'pic := PBN.isRadOf_congr p.T.base hΘpic hagree
  rw [hloc ζ, hVeq]
  exact PBN.vecV_eq_of_rad density_constant p hF' hF₂ hF'pic (hpic Φ₁ hΦ₁) _
end Formalism.FourierDecayAlt.P
