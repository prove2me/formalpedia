-- Prove2me | solution 1 for GlobalTheory.KeyOriginCut.keyOrigin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:05:28.734888+00:00
-- url     : https://prove2.me/submissions/81e009c7-ebae-493d-95c6-0b5aaa6c9df8

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_20.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictHenselisationPrimeEqStatement
import Definitions.hex_e7.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianModelTorsorOriginStatement
import Definitions.hex_0d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorPointOverStrictHenselisationNoetherianNormStatement
import Definitions.hex_7a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorTrivialStrictHenselisationOrigin
import Theorems.hex_17.hex_4a.Thm_GlobalTheory_T_exists_noetherian_model_torsor_origin
import Theorems.hex_04.hex_69.Thm_GlobalTheory_T_strict_henselisation_prime_eq
import Theorems.hex_35.hex_59.Thm_GlobalTheory_T_torsor_point_over_strictHenselisation_noetherianNormal
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.KeyOriginCut
namespace GlobalTheory.KeyOriginCut
theorem _root_.solution : GlobalTheory.LocAcyc.KeyOrigin := by
  have h₁ := GlobalTheory.T.strict_henselisation_prime_eq
  have h₂ := GlobalTheory.T.exists_noetherian_model_torsor_origin
  have h₃ := GlobalTheory.T.torsor_point_over_strictHenselisation_noetherianNormal
  unfold GlobalTheory.LocAcyc.KeyOrigin GlobalTheory.LocAcyc.KeyLocalWith GlobalTheory.LocAcyc.TorsorsTrivial
  intro T O _ _ _ _ _ _ _ _ hT P _ φ hφ hsh hPm hS q hq hqu D _ _ hfin hproj hff act hbij
  obtain ⟨E, _, _, _, _, _, Q, _, hQ, j, hj, ψ, hψ, D₁, _, _, act₁, htors₁, hpull₁⟩ :=
    h₁ T O hT P φ hφ hsh hS q hq hqu D act ⟨hfin, hproj, hff, hbij⟩
  obtain ⟨A, _, _, _, _, _, _, i, hi, hil, hqA, EA, _, _, _, _, _, QA, _, hQA, jA, hjA, ψA, hψA,
    DA, _, _, actA, htorsA, hpullA⟩ := h₂ T O hT q hq hqu E Q hQ j hj ψ hψ D₁ act₁ htors₁
  obtain ⟨σ, hσ⟩ :=
    h₃ T O hT P φ hφ hsh hS q hq hqu A i hi hil hqA EA QA hQA jA hjA ψA hψA DA actA htorsA
  obtain ⟨σ₁, hσ₁⟩ := hpullA σ hσ
  exact hpull₁ σ₁ hσ₁
end GlobalTheory.KeyOriginCut
