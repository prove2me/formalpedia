-- Prove2me | Definitions.hex_45.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OnFrameOfSignature
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OnFrameOfSignature
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T10:42:29.65738+00:00
-- url     : https://prove2.me/theorems/452e93de-6b65-5b44-8572-21dc8689451b
-- title:
--   On Frame Of Signature
-- statement:
--   Definitions and structural lemmas for On Frame Of Signature, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/OnFrameOfSignature.lean

import Mathlib
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
import Definitions.hex_4a.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinnedWithFinIff
import Definitions.hex_5c.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapFnOfEqValC
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.L2.Forms GlobalTheory.Core.Rk GlobalTheory.Core.Rk.Top
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
noncomputable section
open scoped Matrix
namespace GlobalTheory.Core.Rk.Top.FockPair
variable {D : D7} {u : D.what₂.Word}
open Classical in

def bf {K : ClsPTied u} (V : ValPTied u K) : (FrP D → ℂ) →ₗ⋆[ℂ] (FrP D → ℂ) →ₗ[ℂ] ℂ :=
  if h : ∃ c : (D.fm u).clsP, Nat.card ((D.fm u).stabilizer₂ c) ≠ 0 then
    ((Nat.card ((D.fm u).stabilizer₂ h.choose) : ℂ)) •
      (((D.fm u).ipP.comp (V.eW.symm.toLinearMap ∘ₗ LinearMap.single ℂ (fun _ => FrP D → ℂ) h.choose)).compl₂
        (V.eW.symm.toLinearMap ∘ₗ LinearMap.single ℂ (fun _ => FrP D → ℂ) h.choose))
  else 0
end GlobalTheory.Core.Rk.Top.FockPair
end


