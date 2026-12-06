-- Prove2me | Definitions.hex_59.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigmaSigmaOfCm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigmaSigmaOfCm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:12:42.696486+00:00
-- url     : https://prove2.me/theorems/59f20890-5be9-5d5c-b8af-bf52b211f06b
-- title:
--   Sigma Sigma Of Cm
-- statement:
--   Definitions and structural lemmas for Sigma Sigma Of Cm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SigmaSigmaOfCm.lean

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulFix
import Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
import Definitions.hex_de.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTraceMul
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
open MeasureTheory
noncomputable section
namespace GlobalTheory.SplitPairNondegF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
variable (σ JS JT) in

def pairMat (y : WOF F E nS nT) : Matrix (Fin nS) (Fin nT) (AEF F E) :=
  (JS⁻¹).map (incAF F E) * (y.map (cAF σ))ᵀ * JT.map (incAF F E)
end GlobalTheory.SplitPairNondegF
end


