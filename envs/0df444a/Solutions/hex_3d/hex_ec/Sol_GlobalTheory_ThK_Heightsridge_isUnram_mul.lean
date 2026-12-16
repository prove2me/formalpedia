-- Prove2me | solution 1 for GlobalTheory.ThK.Heightsridge.isUnram_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:58:44.95971+00:00
-- url     : https://prove2.me/submissions/eab4b4e5-acf1-49fc-9602-67e12a7618fd

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
import Definitions.hex_7e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSignatureSum
import Definitions.hex_c4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataWittFrameDecompStatement
import Definitions.hex_38.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetSubquotientCharExistsStatement
import Definitions.hex_48.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedLocalCharactersGoodStatement
import Definitions.hex_a6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralRationalFrameExpansionSecond
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.DetProd
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Heightsridge
open GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LFun
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.ThK.Heightsridge
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] {μ ν : kˣ →* ℂˣ} (hμ : IsUnram μ) (hν : IsUnram ν) :
    IsUnram (μ * ν) := fun x hx => by rw [MonoidHom.mul_apply, hμ x hx, hν x hx, one_mul]
end GlobalTheory.ThK.Heightsridge
