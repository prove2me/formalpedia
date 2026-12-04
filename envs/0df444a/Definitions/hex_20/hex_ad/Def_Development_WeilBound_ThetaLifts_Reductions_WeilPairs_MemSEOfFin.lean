-- Prove2me | Definitions.hex_20.hex_ad.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_MemSEOfFin
-- name    : Development_WeilBound_ThetaLifts_Reductions_WeilPairs_MemSEOfFin
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T17:20:43.56478+00:00
-- url     : https://prove2.me/theorems/20ad662c-4e64-5969-b4e4-4b0fdbb5005a
-- title:
--   Mem SEOf Fin
-- statement:
--   Definitions and structural lemmas for Mem SEOf Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/MemSEOfFin.lean

import Mathlib
import Definitions.hex_17.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_EtaDef
import Definitions.hex_72.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHeckeCharacterExtendingBaseCharacte
import Definitions.hex_90.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCongruenceKernelIdeleCharacterTrivialAtInf
import Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensorCongruenceOfSupportedAtInfinity
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitEqNormCompletionTensorOfIsInertAt
import Definitions.hex_24.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldCompletionTensorOfIsInertAtStatement
import Definitions.hex_67.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInertStatement
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF Formalism.IndefR.LiftF
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HeckeExtend GlobalTheory.HeckeExtend.AtInf GlobalTheory.SplitDetCharF
namespace PositivityTheory.ThKW.Eta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (F E) in

def fI : AF F ⊗[F] E := algebraMap (AF F) (AF F ⊗[F] E) (uFin F)
variable (F E) in

def GF : Subgroup (AF F ⊗[F] E)ˣ where
  carrier := {w | (1 - fI F E) * (w : AF F ⊗[F] E) = 1 - fI F E}
  one_mem' := mul_one _
  mul_mem' {x y} hx hy := by
    show (1 - fI F E) * ((x : AF F ⊗[F] E) * y) = _
    rw [← mul_assoc, hx, hy]
  inv_mem' {x} hx := by
    show (1 - fI F E) * ((x⁻¹ : (AF F ⊗[F] E)ˣ) : AF F ⊗[F] E) = _
    have hx' : (1 - fI F E) * (x : AF F ⊗[F] E) = 1 - fI F E := hx
    conv_lhs => rw [← hx']
    rw [mul_assoc, Units.mul_inv, mul_one]
open Classical in

def sing (v : HeightOneSpectrum (𝓞 F)) (x : Fv F v) : Af F :=
  ⟨Function.update (0 : ∀ w : HeightOneSpectrum (𝓞 F), Fv F w) v x, by
    filter_upwards [(Set.finite_singleton v).compl_mem_cofinite] with w hw
    rw [Function.update_of_ne hw]
    exact zero_mem _⟩
def phi {v : HeightOneSpectrum (𝓞 F)} (τ : E →ₐ[F] Fv F v) : AF F ⊗[F] E →ₐ[F] Fv F v :=
  Algebra.TensorProduct.lift ((evalV F v).comp (sndA F)) τ fun _ _ => Commute.all _ _
end PositivityTheory.ThKW.Eta
end


