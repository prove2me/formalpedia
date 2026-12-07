-- Prove2me | solution 1 for GlobalTheory.T.eisenstein_series_measurable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:20:18.584312+00:00
-- url     : https://prove2.me/submissions/34097355-d68e-4d8c-89c4-1657063b35ca

import Mathlib
import Definitions.hex_76.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesMeasurable
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_a4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesMeasurableStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ea.hex_5b.Thm_GlobalTheory_ConeSmallMeas_eis_measurable
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (B : Base F E) {n : ℕ} (X : Spc F E n) (r s' : ℕ), B.IsGood σ → X.IsHerm σ B r s' →
    ∀ K : Subgroup (UA σ X.J), IsStab B K → ∀ (x : Fin n → E) (Eis : ℂ → UA σ X.J → ℂ), GlobalTheory.ConeSmall.IsEisSer K x Eis →
    ∀ s : ℂ, ((n : ℝ) - 1) / 2 < s.re → Measurable (Eis s) := by
  first | exact @GlobalTheory.ConeSmallMeas.eis_measurable | exact GlobalTheory.ConeSmallMeas.eis_measurable | (intros; apply GlobalTheory.ConeSmallMeas.eis_measurable <;> assumption)
end _root_.GlobalTheory.T
