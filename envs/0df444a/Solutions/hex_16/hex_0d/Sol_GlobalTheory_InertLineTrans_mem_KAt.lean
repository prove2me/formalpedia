-- Prove2me | solution 1 for GlobalTheory.InertLineTrans.mem_KAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:50:55.311484+00:00
-- url     : https://prove2.me/submissions/23f3b91f-369b-4fe7-9da7-4dcfe070163e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_20.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactFixesVacuumNonsplit
import Definitions.hex_49.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLocalFieldDataExists
import Definitions.hex_1c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XmApply
import Definitions.hex_6b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameAdelicLatticeAtFinitePlaceOfInert
import Definitions.hex_45.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceUnramifiedSkewSpace
import Definitions.hex_55.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHomFrameConjugationAtPlace
import Definitions.hex_25.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeStabilizerOfFrameConjIntegral
import Definitions.hex_04.hex_f1.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNormSurjectivity_MemMaxVAIff
import Definitions.hex_0f.hex_31.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNormSurjectivity_WittFN
import Definitions.hex_ee.hex_7d.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNormSurjectivity_WittHS
import Definitions.hex_1d.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaNonsplitIsotropicLine
import Theorems.hex_03.hex_88.Thm_GlobalTheory_InertLineTrans_mulVec_mem_latHat
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul
import Theorems.hex_fa.hex_20.Thm_PI_PolynomialProperness_GN_inv_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.InertLineTrans
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {L : Type} [Field L]
  {v : Pl F} {ι : L →+ AE F E}
open GlobalTheory.InertLocFrame
variable (hinj : Function.Injective ι) (him : ∀ z : AE F E, At (evFin F v) z ↔ ∃ x, ι x = z)
  (hmul : ∀ x y, ι (x * y) = ι x * ι y)
namespace GlobalTheory.InertLineTrans
theorem _root_.solution {σ : E →ₐ[F] E} {d : ℕ} (W : Spc F E d) (v : Pl F) {k : UA σ W.J}
    (hk : k ∈ GlobalTheory.InertSph.KAt σ W v) : k ∈ KAt σ W v := by
  obtain ⟨hU, hL⟩ := hk
  have hinv : mat k⁻¹ * mat k = 1 := Units.inv_mul k.1
  have hU' : At (evFin F v) (mat k⁻¹ - 1) := by
    intro u hu
    have h0 : u • (mat k - 1) = 0 := hU u hu
    have : mat k⁻¹ - 1 = -(mat k⁻¹ * (mat k - 1)) := by
      rw [Matrix.mul_sub, hinv, Matrix.mul_one, neg_sub]
    rw [this, smul_neg, ← Matrix.mul_smul, h0, Matrix.mul_zero, neg_zero]
  exact ⟨hU, fun z hz => ⟨mulVec_mem_latHat W v hU (fun z hz => (hL z hz).1) hz,
    mulVec_mem_latHat W v hU' (fun z hz => (hL z hz).2) hz⟩⟩
end GlobalTheory.InertLineTrans
