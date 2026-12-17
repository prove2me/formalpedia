-- Prove2me | solution 1 for GlobalTheory.InertLineTrans.mulVec_mem_latHat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:30:52.477825+00:00
-- url     : https://prove2.me/submissions/5bb64599-e2a9-462f-a318-7a5cafbe066c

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
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_0e.hex_68.Thm_GlobalTheory_LatVac_evFin_liftV
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul
import Theorems.hex_63.hex_be.Thm_GlobalTheory_VacFixKAt_eAt_smul_mem
import Theorems.hex_6a.hex_c4.Thm_GlobalTheory_VacFixKAt_latAt_le_latHat
import Theorems.hex_8d.hex_04.Thm_P2M_GlobalTheory_VacFixKAt_smul_mulVec__4986c0ca46ad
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
theorem _root_.solution {d : ℕ} (W : Spc F E d) (v : Pl F) {M : Matrix (Fin d) (Fin d) (AE F E)}
    (hM : At (evFin F v) (M - 1)) (hL : ∀ z ∈ GlobalTheory.InertSph.latAt W v, M *ᵥ z ∈ GlobalTheory.InertSph.latAt W v)
    {z : Fin d → AE F E} (hz : z ∈ latHat W) : M *ᵥ z ∈ latHat W := by
  have h1 : evFin F v (1 - GlobalTheory.VacFixKAt.eAt v) = 0 := by
    rw [map_sub, map_one, GlobalTheory.LatVac.evFin_liftV, sub_self]
  have h2 : (M - 1) *ᵥ ((1 - GlobalTheory.VacFixKAt.eAt v) • z) = 0 := by
    rw [Matrix.mulVec_smul, ← GlobalTheory.VacFixKAt.smul_mulVec', hM _ h1, Matrix.zero_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_smul, one_smul, Matrix.mulVec_sub, sub_eq_zero, sub_eq_iff_eq_add] at h2
  have h3 := GlobalTheory.VacFixKAt.eAt_smul_mem W v hz
  rw [h2]
  exact add_mem (sub_mem hz (GlobalTheory.VacFixKAt.latAt_le_latHat W v h3)) (GlobalTheory.VacFixKAt.latAt_le_latHat W v (hL _ h3))
end GlobalTheory.InertLineTrans
