-- Prove2me | solution 1 for GlobalTheory.ThK.UnrVacB.tateInt_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:33:24.712512+00:00
-- url     : https://prove2.me/submissions/1931f078-aeb3-4235-bff2-aff210460ea4

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_0a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprime
import Definitions.hex_d9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprime
import Definitions.hex_73.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEvaluationInfinitePart
import Definitions.hex_86.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalZetaIntegralUnramified
import Definitions.hex_80.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedFactorNeZero
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableAbsNormRpowHeightOneSpectrum
import Definitions.hex_7c.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTripleImplicitUnfolding
import Theorems.hex_6c.hex_1a.Thm_GlobalTheory_ThK_UnrVacB_chr_unit
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_fe.hex_51.Thm_GlobalTheory_TateUnits_mem_unitsAt_iff_ordV_eq_zero
import Theorems.hex_98.hex_78.Thm_GlobalTheory_TateUnr_mem_locId_iff_count_le_ordV
import Theorems.hex_a0.hex_b8.Thm_GlobalTheory_TateUnr_ordV_mul
import Theorems.hex_c7.hex_c5.Thm_GlobalTheory_ThK_unitsAt_le
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.ThK.ConeEuler GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnrVacB
open GlobalTheory.LocIdeal GlobalTheory.TateUnr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThK.UnrVacB
theorem _root_.solution {ν : Chr F E} {v : Pl F} (hν : ∀ w ∈ aboveF (L := E) F v, UnrAt ν w)
    {𝔞 : FractionalIdeal (𝓞 E)⁰ E} (h𝔞 : 𝔞 ≠ 0) (s : ℕ) {l u : (AE F E)ˣ} (hl : l ∈ idelesAt E (evFin F v))
    (hu : u ∈ unitsAt E v) : tateInt ν 𝔞 s v (l * u) = tateInt ν 𝔞 s v l := by
  have hu' := unitsAt_le v hu
  have h1 := mem_locId_iff_count_le_ordV v 𝔞 h𝔞 (⟨l, hl⟩ * ⟨u, hu'⟩)
  rw [ordV_mul, (GlobalTheory.TateUnits.mem_unitsAt_iff_ordV_eq_zero v ⟨u, hu'⟩).1 hu, add_zero,
    ← mem_locId_iff_count_le_ordV v 𝔞 h𝔞 ⟨l, hl⟩] at h1
  have h2 : compFin F E v ((l * u : (AE F E)ˣ) : AE F E) ∈ locId v 𝔞 ↔ compFin F E v (l : AE F E) ∈ locId v 𝔞 := h1
  unfold tateInt
  rw [h2, map_mul, map_mul, absE_of_mem_unitsAt hu, mul_one, Circle.coe_mul, chr_unit hν hu, mul_one]
end GlobalTheory.ThK.UnrVacB
