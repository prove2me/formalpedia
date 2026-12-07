-- Prove2me | solution 1 for GlobalTheory.ThetaConeSwap.lintegral_maj_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:21:53.374511+00:00
-- url     : https://prove2.me/submissions/7a671953-feb0-4a78-9a66-09f2db16bb23

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_35.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaReal
import Definitions.hex_09.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaFinite
import Definitions.hex_9b.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralIdeleMajorantFinite
import Definitions.hex_6c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerTripleCompatible
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralFinite
import Theorems.hex_4f.hex_f7.Thm_GlobalTheory_TateConv_bound
import Theorems.hex_cf.hex_7c.Thm_GlobalTheory_TateConv_lintegral_bound_lt_top
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ThetaConeSwap
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThetaConeSwap
theorem _root_.solution (μ : Measure (AE F E)ˣ) [μ.IsHaarMeasure] {s : ℝ} (hs : 1 < s)
    {U : Set (Fin (Module.finrank F E) → Af F)} (hU : IsCompact U) : ∃ N : ℕ,
      ∫⁻ l, GlobalTheory.XTermMaj.maj F E N U (l : AE F E) * ENNReal.ofReal ((absE F E l : ℝ) ^ s) ∂μ < ⊤ := by
  obtain ⟨N, k, L, C, hk, hb⟩ := GlobalTheory.TateConv.bound F E hs hU
  exact ⟨N, lt_of_le_of_lt (lintegral_mono hb) (GlobalTheory.TateConv.lintegral_bound_lt_top F E μ hs hk L C)⟩
end GlobalTheory.ThetaConeSwap
