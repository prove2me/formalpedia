-- Prove2me | solution 1 for GlobalTheory.ThK.SmoothLev.exists_val_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:20:43.559417+00:00
-- url     : https://prove2.me/submissions/bb77a2cf-778e-4727-815e-59d30fb1c859

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_6f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValEq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_cf.hex_97.Thm_GlobalTheory_SiegelSet_ug_eq_hr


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SmoothLev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThK.SmoothLev
theorem _root_.solution (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (hσ : IsCMExt F E σ) {c₀ : E}
    (hc₀ : c₀ ≠ 0) (g' : GAd σ (c₀ • J.map σ)) : ∃ g : UA σ J, g.1 = g'.1 := by
  have := GlobalTheory.SiegelSet.ug_eq_hr (F := F) (J := J) (GlobalTheory.SiegelSet.sigma_sigma hσ) hc₀
  obtain ⟨x, hx⟩ := g'
  exact ⟨⟨x, (SetLike.ext_iff.1 this x).2 hx⟩, rfl⟩
end GlobalTheory.ThK.SmoothLev
