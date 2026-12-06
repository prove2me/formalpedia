-- Prove2me | solution 2 for GlobalTheory.HolLowOnce.exists_ext_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:47:58.703271+00:00
-- url     : https://prove2.me/submissions/338e7e8a-a49c-4a4d-b353-6b327e8473ec

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowestKTypeLeSmoothVectors
import Definitions.hex_fa.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorMatrixCoeffHolomorphicType
import Definitions.hex_3d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTypeEqZeroOfTorusLawAtOne
import Definitions.hex_2d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameBorelActsExtremalVectorByWeight
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_19.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicDiscreteSeriesLowestKTypeSmoothIrredu
import Theorems.hex_5c.hex_15.Thm_Formalism_IndefR_FWT_eps_revNeg
import Theorems.hex_7a.hex_00.Thm_Formalism_IndefR_FWT_isWtOn_perm
import Theorems.hex_88.hex_0d.Thm_Formalism_IndefR_FWT_isWtOn_smul
import Theorems.hex_e6.hex_5d.Thm_Formalism_IndefR_FWT_kset_uj
import Theorems.hex_ed.hex_58.Thm_Formalism_IndefR_FWT_pM_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolLowOnce
open GlobalTheory.HolDict.HolTo GlobalTheory.HolDict.CoefExt
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Hm : Mt n} {σ : Mt n → (H →L[ℂ] H)} {v : H}
namespace GlobalTheory.HolLowOnce
theorem _root_.solution {ε : Fin n → Bool} {Λ : Fin n → ℝ} (hU : IsURepOn (UJset ε) σ) {S : Submodule ℂ H}
    (hS : IsKTypeOf ε σ Λ S) : ∃ w ∈ S, ‖w‖ = 1 ∧ IsWtOn (Formalism.REAL.Kset ε) σ (fun a => Λ (revNeg ε a)) w := by
  obtain ⟨v, hvS, hv0, hv⟩ := hS.2.2.2.1
  have hK := pM_mem (revNeg ε) (eps_revNeg ε)
  have hn : ‖σ (pM (revNeg ε)) v‖ = ‖v‖ := hU.2.1 _ (kset_uj hK) v
  have hp : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • σ (pM (revNeg ε)) v, Submodule.smul_mem _ _ (hS.2.1 _ hK v hvS), ?_,
    isWtOn_smul (isWtOn_perm hU _ (eps_revNeg ε) hv) _⟩
  rw [norm_smul, hn, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hp]
end GlobalTheory.HolLowOnce
