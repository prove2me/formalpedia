-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Chain.conj_mem_flagN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:02:29.386592+00:00
-- url     : https://prove2.me/submissions/9ff5b86c-bc80-4d27-a28b-4a07c4297cad

import Mathlib
import Definitions.hex_10.hex_ea.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_IsOrthSplit
import Definitions.hex_11.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NormalFrame0
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsGLSubmatrix
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesExistG2OfStandardLattices
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_ca.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomain
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharOfTrace
import Definitions.hex_5e.hex_31.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_WittDecompositionZeroSectionEmbedEqOne
import Theorems.hex_da.hex_52.Thm_GlobalTheory_CompanionTheory_Chain_mem_flagN_of_blocks
import Theorems.hex_08.hex_5b.Thm_Formalism_BasicNotions_DV_exists_blocks
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_97.hex_dd.Thm_GlobalTheory_BesselChar_mt_mul_inv
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_3e.hex_c9.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_anisotropicEmbedding_inclAnisotropic
import Theorems.hex_c0.hex_6f.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_anisotropicEmbedding_inclX
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_70.hex_fb.Thm_GlobalTheory_MixModel_mt_mul_inv
import Theorems.hex_71.hex_8d.Thm_GlobalTheory_MixPer_exists_blocks


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mi MeasureTheory NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Doubling
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Chain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {S S₀ A L : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
namespace GlobalTheory.CompanionTheory.Chain
theorem _root_.solution (g : GA D S₀) {n : GA D S} (hn : n ∈ NFlag S d.e) :
    d.emb0 g * n * (d.emb0 g)⁻¹ ∈ NFlag S d.e := by
  obtain ⟨T, b, hT, h1, h2⟩ := exists_blocks d hn
  rw [← map_inv]
  refine mem_flagN_of_blocks d hT (b := b ⬝ mt S₀ g⁻¹) ?_ ?_
  · rw [mt_mul, mt_mul, Matrix.mul_assoc, Matrix.mul_assoc, d.wittDecomp_anisotropicEmbedding_inclX, h1, Matrix.mul_add, cancel₂ (d.wittDecomp_anisotropicEmbedding_inclX g),
      d.wittDecomp_anisotropicEmbedding_inclX]
  · rw [mt_mul, mt_mul, Matrix.mul_assoc, Matrix.mul_assoc, d.wittDecomp_anisotropicEmbedding_inclAnisotropic, cancel₂ h2, Matrix.add_mul, Matrix.mul_add,
      cancel₂ (d.wittDecomp_anisotropicEmbedding_inclAnisotropic g), Matrix.mul_assoc, mt_mul_inv, Matrix.mul_one, Matrix.mul_assoc, cancel₂ (d.wittDecomp_anisotropicEmbedding_inclX g)]
end GlobalTheory.CompanionTheory.Chain
