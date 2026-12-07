-- Prove2me | solution 1 for GlobalTheory.EisMidHt.LowBd.extEmb_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:08:37.977486+00:00
-- url     : https://prove2.me/submissions/ec48ab33-b1d7-4ff2-9744-95ffb375f33c

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_d8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeVectorContentIdealNormProductStatement
import Definitions.hex_ce.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeHeightUniformLowerBound
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_cd.hex_08.Thm_GlobalTheory_Doubling_algebraMap_norm_eq
import Theorems.hex_73.hex_71.Thm_GlobalTheory_Mem_VolExists_infEmb_sigR
import Theorems.hex_a6.hex_f7.Thm_GlobalTheory_Mem_VolExists_infEmb_tmul
import Theorems.hex_23.hex_33.Thm_GlobalTheory_Mem_VolInfIso_infEmb_sigR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisMidHt GlobalTheory.EisMidHt.LowBd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
namespace GlobalTheory.EisMidHt.LowBd
theorem _root_.solution (h : IsCMExt F E σ) {w : InfinitePlace F} (τ : EmbOver E w) (x : w.Completion ⊗[F] E) :
    InfinitePlace.Completion.extensionEmbedding w (Algebra.norm w.Completion x) = ((‖infEmb τ x‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := congrArg (infEmb τ) (GlobalTheory.Doubling.algebraMap_norm_eq h x)
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, infEmb_tmul, map_one, mul_one, map_mul,
    ← infEmb_sigR h τ, Complex.mul_conj'] at h1
  rw [h1]; push_cast; ring
end GlobalTheory.EisMidHt.LowBd
