-- Prove2me | solution 1 for GlobalTheory.PlaceVec.exists_nsmul_mem_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:23:49.795833+00:00
-- url     : https://prove2.me/submissions/57e6088e-2cbd-413d-96c1-b327e28b9167

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ScaledFiniteMatrixMemLattice
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Theorems.hex_32.hex_77.Thm_GlobalTheory_PlaceVec_tmul_mem_int
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_0a.hex_21.Thm_GlobalTheory_AdIdem_exists_nat_mul_integral
import Theorems.hex_3c.hex_1f.Thm_GlobalTheory_AdLat_exists_eq_algebraMap_add_nsmul
import Theorems.hex_c9.hex_67.Thm_GlobalTheory_NatMulIntegralNsmul_exists_nat_mul_integral
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.PlaceVec
open GlobalTheory.PlaceModel GlobalTheory.AdelicLatMove
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.PlaceVec
theorem _root_.solution (z : E ⊗[F] FiniteAdeleRing (𝓞 F) F) :
    ∃ d : ℕ, 0 < d ∧ d • z ∈ Formalism.L2.Herm.intAf F E := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨1, one_pos, by rw [smul_zero]; exact zero_mem _⟩
  | add x y hx hy =>
    obtain ⟨N, hN, hx⟩ := hx
    obtain ⟨M, hM, hy⟩ := hy
    refine ⟨N * M, mul_pos hN hM, ?_⟩
    rw [nsmul_add]
    refine add_mem ?_ ?_
    · rw [mul_nsmul]; exact nsmul_mem hx M
    · rw [mul_nsmul']; exact nsmul_mem hy N
  | tmul y a =>
    obtain ⟨x, b, hb, rfl⟩ := GlobalTheory.AdLat.exists_eq_algebraMap_add_nsmul F 1 one_pos a
    obtain ⟨N, hN, o, ho⟩ := GlobalTheory.AdIdem.exists_nat_mul_integral E y
    obtain ⟨M, hM, o', ho'⟩ := GlobalTheory.AdIdem.exists_nat_mul_integral E (x • y)
    refine ⟨N * M, mul_pos hN hM, ?_⟩
    rw [TensorProduct.tmul_add, nsmul_add, one_smul, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
    refine add_mem ?_ ?_
    · rw [mul_nsmul', TensorProduct.smul_tmul', nsmul_eq_mul M, ← ho']
      exact nsmul_mem (tmul_mem_int (one_mem _) o') N
    · rw [mul_nsmul, TensorProduct.smul_tmul', nsmul_eq_mul N, ← ho]
      exact nsmul_mem (tmul_mem_int hb o) M
end GlobalTheory.PlaceVec
