-- Prove2me | solution 1 for GlobalTheory.PlaceVec.exists_nsmul_int_mem_latO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:05:07.093129+00:00
-- url     : https://prove2.me/submissions/caa92d97-3c65-4475-acee-3a9be957da10

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ScaledFiniteMatrixMemLattice
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Theorems.hex_0f.hex_9c.Thm_GlobalTheory_PlaceVec_finPart_mem_intAE
import Theorems.hex_a3.hex_dc.Thm_GlobalTheory_PlaceVec_exists_common_nsmul
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO
import Theorems.hex_d3.hex_19.Thm_GlobalTheory_SplitScalar_adele_ext
import Theorems.hex_d6.hex_13.Thm_GlobalTheory_VacUnique_Den_exists_nsmul_finRat_mem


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
variable {D : D7}
variable {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace GlobalTheory.PlaceVec
theorem _root_.solution (hS : Submodule.IsLattice D.host.E ΛS) (hT : Submodule.IsLattice D.host.E ΛT) :
    ∃ k : ℕ, 0 < k ∧ ∀ x : WO S T, x.map (infPart D) = 0 → IsIntM (x.map (toEAf D)) →
      k • x ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True := by
  obtain ⟨k, hk, h⟩ := exists_common_nsmul _
    (fun p : Fin T.rank × Fin S.rank => GlobalTheory.VacUnique.finRat S T (Matrix.single p.1 p.2 1))
    fun p => GlobalTheory.VacUnique.Den.exists_nsmul_finRat_mem D S T ΛS ΛT hS hT _
  refine ⟨k, hk, fun x hx hi => ?_⟩
  have e : x = ∑ p : Fin T.rank × Fin S.rank, x p.1 p.2 • GlobalTheory.VacUnique.finRat S T (Matrix.single p.1 p.2 1) := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single (i, j) (fun p _ hp => ?_) (fun h => absurd (Finset.mem_univ _) h)]
    · change _ = x i j * (_ ⊗ₜ _)
      rw [Matrix.single_apply_same]
      have h0 : infPart D (x i j) = 0 := congrFun (congrFun hx i) j
      refine GlobalTheory.SplitScalar.adele_ext (by rw [RingHom.map_mul, h0, zero_mul]) ?_
      rw [RingHom.map_mul]
      exact (mul_one _).symm
    · change x p.1 p.2 * (_ ⊗ₜ _) = 0
      rw [Matrix.single_apply_of_ne _ _ _ _ _ fun h => hp (Prod.ext h.1 h.2), TensorProduct.tmul_zero, mul_zero]
  rw [e, Finset.smul_sum]
  refine sum_mem fun p _ => ?_
  rw [smul_comm]
  exact GlobalTheory.LatticeStable.smul_mem_latO D S T _ _ _ _ (finPart_mem_intAE (hi p.1 p.2)) _ (h p)
end GlobalTheory.PlaceVec
