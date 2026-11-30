-- Prove2me | solution 1 for GlobalTheory.PlaceVec.exists_nsmul_mem_latO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:18:30.113133+00:00
-- url     : https://prove2.me/submissions/9c462c2d-ec10-4606-9c1e-825c98b72bc2

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ScaledFiniteMatrixMemLattice
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Theorems.hex_1e.hex_08.Thm_GlobalTheory_PlaceVec_exists_nsmul_mem_int
import Theorems.hex_a3.hex_dc.Thm_GlobalTheory_PlaceVec_exists_common_nsmul
import Theorems.hex_0a.hex_7d.Thm_GlobalTheory_PlaceVec_map_toEAf_nsmul
import Theorems.hex_1a.hex_6d.Thm_GlobalTheory_PlaceVec_exists_nsmul_int_mem_latO
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans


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
theorem _root_.solution (hS : Submodule.IsLattice D.host.E ΛS) (hT : Submodule.IsLattice D.host.E ΛT)
    (x : WO S T) (hx : x.map (infPart D) = 0) : ∃ k : ℕ, 0 < k ∧
      k • x ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True := by
  obtain ⟨k, hk, h⟩ := exists_nsmul_int_mem_latO hS hT
  obtain ⟨l, hl, h'⟩ := exists_common_nsmul (Formalism.L2.Herm.intAf D.host.F D.host.E).toAddSubgroup
    (fun p : Fin T.rank × Fin S.rank => toEAf D (x p.1 p.2)) fun p => exists_nsmul_mem_int _
  refine ⟨k * l, mul_pos hk hl, ?_⟩
  rw [mul_smul]
  refine h _ (Matrix.ext fun i j => ?_) ?_
  · have h0 : infPart D (x i j) = 0 := congrFun (congrFun hx i) j
    exact ((infPart D).toAddMonoidHom.map_nsmul l (x i j)).trans ((congrArg (l • ·) h0).trans (nsmul_zero l))
  · rw [map_toEAf_nsmul]
    exact fun i j => h' (i, j)
end GlobalTheory.PlaceVec
