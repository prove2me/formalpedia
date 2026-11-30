-- Prove2me | solution 1 for GlobalTheory.PlaceVec.cF_mem_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:27:24.306555+00:00
-- url     : https://prove2.me/submissions/39948b87-bdd2-4eb7-839e-1790c2822435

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
import Theorems.hex_38.hex_d0.Thm_GlobalTheory_AdelicLatMove_cF_tmul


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
namespace GlobalTheory.PlaceVec
theorem _root_.solution {z : EAf D} (hz : z ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) :
    cF D z ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := by
  have : Formalism.L2.Herm.intAf D.host.F D.host.E ≤ (Formalism.L2.Herm.intAf D.host.F D.host.E).comap (cF D) := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨⟨_, b, rfl⟩, rfl⟩ | ⟨⟨β, hβ⟩, rfl⟩)
    · have hb : IsIntegral ℤ (star (b : D.host.E)) := b.2.map (starRingEnd D.host.E).toIntAlgHom
      exact tmul_mem_int (one_mem (Formalism.UG.intAd D.host.F)) ⟨_, hb⟩
    · have := cF_tmul (1 : D.host.E) β
      rw [star_one] at this
      refine Subring.mem_comap.2 (this ▸ ?_)
      exact Subring.subset_closure (Or.inr ⟨⟨β, hβ⟩, rfl⟩)
  exact this hz
end GlobalTheory.PlaceVec
