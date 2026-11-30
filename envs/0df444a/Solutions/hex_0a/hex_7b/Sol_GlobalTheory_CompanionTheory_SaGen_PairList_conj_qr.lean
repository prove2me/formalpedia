-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.PairList.conj_qr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:00:31.608189+00:00
-- url     : https://prove2.me/submissions/4023a0de-680c-4bd1-9d85-1d3a458bf739

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_ce.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionsGenerateSubgroup
import Theorems.hex_5e.hex_a2.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_qr_eq
import Theorems.hex_a6.hex_3f.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_mat_mul_vmv
import Theorems.hex_08.hex_ad.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_vmv_mul_mat
import Theorems.hex_b2.hex_d3.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_wv_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.PairList
open Matrix
variable {R : Type} [CommRing R] {M : ℕ}
namespace GlobalTheory.CompanionTheory.SaGen.PairList
theorem _root_.solution (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R) (g : GL (Fin M) R)
    (hg : g ∈ Formalism.UG.UJ c Jm) (a : Fin M → R) (k : R) :
    (g : Matrix (Fin M) (Fin M) R) * qr c Jm a k * ((g⁻¹ : GL (Fin M) R) : Matrix (Fin M) (Fin M) R) =
      qr c Jm ((g : Matrix (Fin M) (Fin M) R) *ᵥ a) k := by
  rw [qr_eq, qr_eq, wv_mulVec c Jm g hg, mul_add, add_mul, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.mul_smul, Matrix.smul_mul, mat_mul_vmv, vmv_mul_mat]
end GlobalTheory.CompanionTheory.SaGen.PairList
