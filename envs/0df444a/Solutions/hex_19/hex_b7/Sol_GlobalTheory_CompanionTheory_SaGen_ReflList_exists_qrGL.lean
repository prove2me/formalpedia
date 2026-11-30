-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.ReflList.exists_qrGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:37:16.304694+00:00
-- url     : https://prove2.me/submissions/592ce687-a1f5-4dbd-97e3-5a6efd5c5d0f

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_5d.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryProductReflections
import Theorems.hex_cd.hex_e2.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_qr_mul
import Theorems.hex_9d.hex_24.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_qr_zero
import Theorems.hex_52.hex_d8.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_qr_unitary
import Theorems.hex_7d.hex_93.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_qr_rel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.ReflList
open Formalism.UG (hform UJ cT)
variable {R : Type} [CommRing R] {M : ℕ} (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R)
namespace GlobalTheory.CompanionTheory.SaGen.ReflList
theorem _root_.solution (hc : ∀ x, c (c x) = x) (hJ : ∀ i j, c (Jm j i) = Jm i j) {a : Fin M → R} {l k : R}
    (hu : IsUnit (hform c Jm a a)) (hl : l * c l = 1) (hk : k * hform c Jm a a = l - 1) :
    ∃ T : GL (Fin M) R, (T : Matrix (Fin M) (Fin M) R) = qr c Jm a k ∧ T ∈ UJ c Jm ∧
      IsQR c Jm (T : Matrix (Fin M) (Fin M) R) := by
  have hr := qr_rel c Jm hc hJ hu hl hk
  refine ⟨⟨qr c Jm a k, qr c Jm a (c k), ?_, ?_⟩, rfl, ?_, a, l, k, hu, hl, hk, rfl⟩
  · rw [qr_mul, hr, qr_zero]
  · rw [qr_mul, add_comm (c k), mul_comm (c k), hr, qr_zero]
  · exact qr_unitary c Jm hc hJ a k hr
end GlobalTheory.CompanionTheory.SaGen.ReflList
