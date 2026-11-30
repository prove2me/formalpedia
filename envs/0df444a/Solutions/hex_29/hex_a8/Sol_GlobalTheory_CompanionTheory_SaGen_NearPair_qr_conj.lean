-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.NearPair.qr_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:32:28.402+00:00
-- url     : https://prove2.me/submissions/c03d3af6-d85a-47f2-9ca2-e3b24377a34b

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_a0.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryQuadraticPairPerturbNearby
import Theorems.hex_d8.hex_46.Thm_GlobalTheory_CompanionTheory_SaGen_NearPair_qr_mul_qr
import Theorems.hex_7b.hex_75.Thm_GlobalTheory_CompanionTheory_SaGen_NearPair_hform_fix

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
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.NearPair
variable {R : Type} [CommRing R] {M : ℕ}
namespace GlobalTheory.CompanionTheory.SaGen.NearPair
theorem _root_.solution (c : R →+* R) (hc : ∀ x, c (c x) = x) (Jm : Matrix (Fin M) (Fin M) R)
    (hJ : ∀ i j, c (Jm j i) = Jm i j) {a : Fin M → R} {l k : R} (hu : IsUnit (Formalism.UG.hform c Jm a a))
    (hl : l * c l = 1) (hk : k * Formalism.UG.hform c Jm a a = l - 1) :
    qr c Jm a k * qr c Jm a (c k) = 1 ∧ qr c Jm a (c k) * qr c Jm a k = 1 := by
  set u := Formalism.UG.hform c Jm a a with hudef
  have hcu : c u = u := hform_fix c hc Jm hJ a
  have hck : c k * u = c l - 1 := by
    have := congrArg c hk
    rwa [map_mul, hcu, map_sub, map_one] at this
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have h : k + c k + k * c k * u = 0 := by
    linear_combination (-(k + c k + k * c k * u)) * hw + w * (1 + c k * u) * hk + w * l * hck + w * hl
  refine ⟨qr_mul_qr c Jm a h, qr_mul_qr c Jm a ?_⟩
  linear_combination h
end GlobalTheory.CompanionTheory.SaGen.NearPair
