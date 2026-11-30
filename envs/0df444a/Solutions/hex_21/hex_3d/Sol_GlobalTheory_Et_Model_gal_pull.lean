-- Prove2me | solution 1 for GlobalTheory.Et.Model.gal_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:52:32.595131+00:00
-- url     : https://prove2.me/submissions/5c88a0ec-e3d7-4360-8975-7e96b808a817

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_83.hex_be.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CohomZeroEquivContinuous
import Theorems.hex_7d.hex_18.Thm_GlobalTheory_Et_Model_galMap_geomMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.Model
variable {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
namespace GlobalTheory.Et.Model
theorem _root_.solution {X Y : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) (q : Y ⟶ Spec (CommRingCat.of k))
    (u : X ⟶ Y) (hu : u ≫ q = p) (σ : Ω ≃ₐ[k] Ω) (n : ℕ) (x : H R n (geom Ω q)) :
    gal R Ω p n σ (pull R n (geomMap Ω p u hu) x) = pull R n (geomMap Ω p u hu) (gal R Ω q n σ x) := by
  change pull R n (galMap Ω p σ) (pull R n (geomMap Ω p u hu) x) =
    pull R n (geomMap Ω p u hu) (pull R n (galMap Ω q σ) x)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← pull_comp, ← pull_comp, galMap_geomMap]
end GlobalTheory.Et.Model
