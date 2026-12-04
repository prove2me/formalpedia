-- Prove2me | solution 1 for GlobalTheory.FlagBundle.ClosedPt.descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:12:54.010515+00:00
-- url     : https://prove2.me/submissions/2596e7c6-b802-4749-baa0-6667b8625be0

import Mathlib
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_31.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointCarriesFrameFlagsTransferBetweenFlagBundlesStatement
import Definitions.hex_e4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FullFlagCommonClosedPointOfGeneric
import Theorems.hex_f7.hex_5b.Thm_GlobalTheory_FlagBundle_ClosedPt_par_zero_top
import Theorems.hex_7c.hex_25.Thm_GlobalTheory_FlagBundle_ClosedPt_map_mul_inv
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_41.hex_ed.Thm_GlobalTheory_FlagBundle_Fr_det_ne
import Theorems.hex_49.hex_81.Thm_GlobalTheory_FlagBundle_Par_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle
open Classical
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.ClosedPt
variable {ι : Type} {m : ι → ℕ}
namespace GlobalTheory.FlagBundle.ClosedPt
theorem _root_.solution {R L : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [Field L] [Algebra R L]
    [IsFractionRing R L] (N₁ N₂ : Mat m R)
    (h₁ : ∀ τ, (N₁.map (IsLocalRing.residue R) τ).det ≠ 0)
    (h₂ : ∀ τ, (N₂.map (IsLocalRing.residue R) τ).det ≠ 0)
    (hL : Par m ⊤ (N₁.map (algebraMap R L) * (N₂.map (algebraMap R L))⁻¹)) :
    Par m ⊤ (N₁.map (IsLocalRing.residue R) * (N₂.map (IsLocalRing.residue R))⁻¹) := by
  have hu : ∀ τ, IsUnit (N₂ τ).det := fun τ => by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det]
    exact h₂ τ
  have hP := (par_zero_top h₁).mul (par_zero_top h₂).inv
  intro τ
  refine ⟨fun _ _ => trivial, hP.det_ne τ, trivial, fun i j hi hij => ?_⟩
  have h0 := (hL τ).2.2.2 i j hi hij
  rw [map_mul_inv _ _ _ τ (hu τ)] at h0
  rw [map_mul_inv _ _ _ τ (hu τ)]
  have h0' : algebraMap R L ((N₁ τ * (N₂ τ)⁻¹) i j) = 0 := h0
  show IsLocalRing.residue R ((N₁ τ * (N₂ τ)⁻¹) i j) = 0
  rw [(map_eq_zero_iff _ (IsFractionRing.injective R L)).1 h0', map_zero]
end GlobalTheory.FlagBundle.ClosedPt
