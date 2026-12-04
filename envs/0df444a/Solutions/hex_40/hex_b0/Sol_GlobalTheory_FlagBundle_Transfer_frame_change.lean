-- Prove2me | solution 1 for GlobalTheory.FlagBundle.Transfer.frame_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:34:17.452649+00:00
-- url     : https://prove2.me/submissions/f8a966a8-592f-4436-b258-3d01c3869717

import Mathlib
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_f9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointCarriesFrameFlagsTransferBetweenFlagBundles
import Theorems.hex_77.hex_fe.Thm_GlobalTheory_FlagBundle_Transfer_inv_mul_cancel_left
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_32.hex_9d.Thm_GlobalTheory_FlagBundle_Mat_map_inv
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul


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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.Transfer
variable {ι : Type} {m : ι → ℕ}
variable {F : Type} [Field F]
namespace GlobalTheory.FlagBundle.Transfer
theorem _root_.solution {X Y : Var F} (ψ : X.Fn →ₐ[F] Y.Fn) (A B : Mat m X.Fn) (hA : ∀ τ, (A τ).det ≠ 0)
    : ∀ C : Mat m Y.Fn, C * (B.map ψ)⁻¹ = (C * (A.map ψ)⁻¹) * (A * B⁻¹).map ψ := by
  intro C
  have hA' : ∀ τ, ((A.map ψ) τ).det ≠ 0 := fun τ => by
    have e : (A.map ψ τ).det = ψ (A τ).det := Mat.det_map A ψ.toRingHom τ
    rw [e]; exact (map_ne_zero _).2 (hA τ)
  have e1 : (A * B⁻¹).map ψ = A.map ψ * B⁻¹.map ψ := Mat.map_mul A B⁻¹ ψ.toRingHom
  have e2 : B⁻¹.map ψ = (B.map ψ)⁻¹ := Mat.map_inv B ψ.toRingHom
  rw [e1, e2]
  show C * (B.map ψ)⁻¹ = C * (A.map ψ)⁻¹ * (A.map ψ * (B.map ψ)⁻¹)
  rw [mul_assoc, inv_mul_cancel_left hA']
end GlobalTheory.FlagBundle.Transfer
