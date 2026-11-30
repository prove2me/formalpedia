-- Prove2me | solution 1 for Gleason.IsFrameFunction.add_rot_of_forall_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:18:42.934152+00:00
-- url     : https://prove2.me/submissions/77573c4e-f397-493f-84a7-f28e8757501d

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_7c.hex_17.Thm_Gleason_IsFrameFunction_eq_add_mul_latitude
public import Theorems.hex_a3.hex_9b.Thm_Gleason_IsFrameFunction_eq_of_triple
public import Theorems.hex_53.hex_65.Thm_Gleason_exists_unit_orthogonal
public import Theorems.hex_1b.hex_21.Thm_Gleason_orthonormal_cross
public import Theorems.hex_a4.hex_aa.Thm_Gleason_symmetrise_equator
public import Theorems.hex_80.hex_74.Thm_Gleason_symmetrise_le
public import Theorems.hex_87.hex_8c.Thm_Gleason_symmetrise_pole


set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
namespace Gleason.IsFrameFunction
theorem _root_.solution (hf : IsFrameFunction ℝ f W) (hp : ‖p‖ = 1)
    (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ f p) :
    ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 →
      f s + f (rot p s) = (W - f p) + (3 * f p - W) * latitude p s := by
  obtain ⟨e₀, he₀, hpe₀⟩ := exists_unit_orthogonal p
  have hE : ∀ e ∈ equator p, Gleason.symmetrise p f e = Gleason.symmetrise p f e₀ :=
    fun e he => symmetrise_equator hf hp he ⟨he₀, hpe₀⟩
  have hM' : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 →
      Gleason.symmetrise p f u ≤ Gleason.symmetrise p f p :=
    fun u hu => by rw [symmetrise_pole hp]; exact symmetrise_le hp hM hu
  have hval : Gleason.symmetrise p f e₀ = W - f p := by
    have h := hf.eq_of_triple (orthonormal_cross hp he₀ hpe₀)
    have h2 : rot p e₀ = cross p e₀ := by rw [rot, hpe₀, zero_smul, zero_add]
    rw [Gleason.symmetrise, h2]; linarith
  intro s hs
  have := (hf.symmetrise hp).eq_add_mul_latitude hp hM' hE s hs
  rw [symmetrise_pole hp, hval, Gleason.symmetrise] at this
  rw [this]
  ring
end Gleason.IsFrameFunction
