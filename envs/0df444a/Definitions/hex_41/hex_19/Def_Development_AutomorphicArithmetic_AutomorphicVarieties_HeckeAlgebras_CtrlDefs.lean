-- Prove2me | Definitions.hex_41.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CtrlDefs
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CtrlDefs
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:44:30.655842+00:00
-- url     : https://prove2.me/theorems/41191279-c4b8-42c6-b0e1-d33e6cfdc60a
-- title:
--   Ctrl Defs
-- statement:
--   Definitions and structural lemmas for Ctrl Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/CtrlDefs.lean

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix
namespace UpperTheory.V.Hi
def mIm (O Ω : Type) [CommRing O] [IsLocalRing O] [Field Ω] [Algebra O Ω] (k : ℕ) : Submodule O Ω :=
  Submodule.map (Algebra.linearMap O Ω) (maximalIdeal O ^ k)
namespace Frame
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) {Ω : Type} [Field Ω]
  {O : Type} [CommRing O] [IsLocalRing O] [Algebra O Ω] (m : ℕ) (W : WtRep X.I O Ω)
def unt : Module.End Ω (Fin m → X.Fn Ω (W.d + 1)) where
  toFun F i g := ((W.ξ g.2)⁻¹).val *ᵥ F i g
  map_add' F F' := by ext i g k; simp only [Pi.add_apply, mulVec_add]
  map_smul' c F := by ext i g k; simp only [Pi.smul_apply, mulVec_smul, RingHom.id_apply]
def Lat (Λ : Submodule O Ω) : Submodule O (Fin m → X.Fn Ω (W.d + 1)) where
  carrier := {F | ∀ i g k, X.unt m W F i g k ∈ Λ}
  add_mem' h h' i g k := by rw [map_add]; exact add_mem (h i g k) (h' i g k)
  zero_mem' i g k := by rw [map_zero]; exact zero_mem _
  smul_mem' c F h i g k := by
    rw [LinearMap.map_smul_of_tower]; exact Λ.smul_mem c (h i g k)
variable {m} in

abbrev ClO (τ : X.Ub →* GL (Fin m) O) (U : Subgroup X.Ub) (c : ℕ) (φ : X.I.T →* Oˣ) :
    Submodule Ω (Fin m → X.Fn Ω (W.d + 1)) :=
  X.Cl ((Matrix.GeneralLinearGroup.map (algebraMap O Ω)).comp τ) W.ξ U c ((Units.map (algebraMap O Ω).toMonoidHom).comp φ)
end Frame
end UpperTheory.V.Hi


