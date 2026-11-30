-- Prove2me | Definitions.hex_4b.hex_28.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_LiftExistsSecondCase
-- name    : Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_LiftExistsSecondCase
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T19:42:03.92982+00:00
-- url     : https://prove2.me/theorems/4b289766-b46f-56a7-bcda-f4fe8561e9cf
-- title:
--   Lift Exists Second Case
-- statement:
--   Definitions and structural lemmas for Lift Exists Second Case, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/LiftExistsSecondCase.lean

import Definitions.hex_e8.hex_18.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_GrothendieckTopDegree
import Definitions.hex_32.hex_23.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_PhiOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.N2
open Polynomial Formalism.CoboundaryTransfers
section
variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] [Algebra ℤ_[ℓ] A] {B : Base ℤ_[ℓ] A} {M : ℕ}
  {D D' : Type} [AddCommGroup D] [Module A D] [Module ℤ_[ℓ] D] [IsScalarTower ℤ_[ℓ] A D]
  [AddCommGroup D'] [Module A D'] [Module ℤ_[ℓ] D'] [IsScalarTower ℤ_[ℓ] A D']
def gbase (B : Base ℤ_[ℓ] A) (u : ℤ_[ℓ]ˣ) (h : B.GammaX (u : ℤ_[ℓ])) : GBase ℓ A :=
  { γ := B.γ, X := B.X, u := u, γX := h }
def pairOfHom {W : WachMod B M D} {W' : WachMod B M D'} (F : Hom W W') (u : ℤ_[ℓ]ˣ)
    (h : B.GammaX (u : ℤ_[ℓ])) : GPair (gbase B u h) D' :=
  { N := W'.N
    N' := W.N.map F.f
    le := by rintro _ ⟨x, hx, rfl⟩; exact F.N_le x hx
    γ := W'.γ
    γ_smul := W'.γ_smul
    X_inj := W'.X_inj
    γ_N := W'.γ_N
    γ_N' := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨x', hx', h⟩ := W.γ_N x hx
      exact ⟨F.f x', ⟨x', hx', rfl⟩, by rw [← F.γ_comm, ← map_sub, h, map_smul]; rfl⟩ }
end
end Formalism.RepresentationBoundsCohomology.N2


