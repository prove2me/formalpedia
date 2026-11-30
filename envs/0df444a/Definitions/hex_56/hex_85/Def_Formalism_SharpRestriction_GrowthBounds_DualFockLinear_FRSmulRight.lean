-- Prove2me | Definitions.hex_56.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FRSmulRight
-- name    : Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FRSmulRight
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:04:18.725056+00:00
-- url     : https://prove2.me/theorems/56852049-93b7-586c-9efa-67a4f63ab4ff
-- title:
--   FRSmul Right
-- statement:
--   Definitions and structural lemmas for FRSmul Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FRSmulRight.lean

import Definitions.hex_67.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_MemHdIff
import Theorems.hex_1e.hex_3d.Thm_Formalism_L2_G_Model_TS_Top_fockRBilin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.GradedWeylDivisibility
open Formalism.L2.G.Model (theta Hd nuL)
open Formalism.L2.G.Model.TS (fockR)
section F
variable {τ K : Type} [CommRing K]
theorem fR_symm (f g : MvPolynomial τ K) : fockR f g = fockR g f := (Formalism.L2.G.Model.TS.Top.fockRBilin τ K f 0 g 0).2.2
theorem fR_add_left (f f' g : MvPolynomial τ K) : fockR (f + f') g = fockR f g + fockR f' g :=
  (Formalism.L2.G.Model.TS.Top.fockRBilin τ K f f' g 0).1
theorem fR_smul_left (a : K) (f g : MvPolynomial τ K) : fockR (a • f) g = a * fockR f g :=
  (Formalism.L2.G.Model.TS.Top.fockRBilin τ K f 0 g a).2.1
theorem fR_add_right (f g g' : MvPolynomial τ K) : fockR f (g + g') = fockR f g + fockR f g' := by
  rw [fR_symm, fR_add_left, fR_symm g, fR_symm g']
theorem fR_smul_right (a : K) (f g : MvPolynomial τ K) : fockR f (a • g) = a * fockR f g := by
  rw [fR_symm, fR_smul_left, fR_symm g]
end F
abbrev VV (K : Type) [Field K] (m d : ℕ) := ↥(homogeneousSubmodule (Fin (m + 1)) K d)
def thV (K : Type) [Field K] (m : ℕ) (vec : Bool) (d : ℕ) : VV K m d →ₗ[K] MvPolynomial (Fin (m + 1) × Fin (m + 1)) K :=
  (theta K m vec).toLinearMap ∘ₗ (homogeneousSubmodule (Fin (m + 1)) K d).subtype
def RestRep2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m : ℕ), 1 ≤ m → ∀ (vec : Bool) (d : ℕ) (f : Module.Dual K (VV K m d)),
    ∃ P : VV K m d, ∀ Q, fockR (thV K m vec d P) (thV K m vec d Q) = f Q
def cForm (K : Type) [Field K] (m : ℕ) (vec : Bool) (d : ℕ) (β s : MvPolynomial (Fin (m + 1) × Fin (m + 1)) K) :
    VV K m d →ₗ[K] Module.Dual K (VV K m d) :=
  LinearMap.mk₂ K (fun P Q => fockR (thV K m vec d P * s) (thV K m vec d Q * β))
    (fun P P' Q => by rw [map_add, add_mul, fR_add_left])
    (fun t P Q => by rw [map_smul, smul_mul_assoc, fR_smul_left, smul_eq_mul])
    (fun P Q Q' => by rw [map_add, add_mul, fR_add_right])
    (fun t P Q => by rw [map_smul, smul_mul_assoc, fR_smul_right, smul_eq_mul])
end Formalism.MainNotions.TestSideCounting


