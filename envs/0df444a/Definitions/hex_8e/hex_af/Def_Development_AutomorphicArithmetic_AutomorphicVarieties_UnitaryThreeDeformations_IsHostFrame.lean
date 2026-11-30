-- Prove2me | Definitions.hex_8e.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsHostFrame
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsHostFrame
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:03:45.864436+00:00
-- url     : https://prove2.me/theorems/8eaff422-3142-505f-a16f-0299164727a2
-- title:
--   Is Host Frame
-- statement:
--   Definitions and structural lemmas for Is Host Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/IsHostFrame.lean

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_f0.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_Counts
import Definitions.hex_ea.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_OrbitVanishingLocal
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.U3 IsLocalRing
namespace UpperTheory.V.UnitaryThreeInertia
structure HostData (l e : ℕ) {O : Type} [CommRing O] {N : ℕ} (ψ : DirichletCharacter O N) (o₁ : ℕ) : Prop where
  l_odd : l ≠ 2
  e_pos : 1 ≤ e
  N_even : Even N
  par : PsiEven e ψ
  o_pos : 1 ≤ o₁
  ord : ∀ r : ℕ, r.Prime → r ≠ 2 → comp r (th0 l ψ) ^ (2 * o₁) = 1
  R : ∀ v ∈ Tb l ψ, 8 * o₁ * v ^ 2 < 2 ^ c2 ψ
  four_le : 4 ≤ c2 ψ
abbrev Pl : Type := HeightOneSpectrum (𝓞 ℚ)
variable (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
def eta4 : G ℚ Ω →* ℤˣ := Chr.dirG ℚ Ω (ZMod.χ₄ : DirichletCharacter ℤ 4)
abbrev Gam (S : Finset Pl) : Type := GS Ω (S : Set Pl)
variable {l : ℕ} [Fact l.Prime] (c : Coef l) {N : ℕ} [NeZero N]
structure IsHostFrame (e : ℕ) (ψ : DirichletCharacter c.O N) (S : Finset Pl) (A : S → ValuationSubring Ω)
    (F : Frame c.O (G ℚ Ω) (Gam Ω S) S) : Prop where
  mem : ∀ v : Pl, v ∈ S ↔ ((l * N : ℕ) : 𝓞 ℚ) ∈ v.asIdeal
  isOver : ∀ v, IsPlaceOver (A v) v.1
  π : F.π = toGS Ω _
  η : F.η.comp F.π = eta4 Ω
  Ψ : F.Ψ.comp F.π = Chr.Psi l e (Chr.dirG ℚ Ω ψ)
  cc : ∃ σ : G ℚ Ω, IsCC σ ∧ F.π σ = F.c
  D : ∀ v, F.D v = Dec (F := ℚ) (A v)
  I : ∀ v, F.I v = Ine (F := ℚ) (A v)
  vl : ((l : ℕ) : 𝓞 ℚ) ∈ F.vl.1.asIdeal
  Sb : ∀ v, v ∈ F.Sb ↔ ∃ p ∈ HV.Sb l ψ, ((p : ℕ) : 𝓞 ℚ) ∈ v.1.asIdeal
def vl1 (l : ℕ) [Fact l.Prime] (x : PadicAlgCl l) : ℝ := -Real.log ‖x‖ / Real.log l
def XData (l : ℕ) {O : Type} [CommRing O] {N : ℕ} (ψ : DirichletCharacter O N) (q : ℕ) : Prop :=
  0 < q ∧ (th1 l ψ ^ 2).conductor ∣ q ∧ 2 * (l * q) * 4 ^ n0 l ψ ≤ 2 ^ c2 ψ
end UpperTheory.V.UnitaryThreeInertia
end


