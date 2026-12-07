-- Prove2me | Definitions.hex_38.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PlacesOfRationals_GenLeOfFintype
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PlacesOfRationals_GenLeOfFintype
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:52:25.073356+00:00
-- url     : https://prove2.me/theorems/3861d8c0-0580-589d-986e-425cfa74c024
-- title:
--   Gen Le Of Fintype
-- statement:
--   Definitions and structural lemmas for Gen Le Of Fintype, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PlacesOfRationals/GenLeOfFintype.lean

import Mathlib
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_c2.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ClPullApply
import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Kum
namespace UpperTheory.V.B3
section Grp
variable {Γ : Type} [Group Γ]
def GenLe (H : Subgroup Γ) (r : ℕ) : Prop := ∃ x : Fin r → Γ, Subgroup.closure (Set.range x) = H
def pairSum {ι : Type} [LinearOrder ι] (S : Finset ι) (r : ι → ℕ) : ℕ := ∑ i ∈ S, ∑ j ∈ S with i < j, r i * r j
variable {C : Type} [CommGroup C]
def orbSpan {κ : Type} (ρ : Γ →* Monoid.End C) (a : κ → C) : Subgroup C :=
  Subgroup.closure {c | ∃ σ i, c = ρ σ (a i)}
def OrbGen (ρ : Γ →* Monoid.End C) (A : Subgroup C) (g : ℕ) : Prop := ∃ a : Fin g → C, orbSpan ρ a = A
def coinv (l : ℕ) (ρ : Γ →* Monoid.End C) : Subgroup C :=
  Subgroup.closure ({c | ∃ a, c = a ^ l} ∪ {c | ∃ σ a, c = ρ σ a * a⁻¹})
end Grp
section Fld
variable (k L : Type) [Field k] [Field L] [NumberField L] [Algebra k L]
def clAct : (L ≃ₐ[k] L) →* Monoid.End (ClassGroup (𝓞 L)) where
  toFun σ := clMap σ.toRingEquiv
  map_one' := MonoidHom.ext fun c => Stick.clMap_refl L c
  map_mul' σ τ := MonoidHom.ext fun c => Stick.clMap_trans τ.toRingEquiv σ.toRingEquiv c
def ClGen (l g : ℕ) [Fact l.Prime] : Prop :=
  OrbGen (clAct k L) (CommGroup.primaryComponent (ClassGroup (𝓞 L)) l) g
variable (Ω : Type) [Field Ω] [Algebra k Ω]
abbrev resL [Algebra L Ω] [IsScalarTower k L Ω] [Normal k L] : G k Ω →* (L ≃ₐ[k] L) := AlgEquiv.restrictNormalHom L
def NoUnram [NumberField k] (l : ℕ) : Prop :=
  ∀ (N : Subgroup (G k Ω)) [N.Normal], IsOpen (N : Set (G k Ω)) → IsPGroup l (G k Ω ⧸ N) →
    (∀ B : ValuationSubring Ω, Ine (F := k) B ≤ N) → N = ⊤
end Fld
def pPart (m p : ℕ) : Subgroup (ZMod m)ˣ := (ZMod.unitsMap (Nat.ordCompl_dvd m p)).ker
def IsRecip (L Ω : Type) [Field L] [NumberField L] [Field Ω] [Algebra ℚ Ω] [Algebra L Ω] [IsScalarTower ℚ L Ω] [Normal ℚ L]
    {m : ℕ} (π : (ZMod m)ˣ →* (L ≃ₐ[ℚ] L)) : Prop :=
  ∀ g : G ℚ Ω, ∃ u : (ZMod m)ˣ, (∀ ζ : Ω, ζ ^ m = 1 → g ζ = ζ ^ (u : ZMod m).val) ∧ resL ℚ L Ω g = π u
def rk (p : ℕ) : ℕ := if p = 2 then 2 else 1
theorem jacobi_val_mul {N q : ℕ} [NeZero N] (h : q ∣ N) (a b : ZMod N) :
    jacobiSym (((a * b).val : ℕ) : ℤ) q = jacobiSym ((a.val : ℕ) : ℤ) q * jacobiSym ((b.val : ℕ) : ℤ) q := by
  rw [← jacobiSym.mul_left, ZMod.val_mul]
  apply jacobiSym.mod_left'
  exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_mod_of_dvd _ h)
theorem jacobi_val_one {N q : ℕ} [NeZero N] (h : q ∣ N) : jacobiSym ((((1 : ZMod N)).val : ℕ) : ℤ) q = 1 := by
  rw [← jacobiSym.one_left q, ZMod.val_one_eq_one_mod]
  apply jacobiSym.mod_left'
  exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_mod_of_dvd _ h)
def jacKer {N q : ℕ} [NeZero N] (h : q ∣ N) : Subgroup (ZMod N)ˣ where
  carrier := {u | jacobiSym (((u : ZMod N).val : ℕ) : ℤ) q = 1}
  one_mem' := jacobi_val_one h
  mul_mem' {a b} ha hb := by
    show jacobiSym ((((a : ZMod N) * b).val : ℕ) : ℤ) q = 1
    rw [jacobi_val_mul h, ha, hb, one_mul]
  inv_mem' {a} ha := by
    have := jacobi_val_mul h (a : ZMod N) (a⁻¹ : (ZMod N)ˣ)
    rw [Units.mul_inv, jacobi_val_one h, ha, one_mul] at this
    exact this.symm
def Lm (m q d : ℕ) [NeZero q] [NeZero d] : AbF where
  m := 2 ^ (m + 2) * q * d
  pos := Nat.pos_of_ne_zero (NeZero.ne _)
  H := (ZMod.unitsMap (((dvd_refl (2 ^ (m + 2))).mul_right q).mul_right d)).ker ⊓
    jacKer ((dvd_mul_left q (2 ^ (m + 2))).mul_right d) ⊓ jacKer (dvd_mul_left d (2 ^ (m + 2) * q))
end UpperTheory.V.B3
end


