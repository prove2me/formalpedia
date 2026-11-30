-- Prove2me | Definitions.hex_19.hex_db.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FieldTwistConditions
-- name    : Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FieldTwistConditions
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:56:04.378058+00:00
-- url     : https://prove2.me/theorems/19db1f28-e9e5-5a22-91a6-100406b9d6bd
-- title:
--   Field Twist Conditions
-- statement:
--   Definitions and structural lemmas for Field Twist Conditions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/FieldTwistConditions.lean

import Mathlib
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.L2.Theta
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (zeta)
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.FieldTwistConditions
def condE (D : D7) : ℕ := D.host.QS * D.host.q * D.host.d
def IsSpecial (D : D7) (p : ℕ) : Prop :=
  (p = D.host.pde ∨ p = D.host.pde') ∧ p % Nat.lcm 15 (condE D) = 1
def lev (D : D7) (p : ℕ) : ℕ := D.host.g 0 * D.host.g 1 * p
structure FieldCond (D : D7) (p : ℕ) : Prop where
  full : OFull D
  root : zeta (lev D p) ∈ FO D
  curve : GlobalTheory.CompRat.CurveOver (hostOfRecord D) (FO D) (lev D p)
  typeNorm : OKPsi D
structure FieldCondBoth (D : D7) : Prop where
  full : OFull D
  root : zeta (lev D (D.host.pde * D.host.pde')) ∈ FO D
  curve : GlobalTheory.CompRat.CurveOver (hostOfRecord D) (FO D) (lev D (D.host.pde * D.host.pde'))
  typeNorm : OKPsi D
  curveOverRationalsLevel12 : GlobalTheory.CompRat.CurveOver (hostOfRecord D) (FO D) 12
  rootG : ∀ i, zeta (D.host.g i * (D.host.g i - 1)) ∈ FO D
  root3 : zeta (3 ^ 4) ∈ FO D
  root5 : zeta (5 ^ 4) ∈ FO D
abbrev AfE (D : D7) : Type := Af D.host.F ⊗[D.host.F] D.host.E
def bar (D : D7) : AfE D →+* AfE D := sigR (R := Af D.host.F) D.conjF
def barU (D : D7) : (AfE D)ˣ →* (AfE D)ˣ := Units.map (bar D).toMonoidHom
def NormOne (D : D7) (u : (AfE D)ˣ) : Prop := (u : AfE D) * bar D u = 1
def ratU (D : D7) : D.host.Eˣ →* (AfE D)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight : D.host.E →ₐ[D.host.F] AfE D).toRingHom.toMonoidHom
def quotBar (D : D7) : (AfE D)ˣ →* (AfE D)ˣ := MonoidHom.id _ / barU D
def SuppAt (D : D7) (v : HeightOneSpectrum (𝓞 D.host.F)) (u : (AfE D)ˣ) : Prop :=
  ∀ a : Af D.host.F, a v = 0 → (a ⊗ₜ[D.host.F] (1 : D.host.E)) * ((u : AfE D) - 1) = 0
def InertiaAt (D : D7) (v : HeightOneSpectrum (𝓞 D.host.F)) (u : (AfE D)ˣ) : Prop :=
  NormOne D u ∧ (u : AfE D) ∈ intAE D ∧ SuppAt D v u
def Reads (D : D7) (ξ : (AfE D)ˣ →* ℂˣ) (δ : (AE D)ˣ →* Circle) : Prop :=
  ∀ x : (AE D)ˣ, ((ξ (quotBar D (Units.map (finPart D).toMonoidHom x)) : ℂˣ) : ℂ) = (δ x : ℂ)
structure TwistCond (D : D7) (p : ℕ) (ξ : (AfE D)ˣ →* ℂˣ) : Prop where
  rat : ∀ z : D.host.Eˣ, (z : D.host.E) * D.host.conj (z : D.host.E) = 1 → ξ (ratU D z) = 1
  tame : ∀ u, NormOne D u → (∃ y ∈ intAE D, (u : AfE D) - 1 = p • y) → ξ u = 1
  inertia : ∀ v : HeightOneSpectrum (𝓞 D.host.F), (p : 𝓞 D.host.F) ∈ v.asIdeal →
    ∀ n : ℕ, (∀ u, InertiaAt D v u → ξ u ^ n = 1) ↔ 15 ∣ n
  fin : ∃ n : ℕ, 0 < n ∧ ∀ u, NormOne D u → ξ u ^ n = 1
  val : ∀ u, NormOne D u → ((ξ u : ℂˣ) : ℂ) ∈ FO D
structure RunCond (D : D7) (p : ℕ) (ξ : (AfE D)ˣ →* ℂˣ) : Prop where
  special : IsSpecial D p
  field : FieldCond D p
  twist : TwistCond D p ξ
variable {D : D7}
end GlobalTheory.IndefiniteRowSideFullHecke.FieldTwistConditions


