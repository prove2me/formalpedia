-- Prove2me | Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T09:13:37.219353+00:00
-- url     : https://prove2.me/theorems/e3464ffb-50e7-5861-9ca9-cec4ed61662e
-- title:
--   Finite Degree Morphisms
-- statement:
--   Definitions and structural lemmas for Finite Degree Morphisms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/FiniteDegreeMorphisms.lean

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_34.hex_16.Thm_GlobalTheory_VB_natCast_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh (IsFiniteQC)
open GlobalTheory.VB
namespace GlobalTheory.IndefiniteRowSideFullHecke.FiniteDegreeMorphisms
structure IsFiniteOfDegree {C' C : Scheme.{0}} [IsIntegral C] (π : C' ⟶ C) (m : ℕ) : Prop where

  isFinite : IsFinite π

  finrank_eq : π.finrank (genericPoint C) = m
section Clauses
variable (k : Type) [Field k] (C : Scheme.{0}) [Algebra k Γ(C, ⊤)] [IsIntegral C]
def DegAdditive : Prop :=
  ∀ S : ShortComplex C.Modules, S.ShortExact → IsFiniteQC S.X₁ → IsFiniteQC S.X₂ →
    IsFiniteQC S.X₃ → deg k S.X₂ = deg k S.X₁ + deg k S.X₃
def DegDual : Prop :=
  ∀ (E : C.Modules) (r : ℕ), IsVB E r → deg k (dual E) = -deg k E
def DegDet : Prop :=
  ∀ (E : C.Modules) (r : ℕ), IsVB E r → degLB k (det E r) = deg k E
def DegLeSat : Prop :=
  ∀ (E : C.Modules) (r : ℕ), IsVB E r → ∀ (G : C.Modules) (i : G ⟶ E), IsCohSub i →
    deg k G ≤ deg k (sat i)
def MaxSubDegExists : Prop :=
  ∀ (E : C.Modules) (r : ℕ), IsVB E r →
    BddAbove (subDegs k E) ∧ ∃ P : ℤ, IsMaxSubDeg k E P
variable {C} in

def ScalesDeg {C' : Scheme.{0}} [Algebra k Γ(C', ⊤)] [IsIntegral C'] (π : C' ⟶ C) (m : ℕ) : Prop :=
  ∀ (E : C.Modules) (r : ℕ), IsVB E r →
    deg k ((Scheme.Modules.pullback π).obj E) = m * deg k E ∧
    ∀ (G : C.Modules) (i : G ⟶ E), IsCohSub i →
      IsCohSub ((Scheme.Modules.pullback π).map i) ∧
      deg k ((Scheme.Modules.pullback π).obj G) = m * deg k G
def DegCover : Prop :=
  ∀ (C' : Scheme.{0}) [Algebra k Γ(C', ⊤)] [IsIntegral C'], IsSmoothProjCurve k C' →
    ∀ (π : C' ⟶ C) (m : ℕ), π ≫ strHom k C = strHom k C' → IsFiniteOfDegree π m →
      Flat π ∧ ScalesDeg k π m
def DegFrob (p : ℕ) [Fact p.Prime] [CharP k p] : Prop :=
  IsFiniteOfDegree (frob C p (natCast_eq_zero C p k)) p ∧
    Flat (frob C p (natCast_eq_zero C p k)) ∧ ScalesDeg k (frob C p (natCast_eq_zero C p k)) p
end Clauses
def CurveDegrees : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (C : Scheme.{0}) [Algebra k Γ(C, ⊤)] [IsIntegral C], IsSmoothProjCurve k C →
    DegAdditive k C ∧ DegDual k C ∧ DegDet k C ∧ DegLeSat k C ∧ DegCover k C ∧ DegFrob k C p ∧
      MaxSubDegExists k C
section Basic₂
open ProjSpace ProjCoh
variable {k : Type} [Field k] {C C' : Scheme.{0}} [Algebra k Γ(C, ⊤)] [IsIntegral C]
  [Algebra k Γ(C', ⊤)] [IsIntegral C']
example [Fact (Nat.Prime 3)] : IsSmoothProjCurve (AlgebraicClosure (ZMod 3))
    (PSpace (AlgebraicClosure (ZMod 3)) 1) := isSmoothProjCurve_line _
end Basic₂
end GlobalTheory.IndefiniteRowSideFullHecke.FiniteDegreeMorphisms


