-- Prove2me | Definitions.hex_1c.hex_82.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_DegreeAdditiveFrobenius
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_DegreeAdditiveFrobenius
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T09:17:11.431487+00:00
-- url     : https://prove2.me/theorems/1c820549-b732-5c92-aaa1-f7c076f15400
-- title:
--   Degree Additive Frobenius
-- statement:
--   Definitions and structural lemmas for Degree Additive Frobenius, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/DegreeAdditiveFrobenius.lean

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh (IsFiniteQC)
open GlobalTheory.VB
namespace GlobalTheory.IndefiniteRowSideFullHecke.DegreeAdditiveFrobenius
def IsFiniteOfDegree {C' C : Scheme.{0}} [IsIntegral C'] [IsIntegral C] (π : C' ⟶ C) (m : ℕ) :
    Prop :=
  IsFinite π ∧ π (genericPoint C') = genericPoint C ∧ π.residueDegree (genericPoint C') = m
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
  ∀ (E ξ : C.Modules) (r : ℕ) (i : ξ ⟶ E), IsVB E r → IsCohSub i → deg k ξ ≤ deg k (sat i)
def SubDegBounded : Prop :=
  ∀ (E : C.Modules) (r : ℕ), IsVB E r →
    BddAbove (subDegs k E) ∧ ∃ P : ℤ, IsMaxSubDeg k E P ∧ 0 ≤ P
variable {C} in

def PullbackRules {C' : Scheme.{0}} [Algebra k Γ(C', ⊤)] [IsIntegral C'] (π : C' ⟶ C) (m : ℕ) :
    Prop :=
  Flat π ∧
  (∀ (E : C.Modules) (r : ℕ), IsVB E r →
    deg k ((Scheme.Modules.pullback π).obj E) = (m : ℤ) * deg k E) ∧
  (∀ (E ξ : C.Modules) (r : ℕ) (i : ξ ⟶ E), IsVB E r → IsCohSub i →
    IsCohSub ((Scheme.Modules.pullback π).map i) ∧
      deg k ((Scheme.Modules.pullback π).obj ξ) = (m : ℤ) * deg k ξ) ∧
  (∀ (E : C.Modules) (r : ℕ) (P P' : ℤ), IsVB E r → IsMaxSubDeg k E P →
    IsMaxSubDeg k ((Scheme.Modules.pullback π).obj E) P' → (m : ℤ) * P ≤ P')
def CoverRules : Prop :=
  ∀ (C' : Scheme.{0}) [Algebra k Γ(C', ⊤)] [IsIntegral C'] (π : C' ⟶ C) (m : ℕ),
    IsSmoothProjCurve k C' → π ≫ strHom k C = strHom k C' → IsFiniteOfDegree π m →
      PullbackRules k π m
def FrobeniusRules : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [CharP k p],
    IsFiniteOfDegree (frob C p (natCast_eq_zero C p k)) p ∧
      PullbackRules k (frob C p (natCast_eq_zero C p k)) p
end Clauses
def CurveDegrees : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (C : Scheme.{0}) [Algebra k Γ(C, ⊤)] [IsIntegral C],
    IsSmoothProjCurve k C →
      DegAdditive k C ∧ DegDual k C ∧ DegDet k C ∧ DegLeSat k C ∧ CoverRules k C ∧
        FrobeniusRules k C ∧ SubDegBounded k C
open GlobalTheory.ProjSpace GlobalTheory.ProjCoh in
attribute [local instance] MvPolynomial.gradedAlgebra in

example (H : CurveDegrees) (k : Type) [Field k] [IsAlgClosed k] [Fact (Nat.Prime 3)] [CharP k 3] :
    deg k ((frobPull 3 (natCast_eq_zero (PSpace k 1) 3 k)).obj (sheafO k 1 2)) = 6 := by
  have h := ((H k (PSpace k 1) (isSmoothProjCurve_line k)).2.2.2.2.2.1 3).2.2.1 _ 1
    (isVB_sheafO k 2)
  rw [deg_sheafO] at h
  exact h
end GlobalTheory.IndefiniteRowSideFullHecke.DegreeAdditiveFrobenius


