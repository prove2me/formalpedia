-- Prove2me | Definitions.hex_de.hex_07.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsGroupHomog
-- name    : Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsGroupHomog
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T11:26:11.094131+00:00
-- url     : https://prove2.me/theorems/de073f29-d763-5054-a16f-a1eca03f05f3
-- title:
--   Is Group Homog
-- statement:
--   Definitions and structural lemmas for Is Group Homog, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsGroupHomog.lean

import Mathlib
import Definitions.hex_93.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_TheoremA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Short
open MvPolynomial ReciprocityTheory.ChartRestriction.G.T0
variable (F : Type) [Field F] {Ω : Type} [Field Ω] [Algebra F Ω] (D : ℕ) {N : ℕ}
abbrev coefField (x : Fin N → Ω) : IntermediateField F (OmS Ω D N) :=
  IntermediateField.adjoin F (Set.range (sImg (D := D) (0 : Fin (N + 1)) x))
def secDeg (x : Fin N → Ω) : ℕ := Module.finrank (coefField F D x) (OmS Ω D N)
def genForm (x : Fin N → Ω) : OmS Ω D N :=
  ∑ j : Fin (N + 1), sImg (D := D) (0 : Fin (N + 1)) x (0, j) * algebraMap Ω (OmS Ω D N) (Fin.cons (α := fun _ => Ω) 1 x j)
def normForm (x : Fin N → Ω) : OmS Ω D N := (Algebra.norm (coefField F D x) (genForm D x) : coefField F D x)
variable {F D} in

def InS (g : MvPolynomial (TVar D N) F) : Prop := ∀ p ∈ g.vars, p.1 ≠ 0
def IsNormChow (x : Fin N → Ω) (Ch : MvPolynomial (TVar D N) F) : Prop :=
  (∃ a b : MvPolynomial (TVar D N) F, a ≠ 0 ∧ b ≠ 0 ∧ InS a ∧ InS b ∧
    sHom (0 : Fin (N + 1)) x Ch * sHom (0 : Fin (N + 1)) x b = sHom (0 : Fin (N + 1)) x a * normForm F D x) ∧
  ∀ g, InS g → g ∣ Ch → IsUnit g
variable {F D} in

def IsGroupHomog (δ : ℕ) (G : MvPolynomial (TVar D N) F) : Prop :=
  ∀ i : Fin (D + 1), G.IsWeightedHomogeneous (fun p : TVar D N => if p.1 = i then 1 else 0) δ
example (c : F) : InS (C c : MvPolynomial (TVar D N) F) := fun p hp => by simp [vars_C] at hp
end GlobalTheory.CompanionTheory.Ar.Short


