-- Prove2me | Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:42:02.380067+00:00
-- url     : https://prove2.me/theorems/23c750db-0caa-51ff-bb65-962861fa5839
-- title:
--   Is VVGen Of Is Theta Family
-- statement:
--   Definitions and structural lemmas for Is VVGen Of Is Theta Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/IsVVGenOfIsThetaFamily.lean

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
def labelSymp {g M : ℕ} (a b : Fin (2 * g) → ZMod M) : ZMod M :=
  ∑ i, ∑ j, a i * b j * (stdSymp g i j : ℤ)
def thetaCoordIdx {g M : ℕ} (m r : ℕ) (a c : Fin (2 * g) → ZMod M) : Fin (2 * g) → ZMod M := r • a + m • c
def thetaCoordExp {g M : ℕ} (m r : ℕ) (a c : Fin (2 * g) → ZMod M) : ℕ :=
  ((((M + 1) / 2 : ℕ) : ZMod M) * labelSymp (m • c) (r • a)).val
def thetaRelExp {g M : ℕ} (m r : ℕ) (a b : Fin (2 * g) → ZMod M) : ℕ :=
  ((((m ^ 2 + 1) / 2 : ℕ) : ZMod M) * labelSymp a ((r ^ 2 * m) • b)).val
def IsThetaFamily {S : Scheme.{0}} (P : PolAV S) (N m : ℕ) {T : Over S} {I : Type} (x : I → (T ⟶ P.A))
    (th : LB.Sec (LPow P.A P.L 1 T)) (t : I → LB.Sec (LPow P.A P.L N T)) : Prop :=
  ∃ (s₁ : LB.Sec (LPow P.A P.L N T))
    (α : LB.Gen (LB.LinComb P.L (K := Fin 2) ![(snd T P.A).left, (snd T P.A ^ m).left] ![(N : ℤ), -1]))
    (U : I → ThetaGrp P.A P.L N T),
    α.IsGen ∧ IsTwistPull P.A P.L (mulT P.A T m) (snd T P.A ^ m) (lift_snd _ _) N 1 α th s₁ ∧
    (∀ i, SymLift P.A P.L N N (x i) (U i)) ∧ ∀ i, IsActOf P.A P.L N (U i) s₁ (t i)
namespace ThetaCoord
open CommPairing GlobalLift VVRank
variable {S : Scheme.{0}} {T T' : Over S}
section Labels
variable {A : Over S} [GrpObj A] [IsCommMonObj A] {n M : ℕ} [NeZero M] {pt : Fin n → (T ⟶ A)}
abbrev lab (pt : Fin n → (T ⟶ A)) (a : Fin n → ZMod M) : T ⟶ A := linComb pt fun i => (a i).val
end Labels
section Level
variable {P : PolAV S} {M : ℕ} {ze : Γ(S, ⊤)ˣ} (lev : Level P M ze) {g : ℕ} (hg : P.g = g)
end Level
end ThetaCoord
end GlobalTheory


