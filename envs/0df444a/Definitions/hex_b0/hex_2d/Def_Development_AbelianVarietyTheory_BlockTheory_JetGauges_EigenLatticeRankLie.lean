-- Prove2me | Definitions.hex_b0.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EigenLatticeRankLie
-- name    : Development_AbelianVarietyTheory_BlockTheory_JetGauges_EigenLatticeRankLie
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:45:47.711725+00:00
-- url     : https://prove2.me/theorems/b02dec8d-546c-475b-a750-9dbbedba253d
-- title:
--   Eigen Lattice Rank Lie
-- statement:
--   Definitions and structural lemmas for Eigen Lattice Rank Lie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/EigenLatticeRankLie.lean

import Mathlib
import Definitions.hex_be.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LieEig
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeRankLie
attribute [local instance] Over.cartesianMonoidalCategory
section Lattice
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {n : ℕ}
  {x : ∀ m : ℕ, Chart.sp (R₀ := R) (Chart.JetR R (Fin n) m) ⟶ G}
def lieAct (hx : Chart.IsUnivChart G n x) {O : Type} [CommRing O] (act : OAct O G) (a : O) :
    (Fin n → R) →ₗ[R] (Fin n → R) :=
  haveI := act.hom a
  Chart.tmap hx (act.act a)
def eigenLattice (hx : Chart.IsUnivChart G n x) {O : Type} [CommRing O] (act : OAct O G) (τ : O →+* R) :
    Submodule R (Fin n → R) where
  carrier := {c | ∀ a, lieAct hx act a c = τ a • c}
  zero_mem' a := by simp
  add_mem' {c c'} hc hc' a := by rw [map_add, hc a, hc' a, smul_add]
  smul_mem' r c hc a := by rw [map_smul, hc a, smul_comm]
example [IsDomain R] (hx : Chart.IsUnivChart G n x) {O : Type} [CommRing O] (act : OAct O G) (τ : O →+* R)
    (r : R) (hr : r ≠ 0) (c : Fin n → R) (h : r • c ∈ eigenLattice hx act τ) : c ∈ eigenLattice hx act τ := by
  intro a
  have := h a
  rw [map_smul, smul_comm] at this
  exact smul_right_injective _ hr this
end Lattice
section Extend
variable {R : Type} [CommRing R] (S : Type) [CommRing S] [Algebra R S]
abbrev fstOver (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : DualNumber S →ₐ[R] S :=
  (Chart.fstD S).restrictScalars R
variable {S}
abbrev scaleOver (R : Type) [CommRing R] [Algebra R S] (s : S) : DualNumber S →ₐ[R] DualNumber S :=
  (Chart.scaleD s).restrictScalars R
def dualLiftOver {n : ℕ} (c : Fin n → S) : Chart.JetR R (Fin n) 1 →ₐ[R] DualNumber S :=
  Chart.jetLift R (RingHom.ker (Chart.fstD S)) Chart.kerD_sq (fun j => TrivSqZeroExt.inr (c j))
    (fun _ => Chart.inr_mem_kerD _)
def tvecOver {G : Over (Spec (CommRingCat.of R))} {n : ℕ}
    (x : ∀ m : ℕ, Chart.sp (R₀ := R) (Chart.JetR R (Fin n) m) ⟶ G) (c : Fin n → S) :
    Chart.sp (R₀ := R) (DualNumber S) ⟶ G :=
  Chart.spMap (dualLiftOver c) ≫ x 1
def extendLin (S : Type) [CommRing S] [Algebra R S] {n : ℕ} (T : (Fin n → R) →ₗ[R] (Fin n → R)) :
    (Fin n → S) →ₗ[S] (Fin n → S) :=
  Matrix.toLin' ((LinearMap.toMatrix' T).map (algebraMap R S))
example {G : Over (Spec (CommRingCat.of R))} {n : ℕ}
    (x : ∀ m : ℕ, Chart.sp (R₀ := R) (Chart.JetR R (Fin n) m) ⟶ G) (c : Fin n → R) :
    tvecOver x c = Chart.tvec (x := x) c := rfl
example {n : ℕ} (T : (Fin n → R) →ₗ[R] (Fin n → R)) : extendLin R T = T := by
  simp [extendLin]
end Extend
def TangentBaseChange : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] (G : Over (Spec (CommRingCat.of R))) [GrpObj G] (n : ℕ)
    (x : ∀ m : ℕ, Chart.sp (R₀ := R) (Chart.JetR R (Fin n) m) ⟶ G) (hx : Chart.IsUnivChart G n x)
    (S : Type) [CommRing S] [Algebra R S],
    (∀ c : Fin n → S, Chart.spMap (fstOver R S) ≫ tvecOver x c = 1) ∧
    (∀ w : Chart.sp (R₀ := R) (DualNumber S) ⟶ G, Chart.spMap (fstOver R S) ≫ w = 1 →
      ∃! c : Fin n → S, w = tvecOver x c) ∧
    (∀ c c' : Fin n → S, tvecOver x (c + c') = tvecOver x c * tvecOver x c') ∧
    (∀ (s : S) (c : Fin n → S), tvecOver x (s • c) = Chart.spMap (scaleOver R s) ≫ tvecOver x c) ∧
    ∀ (f : G ⟶ G) [IsMonHom f] (c : Fin n → S),
      tvecOver x c ≫ f = tvecOver x (extendLin S (Chart.tmap hx f) c)
def EigenLatticeRank : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H)
    (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CharZero V]
    [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
    (t : SAB H (Sp V)) (k : Type) [Field k] [IsAlgClosed k] (j : V →+* k), Function.Injective j →
    ∀ ρ : k, ρ ^ 2 = -(H.d : k) → DetCond D t.act (Geo.Tor.spMap j) ρ →
    ∀ (n : ℕ) (x : ∀ m : ℕ, Chart.sp (R₀ := V) (Chart.JetR V (Fin n) m) ⟶ t.G) (hx : Chart.IsUnivChart t.G n x)
      (τ : 𝓞 E →+* V),
      (j (τ H.rt) = ρ → Module.finrank V (eigenLattice hx t.act τ) = D.p) ∧
      (j (τ H.rt) ≠ ρ → Module.finrank V (eigenLattice hx t.act τ) = D.q)
end GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeRankLie


