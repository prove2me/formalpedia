-- Prove2me | Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:44:54.423201+00:00
-- url     : https://prove2.me/theorems/70320f50-d981-43a0-afd6-122f5ba9255c
-- title:
--   Orth Subrepresentation
-- statement:
--   Definitions and structural lemmas for Orth Subrepresentation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/OrthSubrepresentation.lean

import Mathlib
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_AbByPOfComm
import Definitions.hex_6f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_InvariantSubspaceMobiusInverseRecEqOfFinrankLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Shin
open Polynomial GlobalTheory.CuspGL
open scoped Classical
def nrmG {G Γ : Type} [Group G] [Group Γ] (φ : Γ →* MulAut G) (s : Γ) (l : ℕ) (δ : G) : G :=
  ((List.range l).map fun i => φ (s ^ i) δ).prod
def Kills {G : Type} [Group G] (φ Y : G → ℂ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V),
    ∑ᶠ g, star (Y g) * LinearMap.trace ℂ V (ρ g) = 0 → ∑ᶠ g, star (φ g) • ρ g = 0
def KillsIrr {G : Type} [Group G] [Finite G] (φ Y : G → ℂ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V), ρ.IsIrreducible →
    ∑ᶠ g, star (Y g) * LinearMap.trace ℂ V (ρ g) = 0 → ∑ᶠ g, star (φ g) • ρ g = 0
namespace IsoPart
def conjRep {G : Type} [Group G] {n : ℕ} (σ : Representation ℂ G (Fin n → ℂ)) : Representation ℂ G (Fin n → ℂ) where
  toFun g := Matrix.toLin' ((LinearMap.toMatrix' (σ g)).map (starRingEnd ℂ))
  map_one' := by
    rw [map_one, Module.End.one_eq_id, LinearMap.toMatrix'_id, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.toLin'_one]
  map_mul' g h := by
    rw [map_mul, Module.End.mul_eq_comp, LinearMap.toMatrix'_comp, Matrix.map_mul, Matrix.toLin'_mul,
      Module.End.mul_eq_comp]
end IsoPart
def IsCl {G : Type} [Group G] (f : G → ℂ) : Prop := ∀ x y : G, f (y⁻¹ * x * y) = f x
def Reg (q m k : ℕ) : Prop := ∀ i : ℕ, 0 < i → i < m → ¬ k * q ^ i ≡ k [MOD q ^ m - 1]
section OneField
variable {F : Type} [Field F]
def ent {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (i j : ℕ) : F :=
  if h : i < n ∧ j < n then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
def tl (a : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : Matrix (Fin a) (Fin a) F := fun i j => ent M i j
def br (a b : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : Matrix (Fin b) (Fin b) F :=
  fun i j => ent M (a + i) (a + j)
def InPar (a : ℕ) {n : ℕ} (x : GL (Fin n) F) : Prop :=
  ∀ i j : Fin n, (j : ℕ) < a → a ≤ (i : ℕ) → (x : Matrix (Fin n) (Fin n) F) i j = 0
def toG {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : GL (Fin n) F := if h : IsUnit M then h.unit else 1
def tlG (a : ℕ) {n : ℕ} (x : GL (Fin n) F) : GL (Fin a) F := toG (tl a (x : Matrix (Fin n) (Fin n) F))
def brG (a b : ℕ) {n : ℕ} (x : GL (Fin n) F) : GL (Fin b) F := toG (br a b (x : Matrix (Fin n) (Fin n) F))
def gal {F' : Type} [Field F'] (t : F →+* F') (n : ℕ) : GL (Fin n) F →* GL (Fin n) F' :=
  Matrix.GeneralLinearGroup.map t
def hcTw (t : F →+* F) (a b : ℕ) (α : GL (Fin a) F → ℂ) (β : GL (Fin b) F → ℂ) (n : ℕ) : GL (Fin n) F → ℂ :=
  fun x => (Nat.card {p : GL (Fin n) F // InPar a p} : ℂ)⁻¹ *
    ∑ᶠ y : GL (Fin n) F, if InPar a (y⁻¹ * x * gal t n y) then
      α (tlG a (y⁻¹ * x * gal t n y)) * β (brG a b (y⁻¹ * x * gal t n y)) else 0
def hc (a b : ℕ) (α : GL (Fin a) F → ℂ) (β : GL (Fin b) F → ℂ) (n : ℕ) : GL (Fin n) F → ℂ :=
  hcTw (RingHom.id F) a b α β n
def psiG (S : F[X] → ℂ) (n : ℕ) : GL (Fin n) F → ℂ :=
  fun x => psi S (Fin n → F) (Matrix.toLin' (x : Matrix (Fin n) (Fin n) F))
def chG (S : F[X] → ℂ) (n : ℕ) : GL (Fin n) F → ℂ := fun x => S (Matrix.charpoly (x : Matrix (Fin n) (Fin n) F))
def cusp (θ : AlgebraicClosure F →* ℂ) (m k : ℕ) : GL (Fin m) F → ℂ :=
  fun x => (-1) ^ (m - 1) * psiG (rootSum θ k) m x
def deg (L : List (ℕ × ℕ)) : ℕ := (L.map Prod.fst).sum
def J (θ : AlgebraicClosure F →* ℂ) (L : List (ℕ × ℕ)) : (n : ℕ) → GL (Fin n) F → ℂ :=
  List.rec (motive := fun _ => (n : ℕ) → GL (Fin n) F → ℂ) (fun _ _ => 1)
    (fun p L ih n => hc p.1 (deg L) (cusp θ p.1 p.2) (ih (deg L)) n) L
def HFree {n : ℕ} (Y : GL (Fin n) F → ℂ) : Prop :=
  0 < n → ∑ᶠ x ∈ {x : GL (Fin n) F | ∀ i j : Fin n, (j : ℕ) + 1 < n →
    (x : Matrix (Fin n) (Fin n) F) i j = (1 : Matrix (Fin n) (Fin n) F) i j}, Y x = 0
end OneField
section TwoFields
variable {F F' : Type} [Field F] [Field F'] [Algebra F F']
def galAct (F F' : Type) [Field F] [Field F'] [Algebra F F'] (n : ℕ) :
    (F' ≃ₐ[F] F') →* MulAut (GL (Fin n) F') where
  toFun t :=
    { toFun := gal (t : F' →+* F') n
      invFun := gal (t.symm : F' →+* F') n
      left_inv := fun x => by ext i j; simp [gal]
      right_inv := fun x => by ext i j; simp [gal]
      map_mul' := fun x y => map_mul _ x y }
  map_one' := by ext x i j; simp [gal]
  map_mul' s t := by ext x i j; simp [gal]
def incl (F F' : Type) [Field F] [Field F'] [Algebra F F'] (n : ℕ) : GL (Fin n) F →* GL (Fin n) F' :=
  gal (algebraMap F F') n
def nrm (s : F' ≃ₐ[F] F') {n : ℕ} (δ : GL (Fin n) F') : GL (Fin n) F' :=
  nrmG (galAct F F' n) s (Module.finrank F F') δ
def IsNorm (s : F' ≃ₐ[F] F') {n : ℕ} (δ : GL (Fin n) F') (γ : GL (Fin n) F) : Prop :=
  IsConj (incl F F' n γ) (nrm s δ)
def shLift (s : F' ≃ₐ[F] F') {n : ℕ} (f : GL (Fin n) F → ℂ) (δ : GL (Fin n) F') : ℂ :=
  if h : ∃ γ, IsNorm s δ γ then f h.choose else 0
abbrev GHat (F F' : Type) [Field F] [Field F'] [Algebra F F'] (n : ℕ) : Type :=
  GL (Fin n) F' ⋊[galAct F F' n] (F' ≃ₐ[F] F')
def pullθ (ι : AlgebraicClosure F →ₐ[F] AlgebraicClosure F') (θ : AlgebraicClosure F' →* ℂ) :
    AlgebraicClosure F →* ℂ := θ.comp (ι : AlgebraicClosure F →* AlgebraicClosure F')
end TwoFields
def liftL (q l : ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.flatMap fun p => (List.range l).map fun i => (p.1 / l, p.2 * q ^ i)
def liftAll (q l : ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.flatMap fun p => if l ∣ p.1 then liftL q l [p] else [(p.1, p.2 * ∑ i ∈ Finset.range l, q ^ (p.1 * i))]
example : ¬ Kills (fun _ : ℤˣ => (1 : ℂ)) (fun g => ((g : ℤ) : ℂ)) := by
  intro h
  have h1 := h ℂ (Representation.trivial ℂ ℤˣ ℂ) (by
    rw [finsum_eq_sum_of_fintype]
    simp [UnitsInt.univ])
  rw [finsum_eq_sum_of_fintype] at h1
  have h2 := congrArg (fun F : ℂ →ₗ[ℂ] ℂ => F 1) h1
  simp [UnitsInt.univ] at h2
example : ¬ Kills (fun g : ℤˣ => 1 - ((g : ℤ) : ℂ)) (fun g => 1 - ((g : ℤ) : ℂ)) := by
  intro h
  let ρ : Representation ℂ ℤˣ (ℂ × ℂ) :=
    { toFun := fun g => LinearMap.prodMap LinearMap.id (((g : ℤ) : ℂ) • LinearMap.id)
      map_one' := by ext <;> simp
      map_mul' := fun g k => by ext <;> simp [mul_comm] }
  have hρ : ∀ g : ℤˣ, ρ g = LinearMap.prodMap LinearMap.id (((g : ℤ) : ℂ) • LinearMap.id) := fun _ => rfl
  have h1 := h (ℂ × ℂ) ρ (by
    rw [finsum_eq_sum_of_fintype]
    simp [UnitsInt.univ, hρ, LinearMap.trace_prodMap'])
  rw [finsum_eq_sum_of_fintype] at h1
  have h2 := congrArg (fun F : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) => (F (1, 0)).1) h1
  simp [UnitsInt.univ, hρ] at h2
example : Reg 2 2 1 := by unfold Reg; intro i h1 h2; interval_cases i; decide
example : liftAll 5 2 [(2, 1), (3, 2)] = [(1, 1), (1, 5), (3, 2 * (1 + 125))] := by decide
end GlobalTheory.Shin
end


