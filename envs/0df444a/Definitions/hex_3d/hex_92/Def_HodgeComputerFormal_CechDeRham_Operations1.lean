-- Prove2me | Definitions.hex_3d.hex_92.Def_HodgeComputerFormal_CechDeRham_Operations1
-- name    : HodgeComputerFormal_CechDeRham_Operations1
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:11:29.811656+00:00
-- url     : https://prove2.me/theorems/3d92878a-b01a-5f18-a449-28d508f112fe
-- title:
--   Čech–de Rham Operations: Alexander–Whitney Cup Product & Char-0 Alternating Retraction
-- statement:
--   Over an arbitrary commutative base ring `K`, this module establishes:
--   1. **Alexander–Whitney Cup Product on `cechDeRhamComplex sX U`:**
--   - `cechCup sX U m n : Tot^m →ₗ[K] Tot^n →ₗ[K] Tot^{m+n}` with sign `(-1)^{q₁ * p₂}`.
--   - `cechCup_totD`: graded Leibniz rule `d(x ⌣ y) = d(x) ⌣ y + (-1)^m • x ⌣ d(y)`.
--   - `cechCupH`: bilinear cup product on cohomology, commuting with `pullbackChainMap` and
--   `refinementMap`, descending to canonical `H_dR_cup`.
--   2. **Char-0 Alternating Čech Subcomplex & Quasi-Isomorphism:**
--   - `IsAltCech`, `cechAltBicomplex`, `cechAltComplex`.
--   - `cechAltProjLin` (antisymmetrization divided by `(q + 1)!`), commuting with `deRhamDiff`
--   and `cechDiff` via the explicit `shiftZero` / `extendZero` permutation-face bijection.
--   - `cechAltIncl : cechAltComplex → cechDeRhamComplex` and retraction `cechAltRetract`
--   (`retract ∘ incl = id`).
--   - `cechAltIncl_isQuasiIso` via the 2-out-of-3 diagram on `E_{alt, full}(U, U) ↪ E(U, U)`.
--   - `cechAltObj_subsingleton_of_ge`: strict vanishing in Čech degree `q ≥ U.m` (pigeonhole),
--   ensuring top-bidegree uniqueness on finite covers.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Operations.lean

import Definitions.hex_dd.hex_f7.Def_HodgeComputerFormal_CechDeRham_Core
import Definitions.hex_61.hex_ec.Def_HodgeComputerFormal_CechDeRham_BicomplexAPI
import Definitions.hex_8e.hex_cf.Def_HodgeComputerFormal_CechDeRham_LocalAPI
import Definitions.hex_ff.hex_6c.Def_HodgeComputerFormal_CechDeRham_ComplexAPI
import Mathlib.GroupTheory.Perm.Sign

/-!
# Čech–de Rham Operations: Alexander–Whitney Cup Product & Char-0 Alternating Retraction

Over an arbitrary commutative base ring `K`, this module establishes:
1. **Alexander–Whitney Cup Product on `cechDeRhamComplex sX U`:**
   - `cechCup sX U m n : Tot^m →ₗ[K] Tot^n →ₗ[K] Tot^{m+n}` with sign `(-1)^{q₁ * p₂}`.
   - `cechCup_totD`: graded Leibniz rule `d(x ⌣ y) = d(x) ⌣ y + (-1)^m • x ⌣ d(y)`.
   - `cechCupH`: bilinear cup product on cohomology, commuting with `pullbackChainMap` and
     `refinementMap`, descending to canonical `H_dR_cup`.
2. **Char-0 Alternating Čech Subcomplex & Quasi-Isomorphism:**
   - `IsAltCech`, `cechAltBicomplex`, `cechAltComplex`.
   - `cechAltProjLin` (antisymmetrization divided by `(q + 1)!`), commuting with `deRhamDiff`
     and `cechDiff` via the explicit `shiftZero` / `extendZero` permutation-face bijection.
   - `cechAltIncl : cechAltComplex → cechDeRhamComplex` and retraction `cechAltRetract`
     (`retract ∘ incl = id`).
   - `cechAltIncl_isQuasiIso` via the 2-out-of-3 diagram on `E_{alt, full}(U, U) ↪ E(U, U)`.
   - `cechAltObj_subsingleton_of_ge`: strict vanishing in Čech degree `q ≥ U.m` (pigeonhole),
     ensuring top-bidegree uniqueness on finite covers.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

/-! ## Part 1: Alexander–Whitney Cup Product -/

section CupProduct

variable {K : Type u} [CommRing K] {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

/-- Front face inclusion `Fin (q₁ + 1) → Fin (q₁ + q₂ + 1)`, sending `k ↦ k`. -/
def awFront (q₁ q₂ : ℕ) : Fin (q₁ + 1) → Fin (q₁ + q₂ + 1) :=
  fun k => ⟨k.1, by omega⟩

/-- Back face inclusion `Fin (q₂ + 1) → Fin (q₁ + q₂ + 1)`, sending `k ↦ q₁ + k`. -/
def awBack (q₁ q₂ : ℕ) : Fin (q₂ + 1) → Fin (q₁ + q₂ + 1) :=
  fun k => ⟨q₁ + k.1, by omega⟩

lemma opensInter_le_awFront {m : ℕ} (V : Fin m → X.Opens) {q₁ q₂ : ℕ}
    (α : Fin (q₁ + q₂ + 1) → Fin m) :
    opensInter V α ≤ opensInter V (α ∘ awFront q₁ q₂) :=
  le_iInf fun k => opensInter_le V α (awFront q₁ q₂ k)

lemma opensInter_le_awBack {m : ℕ} (V : Fin m → X.Opens) {q₁ q₂ : ℕ}
    (α : Fin (q₁ + q₂ + 1) → Fin m) :
    opensInter V α ≤ opensInter V (α ∘ awBack q₁ q₂) :=
  le_iInf fun k => opensInter_le V α (awBack q₁ q₂ k)

/-- Single bidegree term of the Alexander–Whitney Čech–de Rham cup product at
`(p₁, q₁) × (p₂, q₂) → (p₁ + p₂, q₁ + q₂)`. -/
def cechCupTerm (U : FinAffineCover X) (p₁ q₁ p₂ q₂ : ℕ)
    (x : cechObj sX U.open_ p₁ q₁) (y : cechObj sX U.open_ p₂ q₂) :
    cechObj sX U.open_ (p₁ + p₂) (q₁ + q₂) :=
  fun α =>
    (-1 : ℤ) ^ (q₁ * p₂) •
      deRhamWedge K (Sec sX (U.inter α)) p₁ p₂
        (deRhamSecRes sX (opensInter_le_awFront U.open_ α) p₁ (x (α ∘ awFront q₁ q₂)))
        (deRhamSecRes sX (opensInter_le_awBack U.open_ α) p₂ (y (α ∘ awBack q₁ q₂)))

lemma opensInter_finCongr {m q₁ q₂ : ℕ} (V : Fin m → X.Opens)
    (α : Fin (q₂ + 1) → Fin m) (h : q₁ + 1 = q₂ + 1) :
    opensInter V α = opensInter V (α ∘ finCongr h) := by
  apply Opens.ext; ext z
  change z ∈ opensInter V α ↔ z ∈ opensInter V (α ∘ finCongr h)
  simp only [mem_opensInter, Function.comp_apply]
  exact ⟨fun hz k => hz _, fun hz k => by
    have := hz ((finCongr h).symm k)
    simpa [Function.comp_apply] using this⟩

def castForm {A : Type u} [CommRing A] [Algebra K A] {p₁ p₂ : ℕ} (h : p₁ = p₂) :
    deRhamModule K A p₁ →ₗ[K] deRhamModule K A p₂ :=
  h ▸ LinearMap.id

lemma castForm_deRhamMap {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) {p₁ p₂ : ℕ} (h : p₁ = p₂)
    (ω : deRhamModule K A p₁) :
    deRhamMap f p₂ (castForm (K := K) h ω) = castForm (K := K) h (deRhamMap f p₁ ω) := by
  subst h; rfl

lemma castForm_deRhamDiff {A : Type u} [CommRing A] [Algebra K A] {p₁ p₂ : ℕ}
    (h : p₁ = p₂) (ω : deRhamModule K A p₁) :
    deRhamDiff K A p₂ (castForm (K := K) h ω) =
      castForm (K := K) (congrArg (· + 1) h) (deRhamDiff K A p₁ ω) := by
  subst h; rfl

/-- Single `(p₁, q₁, p₂, q₂)` summand of `cechCup` at `(p, q, α)` with `hp : p₁ + p₂ = p`
and `hq : q₁ + q₂ = q`. -/
def cechCupPiece (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sX U.open_ p₁ q₁) (y : cechObj sX U.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin U.m) : deRhamSec sX (U.inter α) p :=
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  (-1 : ℤ) ^ (q₁ * p₂) •
    castForm (K := K) hp
      (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α (by omega))) (p₁ + p₂)
        (deRhamWedge K (Sec sX (U.inter γ)) p₁ p₂
          (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
          (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂)))))

lemma cechCupPiece_zero_left (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q) (y : cechObj sX U.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin U.m) :
    cechCupPiece sX U hp hq 0 y α = 0 := by
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  change (-1 : ℤ) ^ (q₁ * p₂) •
      castForm (K := K) hp
        (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α (by omega))) (p₁ + p₂)
          (deRhamWedge K (Sec sX (U.inter γ)) p₁ p₂
            (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ 0)
            (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂))))) = 0
  simp only [map_zero, LinearMap.zero_apply, smul_zero]

lemma cechCupPiece_zero_right (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q) (x : cechObj sX U.open_ p₁ q₁)
    (α : Fin (q + 1) → Fin U.m) :
    cechCupPiece sX U hp hq x 0 α = 0 := by
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  change (-1 : ℤ) ^ (q₁ * p₂) •
      castForm (K := K) hp
        (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α (by omega))) (p₁ + p₂)
          (deRhamWedge K (Sec sX (U.inter γ)) p₁ p₂
            (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
            (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ 0))) = 0
  simp only [map_zero, smul_zero]

lemma cechCupPiece_add_left (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q) (x₁ x₂ : cechObj sX U.open_ p₁ q₁)
    (y : cechObj sX U.open_ p₂ q₂) (α : Fin (q + 1) → Fin U.m) :
    cechCupPiece sX U hp hq (x₁ + x₂) y α =
      cechCupPiece sX U hp hq x₁ y α + cechCupPiece sX U hp hq x₂ y α := by
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  change (-1 : ℤ) ^ (q₁ * p₂) •
      castForm (K := K) hp
        (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α (by omega))) (p₁ + p₂)
          (deRhamWedge K (Sec sX (U.inter γ)) p₁ p₂
            (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁
              (x₁ (γ ∘ awFront q₁ q₂) + x₂ (γ ∘ awFront q₁ q₂)))
            (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂))))) = _
  simp only [map_add, LinearMap.add_apply, smul_add]
  rfl

lemma cechCupPiece_smul_left (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q) (r : K) (x : cechObj sX U.open_ p₁ q₁)
    (y : cechObj sX U.open_ p₂ q₂) (α : Fin (q + 1) → Fin U.m) :
    cechCupPiece sX U hp hq (r • x) y α = r • cechCupPiece sX U hp hq x y α := by
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  let A := Sec sX (U.inter γ)
  let ω₁ : deRhamModule K A p₁ :=
    deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂))
  let ω₂ : deRhamModule K A p₂ :=
    deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂))
  change (-1 : ℤ) ^ (q₁ * p₂) •
      castForm (K := K) hp
        (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α (by omega))) (p₁ + p₂)
          (deRhamWedge K A p₁ p₂
            (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (r • x (γ ∘ awFront q₁ q₂)))
            ω₂)) =
    r • ((-1 : ℤ) ^ (q₁ * p₂) •
      castForm (K := K) hp
        (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α (by omega))) (p₁ + p₂)
          (deRhamWedge K A p₁ p₂ ω₁ ω₂)))
  rw [map_smul, ← algebraMap_smul A r ω₁, map_smul, LinearMap.smul_apply, algebraMap_smul,
      map_smul, map_smul, smul_comm]

lemma cechCupPiece_add_right (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q) (x : cechObj sX U.open_ p₁ q₁)
    (y₁ y₂ : cechObj sX U.open_ p₂ q₂) (α : Fin (q + 1) → Fin U.m) :
    cechCupPiece sX U hp hq x (y₁ + y₂) α =
      cechCupPiece sX U hp hq x y₁ α + cechCupPiece sX U hp hq x y₂ α := by
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  change (-1 : ℤ) ^ (q₁ * p₂) •
      castForm (K := K) hp
        (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α (by omega))) (p₁ + p₂)
          (deRhamWedge K (Sec sX (U.inter γ)) p₁ p₂
            (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
            (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂
              (y₁ (γ ∘ awBack q₁ q₂) + y₂ (γ ∘ awBack q₁ q₂))))) = _
  simp only [map_add, smul_add]
  rfl

lemma cechCupPiece_smul_right (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q) (r : K) (x : cechObj sX U.open_ p₁ q₁)
    (y : cechObj sX U.open_ p₂ q₂) (α : Fin (q + 1) → Fin U.m) :
    cechCupPiece sX U hp hq x (r • y) α = r • cechCupPiece sX U hp hq x y α := by
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  let A := Sec sX (U.inter γ)
  let ω₁ : deRhamModule K A p₁ :=
    deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂))
  let ω₂ : deRhamModule K A p₂ :=
    deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂))
  change (-1 : ℤ) ^ (q₁ * p₂) •
      castForm (K := K) hp
        (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α (by omega))) (p₁ + p₂)
          (deRhamWedge K A p₁ p₂ ω₁
            (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (r • y (γ ∘ awBack q₁ q₂))))) =
    r • ((-1 : ℤ) ^ (q₁ * p₂) •
      castForm (K := K) hp
        (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α (by omega))) (p₁ + p₂)
          (deRhamWedge K A p₁ p₂ ω₁ ω₂)))
  rw [map_smul, ← algebraMap_smul A r ω₂, map_smul, algebraMap_smul, map_smul, map_smul, smul_comm]

def cechCup (U : FinAffineCover X) (m n : ℕ) :
    (cechDeRhamBicomplex sX U).totObj m →ₗ[K]
      (cechDeRhamBicomplex sX U).totObj n →ₗ[K]
        (cechDeRhamBicomplex sX U).totObj (m + n) :=
  LinearMap.mk₂ K
    (fun x y p q h α =>
      ∑ p₁ : Fin (p + 1),
        if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
          cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
            (by omega) (by omega)
            (x p₁.1 (m - p₁.1) ⟨by omega⟩)
            (y (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
        else 0)
    (fun x₁ x₂ y => by
      funext p q h α
      change (∑ p₁ : Fin (p + 1),
          if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
              (p := p) (q := q) (by omega) (by omega)
              (x₁ p₁.1 (m - p₁.1) ⟨by omega⟩ + x₂ p₁.1 (m - p₁.1) ⟨by omega⟩)
              (y (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
          else 0) =
        (∑ p₁ : Fin (p + 1),
          if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
              (p := p) (q := q) (by omega) (by omega)
              (x₁ p₁.1 (m - p₁.1) ⟨by omega⟩)
              (y (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
          else 0) +
        (∑ p₁ : Fin (p + 1),
          if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
              (p := p) (q := q) (by omega) (by omega)
              (x₂ p₁.1 (m - p₁.1) ⟨by omega⟩)
              (y (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
          else 0)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      split_ifs with hq₁
      · exact cechCupPiece_add_left sX U _ _ _ _ _ α
      · exact (add_zero 0).symm)
    (fun r x y => by
      funext p q h α
      change (∑ p₁ : Fin (p + 1),
          if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
              (p := p) (q := q) (by omega) (by omega)
              (r • x p₁.1 (m - p₁.1) ⟨by omega⟩)
              (y (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
          else 0) =
        r • ∑ p₁ : Fin (p + 1),
          if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
              (p := p) (q := q) (by omega) (by omega)
              (x p₁.1 (m - p₁.1) ⟨by omega⟩)
              (y (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
          else 0
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      split_ifs with hq₁
      · exact cechCupPiece_smul_left sX U _ _ r _ _ α
      · exact (smul_zero r).symm)
    (fun x y₁ y₂ => by
      funext p q h α
      change (∑ p₁ : Fin (p + 1),
          if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
              (p := p) (q := q) (by omega) (by omega)
              (x p₁.1 (m - p₁.1) ⟨by omega⟩)
              (y₁ (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩ +
                y₂ (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
          else 0) =
        (∑ p₁ : Fin (p + 1),
          if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
              (p := p) (q := q) (by omega) (by omega)
              (x p₁.1 (m - p₁.1) ⟨by omega⟩)
              (y₁ (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
          else 0) +
        (∑ p₁ : Fin (p + 1),
          if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
              (p := p) (q := q) (by omega) (by omega)
              (x p₁.1 (m - p₁.1) ⟨by omega⟩)
              (y₂ (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
          else 0)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      split_ifs with hq₁
      · exact cechCupPiece_add_right sX U _ _ _ _ _ α
      · exact (add_zero 0).symm)
    (fun r x y => by
      funext p q h α
      change (∑ p₁ : Fin (p + 1),
          if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
              (p := p) (q := q) (by omega) (by omega)
              (x p₁.1 (m - p₁.1) ⟨by omega⟩)
              (r • y (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
          else 0) =
        r • ∑ p₁ : Fin (p + 1),
          if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
              (p := p) (q := q) (by omega) (by omega)
              (x p₁.1 (m - p₁.1) ⟨by omega⟩)
              (y (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
          else 0
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      split_ifs with hq₁
      · exact cechCupPiece_smul_right sX U _ _ r _ _ α
      · exact (smul_zero r).symm)

def totObjCast (U : FinAffineCover X) {a b : ℕ} (hab : a = b) :
    (cechDeRhamBicomplex sX U).totObj a ≃ₗ[K] (cechDeRhamBicomplex sX U).totObj b where
  toFun x p q h := x p q ⟨h.down.trans hab.symm⟩
  invFun x p q h := x p q ⟨h.down.trans hab⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end CupProduct

/-- Bundled graded Leibniz rule and pullback naturality for the Alexander–Whitney cup product. -/
structure OperationsCupBundle : Prop where
  cechCup_totD : ∀ {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X) (m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj m) (y : (cechDeRhamBicomplex sX U).totObj n),
    (cechDeRhamBicomplex sX U).totD (m + n) (cechCup sX U m n x y) =
      totObjCast sX U (Nat.succ_add m n)
        (cechCup sX U (m + 1) n ((cechDeRhamBicomplex sX U).totD m x) y) +
      (-1 : ℤ) ^ m • cechCup sX U m (n + 1) x ((cechDeRhamBicomplex sX U).totD n y)
  cechCup_pullback : ∀ {K : Type u} [CommRing K] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (U : FinAffineCover X) (V : FinAffineCover Y)
    (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i))
    (m n : ℕ) (x : (cechDeRhamBicomplex sY V).totObj m)
    (y : (cechDeRhamBicomplex sY V).totObj n),
    (pullbackChainMap hf U V ρ hρ).f (Int.ofNat (m + n)) (cechCup sY V m n x y) =
      cechCup sX U m n
        ((pullbackChainMap hf U V ρ hρ).f (Int.ofNat m) x)
        ((pullbackChainMap hf U V ρ hρ).f (Int.ofNat n) y)

end HodgeComputer.CechDeRham


