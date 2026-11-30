-- Prove2me | Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:06:09.521908+00:00
-- url     : https://prove2.me/theorems/712fdb86-3d81-5656-a3ea-29f4aa8597b9
-- title:
--   Cochain Degree Zero Subsingleton
-- statement:
--   Definitions and structural lemmas for Cochain Degree Zero Subsingleton, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' v u v' u' v'' u''
open GlobalTheory.CatH (face toLast)
namespace GlobalTheory.CompanionTheory.NatCoh
abbrev Mn : Type := SingleObj (Multiplicative ℕ)
abbrev Ch (n : ℕ) : Type := ComposableArrows Mn n
def val {x y : Mn} (h : x ⟶ y) : ℕ := Multiplicative.toAdd (show Multiplicative ℕ from h)
theorem val_comp {x y z : Mn} (f : x ⟶ y) (g : y ⟶ z) : val (f ≫ g) = val f + val g := by
  change Multiplicative.toAdd ((show Multiplicative ℕ from g) * (show Multiplicative ℕ from f)) = _
  rw [toAdd_mul, add_comm]; rfl
def natF : ℕ ⥤ Mn where
  obj _ := SingleObj.star _
  map {i j} _ := (Multiplicative.ofAdd (j - i) : Multiplicative ℕ)
  map_id i := by
    change Multiplicative.ofAdd (i - i) = 1
    simp
  map_comp {i j k} f g := by
    have h1 := leOfHom f
    have h2 := leOfHom g
    change Multiplicative.ofAdd (k - i) = Multiplicative.ofAdd (k - j) * Multiplicative.ofAdd (j - i)
    rw [← ofAdd_add]
    congr 1
    omega
def ch {n : ℕ} (c : Fin (n + 1) → ℕ) (hc : Monotone c) : Ch n := hc.functor ⋙ natF
def ht {n : ℕ} (s : Ch n) (i : Fin (n + 1)) : ℕ := val (s.map (homOfLE (Fin.zero_le i)))
theorem ht_add {n : ℕ} (s : Ch n) {i j : Fin (n + 1)} (h : i ≤ j) :
    ht s j = ht s i + val (s.map (homOfLE h)) := by
  unfold ht
  rw [← val_comp, ← s.map_comp]
  rfl
theorem ht_mono {n : ℕ} (s : Ch n) : Monotone (ht s) := fun i j h => by
  rw [ht_add s h]; omega
def sn {n : ℕ} (c : Fin (n + 1) → ℕ) (t : ℕ) : Fin (n + 2) → ℕ := Fin.snoc (α := fun _ => ℕ) c t
@[simp] theorem sn_castSucc {n : ℕ} (c : Fin (n + 1) → ℕ) (t : ℕ) (i : Fin (n + 1)) : sn c t i.castSucc = c i := by
  simp [sn]
@[simp] theorem sn_last {n : ℕ} (c : Fin (n + 1) → ℕ) (t : ℕ) : sn c t (Fin.last _) = t := by
  simp [sn]
theorem sn_mono {n : ℕ} {c : Fin (n + 1) → ℕ} (hc : Monotone c) {t : ℕ} (h : c (Fin.last n) ≤ t) : Monotone (sn c t) := by
  intro i j hij
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => exact le_rfl
    | cast i => rw [sn_castSucc, sn_last]; exact (hc (Fin.le_last i)).trans h
  | cast j =>
    induction i using Fin.lastCases with
    | last =>
      exfalso
      have : (Fin.last _ : Fin (n + 2)).1 ≤ j.castSucc.1 := hij
      simp at this
      have := j.2
      omega
    | cast i =>
      rw [sn_castSucc, sn_castSucc]
      exact hc (by simpa using hij)
def E {n : ℕ} (b : ℕ) (s : Ch n) : Ch (n + 1) :=
  ch (sn (ht s) (ht s (Fin.last n) + b)) (sn_mono (ht_mono s) (Nat.le_add_right _ _))
def len {n : ℕ} (s : Ch (n + 1)) : ℕ := val (toLast (Fin.last (n + 1)) s)
section Alg
variable {R : Type} [CommRing R] (N : Mn ⥤ ModuleCat.{w} R)
abbrev Vv : Type w := N.obj (SingleObj.star _)
def gp (k : ℕ) : Vv N →ₗ[R] Vv N :=
  (N.map (X := SingleObj.star _) (Y := SingleObj.star _) (Multiplicative.ofAdd k)).hom
def dp {n : ℕ} (φ : Ch n → Vv N) (s : Ch (n + 1)) : Vv N :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • φ (face i.castSucc s)
noncomputable def Pp (φ : ℕ → Vv N) : ℕ → Vv N
  | 0 => 0
  | a + 1 => gp N 1 (Pp φ a) + φ a
def m0 : Ch 0 := ch (fun _ => 0) monotone_const
end Alg
end GlobalTheory.CompanionTheory.NatCoh


