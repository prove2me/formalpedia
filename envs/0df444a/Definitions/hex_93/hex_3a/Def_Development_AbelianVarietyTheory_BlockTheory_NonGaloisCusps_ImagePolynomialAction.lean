-- Prove2me | Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
-- name    : Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T12:51:55.413729+00:00
-- url     : https://prove2.me/theorems/933aa9ee-baa5-4edc-a149-4115c57db1d8
-- title:
--   Image Polynomial Action
-- statement:
--   Definitions and structural lemmas for Image Polynomial Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/ImagePolynomialAction.lean

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Theorems.hex_b0.hex_a6.Thm_GlobalTheory_BK_Descent_mem_Zl_of_mem_Z
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_cb.hex_9e.Thm_GlobalTheory_BK_Lc_rankOneDat
import Theorems.hex_c6.hex_d8.Thm_GlobalTheory_BK_cls_mem_Z_rankOneDat
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_22.hex_4d.Thm_GlobalTheory_BK_jumps_rankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction
open PowerSeries GlobalTheory.BK
def shifts (U : Finset ℤ) (η : ℕ) : Finset ℤ := Finset.image₂ (· + ·) U (Finset.Icc 1 (η : ℤ))
def polyR (l e : ℕ) (U : Finset ℤ) (η : ℕ) : Polynomial ℤ :=
  ∏ n ∈ (shifts U η).erase 0, (Polynomial.X - Polynomial.C (n * e * l))
def polyR₁ (l e : ℕ) (U : Finset ℤ) (η : ℕ) : Polynomial ℤ := (polyR l e U η).divX
theorem mem_shifts {U : Finset ℤ} {η : ℕ} {n : ℤ} :
    n ∈ shifts U η ↔ ∃ i ∈ U, ∃ k : ℤ, (1 ≤ k ∧ k ≤ η) ∧ i + k = n := by
  rw [shifts, Finset.mem_image₂]
  simp only [Finset.mem_Icc]
example : shifts {-1, 0} 1 = {0, 1} := by decide
section Clauses
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
  {η H : ℕ} (D : BKDat O K l e a ι η H)
def FiniteFree : Prop := Module.Free O D.Z ∧ Module.Finite O D.Z
def Localisation : Prop :=
  Function.Injective (Descent.quotToPol D.toPhiMod η) ∧
  (∀ w : D.Pol, w ∈ D.PolEta η ↔
    ∃ n : ℕ, (l : K) ^ n • w ∈ LinearMap.range (Descent.quotToPol D.toPhiMod η)) ∧
  (D.desc.actQuot η).invariants.map (Descent.quotToPol D.toPhiMod η) = D.Z ∧
  ∀ w : D.Pol, w ∈ D.Zl ↔ ∃ n : ℕ, (l : K) ^ n • w ∈ D.Z
def Acts : Prop :=
  (∀ y ∈ divE l e η D.Man, D.EN y ∈ divE l e η D.Man) ∧
  (∀ m ∈ D.Man, D.EN m ∈ D.Man) ∧
  (∀ w ∈ D.Zl, D.Lc w ∈ D.Zl) ∧
  ∀ (g : TameGal K l e a), ∀ w ∈ D.PolEta η, D.desc.actPol g (D.Lc w) = D.Lc (D.desc.actPol g w)
def Integral : Prop := ∀ w ∈ D.Z, D.Lc w ∈ D.Z
def Semisimple (U : Finset ℤ) : Prop :=
  D.LcZ.IsSemisimple ∧
  (∀ μ : K, D.LcZ.HasEigenvalue μ → ∃ n ∈ shifts U η, μ = ((n * e * l : ℤ) : K)) ∧
  ⨆ n ∈ shifts U η, D.LcZ.eigenspace ((n * e * l : ℤ) : K) = ⊤
def Image (U : Finset ℤ) : Prop :=
  (∀ w ∈ LinearMap.range D.LcZ, Polynomial.aeval D.LcZ (polyR l e U η) w = 0 ∧
    (((polyR l e U η).eval 0 : ℤ) : K) • w =
      -D.LcZ (Polynomial.aeval D.LcZ (polyR₁ l e U η) w)) ∧
  ∀ W : Submodule K D.Zl, W ≤ W.comap D.LcZ → LinearMap.range D.LcZ ⊓ W = W.map D.LcZ
def IntegralImage (U : Finset ℤ) : Prop :=
  ∀ (c : ℤ), ∀ w ∈ LinearMap.range D.LcZ, (l : K) ^ c • (w : D.Pol) ∈ D.Z →
    ∃ z : D.Zl, (l : K) ^ c • (z : D.Pol) ∈ D.Z ∧
      (((polyR l e U η).eval 0 : ℤ) : K) • w = D.LcZ z
def Divisible : Prop :=
  (∀ w ∈ D.Z, ∃ z ∈ D.Z, (l : K) ^ η • w = D.vPol z) ∧
  ∀ y ∈ D.Y, (l : K) ^ η • y ∈ D.Y' ⊔ D.Minv
def IntegralityComputation : Prop :=
  (∀ m ∈ D.MM, ∃ p ∈ D.L, ∃ f ∈ D.FilMM (10 * H), m = p + f) ∧
  (∀ f ∈ D.FilMM (10 * H), Ezpow K l e (-(2 * H : ℤ)) • f ∈ D.Man) ∧
  ∀ y ∈ D.EM η, ∃ p ∈ D.L, ∃ f ∈ D.FilMM (10 * H), E K l e ^ (2 * H) • D.EN y = p + f
end Clauses
def Valuation (l e : ℕ) (U : Finset ℤ) (η N : ℕ) : Prop :=
  (∀ n ∈ shifts U η, |n| < l) ∧
  (polyR l e U η).eval 0 ≠ 0 ∧
  padicValInt l ((polyR l e U η).eval 0) = ((shifts U η).erase 0).card ∧
  ((shifts U η).erase 0).card ≤ U.card * η ∧ U.card * η ≤ (N + 1) * η
def Statement : Prop :=
  ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
    [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
    (η H : ℕ) (D : BKDat O K l e a ι η H), l ≠ 2 → 1 ≤ η → η < H →
    FiniteFree D ∧ Localisation D ∧ Acts D ∧ (10 * H + 2 ≤ l → Integral D) ∧ Divisible D ∧
    ∀ (U : Finset ℤ) (N : ℕ), D.jumps ⊆ U → U ⊆ Finset.Icc (-(η : ℤ)) H → U.card ≤ N + 1 →
      Semisimple D U ∧ Image D U ∧ (H + η < l → Valuation l e U η N) ∧
        (10 * H + 2 ≤ l → IntegralImage D U)
section Basic₂
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
  [TameDescentExponentData K l e a] {η H : ℕ}
example {j : ℤ} (h₁ : -(η : ℤ) ≤ j) (h₂ : j ≤ H) (hη : 1 ≤ η) :
    (rankOneDat O K l e a η H j h₁ h₂ 1).jumps ⊆ (({j} : Finset ℤ) : Set ℤ) ∧
      j + 1 ∈ shifts {j} η ∧
      (rankOneDat O K l e a η H j h₁ h₂ 1).LcZ.HasEigenvalue (((j + 1) * e * l : ℤ) : K) := by
  refine ⟨by rw [Finset.coe_singleton]; exact (jumps_rankOne j).le, mem_shifts.2 ⟨j, by simp, 1, ⟨le_rfl, by omega⟩, rfl⟩, ?_⟩
  obtain ⟨h, h0⟩ := cls_mem_Z_rankOneDat (O := O) (K := K) (l := l) (e := e) (a := a) h₁ h₂ hη
  refine Module.End.hasEigenvalue_of_hasEigenvector
    (x := ⟨_, Descent.mem_Zl_of_mem_Z _ h⟩) ⟨?_, fun h' => h0 (congrArg Subtype.val h')⟩
  rw [Module.End.mem_eigenspace_iff]
  exact Subtype.ext (Lc_rankOneDat h₁ h₂ 1)
end Basic₂
end GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction


