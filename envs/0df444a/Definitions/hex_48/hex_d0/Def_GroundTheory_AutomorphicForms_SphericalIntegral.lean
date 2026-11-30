-- Prove2me | Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
-- name    : GroundTheory_AutomorphicForms_SphericalIntegral
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-30T14:35:16.830156+00:00
-- url     : https://prove2.me/theorems/48d0dd5d-0a1a-5b3a-b3bc-dd94abbb0d74
-- title:
--   Spherical Integral
-- statement:
--   Definitions and structural lemmas for Spherical Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SphericalIntegral.lean

import Mathlib
import Definitions.hex_12.hex_e1.Def_GroundTheory_AutomorphicForms_SphericalMinuscule
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_31.hex_7f.Thm_GroundTheory_Automorphic_Iwasawa_coe_torusPow
import Theorems.hex_d1.hex_a4.Thm_GroundTheory_Automorphic_Iwasawa_torusPow_neg
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_5f.hex_24.Thm_GroundTheory_Automorphic_Spherical_exists_gMat
import Theorems.hex_99.hex_73.Thm_GroundTheory_Automorphic_Spherical_gMat_mem_minusculeSet
import Theorems.hex_59.hex_99.Thm_GroundTheory_Automorphic_Spherical_mul_mem_minusculeSet
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_af.hex_9f.Thm_GroundTheory_Automorphic_indicator_mem_locallyConstantCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply


set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Polynomial
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
namespace Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
theorem minusculeSet_eq (k : ℕ) :
    minusculeSet F n k = ⋃ (S : {S : Finset (Fin n) // S.card = k}) (c : Pairs S.1 → 𝓀[F]),
      gMat S.1 c • (integralGL F n : Set (GL (Fin n) F)) := by
  ext g
  simp only [Set.mem_iUnion]
  constructor
  · intro hg
    obtain ⟨S, hS, c, hc⟩ := exists_gMat hg
    refine ⟨⟨S, hS⟩, c, ?_⟩
    have hk : (gMat S c)⁻¹ * g ∈ integralGL F n := QuotientGroup.eq.1 hc
    exact ⟨_, hk, by simp [smul_eq_mul]⟩
  · rintro ⟨⟨S, hS⟩, c, k', hk', rfl⟩
    have := mul_mem_minusculeSet (gMat_mem_minusculeSet S c) (integralGL F n).one_mem hk'
    rw [one_mul, hS] at this
    exact this
theorem isCompact_minusculeSet (k : ℕ) : IsCompact (minusculeSet F n k) := by
  rw [minusculeSet_eq]
  exact isCompact_iUnion fun S => isCompact_iUnion fun c => (isCompact_integralGL F n).smul _
theorem isOpen_minusculeSet (k : ℕ) : IsOpen (minusculeSet F n k) := by
  rw [minusculeSet_eq]
  exact isOpen_iUnion fun S => isOpen_iUnion fun c => (isOpen_integralGL F n).smul _
theorem mul_mem_minusculeSet_iff {k : ℕ} {a g b : GL (Fin n) F} (ha : a ∈ integralGL F n)
    (hb : b ∈ integralGL F n) : a * g * b ∈ minusculeSet F n k ↔ g ∈ minusculeSet F n k := by
  refine ⟨fun h => ?_, fun h => mul_mem_minusculeSet h ha hb⟩
  have := mul_mem_minusculeSet h ((integralGL F n).inv_mem ha) ((integralGL F n).inv_mem hb)
  simpa [mul_assoc] using this
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
variable (μ) in

def indicatorHecke (U : Set (GL (Fin n) F)) (hc : IsCompact U) (ho : IsOpen U)
    (hU : ∀ k ∈ integralGL F n, ∀ x, (k * x ∈ U ↔ x ∈ U) ∧ (x * k ∈ U ↔ x ∈ U)) :
    SphericalHecke μ (F := F) (n := n) :=
  HeckeAlgebraLevel.mk _ _ (HeckeAlgebra.mk μ (U.indicator fun _ => (1 : ℂ))
    (indicator_mem_locallyConstantCompactSupport hc ho 1)) fun k hk x => by
      simp only [HeckeAlgebra.coe_mk]
      constructor
      · by_cases h : x ∈ U
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hU k hk x).1.2 h)]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ((hU k hk x).1.1 h'))]
      · by_cases h : x ∈ U
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hU k hk x).2.2 h)]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ((hU k hk x).2.1 h'))]
variable (μ) in

def minusculeHecke (k : ℕ) : SphericalHecke μ (F := F) (n := n) :=
  indicatorHecke μ (minusculeSet F n k) (isCompact_minusculeSet k) (isOpen_minusculeSet k)
    fun a ha x => ⟨by simpa using mul_mem_minusculeSet_iff (g := x) ha (integralGL F n).one_mem,
      by simpa using mul_mem_minusculeSet_iff (g := x) (integralGL F n).one_mem ha⟩
theorem torusPow_const_comm (t : ℤ) (g : GL (Fin n) F) :
    torusPow F n (fun _ => t) * g = g * torusPow F n (fun _ => t) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Units.val_mul, Units.val_mul, coe_torusPow, diagonal_mul, mul_diagonal, mul_comm]
variable (F n) in

def centralSet : Set (GL (Fin n) F) :=
  torusPow F n (fun _ => -1) • (integralGL F n : Set (GL (Fin n) F))
theorem mem_centralSet {g : GL (Fin n) F} :
    g ∈ centralSet F n ↔ (torusPow F n (fun _ => -1))⁻¹ * g ∈ integralGL F n := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [smul_eq_mul] using hx
  · intro h
    exact ⟨_, h, by simp [smul_eq_mul]⟩
variable (μ) in

def centralHecke : SphericalHecke μ (F := F) (n := n) :=
  indicatorHecke μ (centralSet F n) ((isCompact_integralGL F n).smul _)
    ((isOpen_integralGL F n).smul _) fun a ha x => by
      simp only [mem_centralSet]
      have hz : (torusPow F n (fun _ => (-1 : ℤ)))⁻¹ = torusPow F n (fun _ => 1) := by
        rw [← torusPow_neg]
        congr 1
      rw [hz]
      constructor
      · rw [← mul_assoc, torusPow_const_comm 1 a, mul_assoc]
        exact ⟨fun h => by simpa [mul_assoc] using mul_mem (inv_mem ha) h, fun h => mul_mem ha h⟩
      · rw [← mul_assoc]
        exact ⟨fun h => by simpa [mul_assoc] using mul_mem h (inv_mem ha), fun h => mul_mem h ha⟩
variable (F) in

def qF : ℕ := Nat.card 𝓀[F]
variable (F) in

def yElt (i : Fin n) : LaurentRing n := single (Pi.single i 1) ((qF F : ℂ) ^ (n - 1 - i.val))
end Spherical
end GroundTheory.Automorphic


