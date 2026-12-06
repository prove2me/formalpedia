-- Prove2me | Definitions.hex_01.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GradedDifferentComparison
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GradedDifferentComparison
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T19:18:36.988881+00:00
-- url     : https://prove2.me/theorems/0184925b-85ce-543f-af13-99edab0351f0
-- title:
--   Graded Different Comparison
-- statement:
--   Definitions and structural lemmas for Graded Different Comparison, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GradedDifferentComparison.lean

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_08.hex_ed.Thm_GlobalTheory_HTLat_isSplitting_embO
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_4d.hex_c5.Thm_GlobalTheory_PadicComplexHost_not_isUnit_p
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open scoped NNReal NumberField Classical
open GlobalTheory.HTLat GlobalTheory.EigenSplit
namespace GlobalTheory.IndefiniteRowSideFullHecke.GradedDifferentComparison
section Valuations
variable {C : Type} [Field C]
def absDifferent (v : Valuation C ℝ≥0) {E : Type} [Field E] [NumberField E] (τ : E →+* C) : ℝ≥0 :=
  sSup {r | ∃ x ∈ differentIdeal ℤ (𝓞 E), v (τ x) = r}
def valDifferent_vp (p : ℕ) (v : Valuation C ℝ≥0) {E : Type} [Field E] [NumberField E]
    (τ : E →+* C) : ℝ :=
  Real.log (absDifferent v τ) / Real.log (v (p : C))
def IsPowMul_vp (p : ℕ) (v : Valuation C ℝ≥0) {O : Type} [CommRing O] [Algebra O C] {U : Type}
    [AddCommGroup U] [Module C U] [Module O U] [IsScalarTower O C U] (t : ℝ)
    (La La' : Submodule O U) : Prop :=
  ∃ u : C, (v u : ℝ) = (v (p : C) : ℝ) ^ t ∧ La' = scaleLat u La
example (p : ℕ) (v : Valuation C ℝ≥0) {O : Type} [CommRing O] [Algebra O C] {U : Type}
    [AddCommGroup U] [Module C U] [Module O U] [IsScalarTower O C U] (La : Submodule O U) :
    IsPowMul_vp p v 1 La (scaleLat (p : C) La) := ⟨p, (Real.rpow_one _).symm, rfl⟩
end Valuations
section AtAPoint
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] [Algebra ℤ_[p] C] [Algebra ℤ_[p] O] [IsScalarTower ℤ_[p] O C] [IsAlgClosed C]
  [CharZero C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
  {E : Type} [Field E] [NumberField E] [StarRing (𝓞 E)] (P : Point p v O (𝓞 E))
abbrev Flags (Ψ : Finset (E →+* C)) (N j : ℕ) : Type :=
  ∀ τ : Ψ, P.Frame (embO P.integers τ.1) N j
abbrev wHT (τ : E →+* C) : Submodule O P.V :=
  P.wHT (σ := fun φ : E →+* C => embO P.integers φ) (isSplitting_embO P.integers) τ
abbrev omHT (τ : E →+* C) : Submodule O P.OmC :=
  P.omHT (σ := fun φ : E →+* C => embO P.integers φ) (isSplitting_embO P.integers) τ
abbrev wRec (τ : E →+* C) : Submodule O P.V := P.wRec (embO P.integers τ)
abbrev omRec (τ : E →+* C) : Submodule O P.OmC :=
  P.omRec (σ := fun φ : E →+* C => embO P.integers φ) (isSplitting_embO P.integers) τ
variable {P} {Ψ : Finset (E →+* C)} {N j : ℕ}
def phiDiff_vp (F : Flags P Ψ N j) (lam : Ψ → Fin N → ℝ) : ℝ :=
  Point.phiHT_vp (σ := fun φ : E →+* C => embO P.integers φ) (isSplitting_embO P.integers) Ψ F lam -
    Point.phiRec_vp (σ := fun φ : E →+* C => embO P.integers φ) (isSplitting_embO P.integers) Ψ F lam
def GradedComparison (F : Flags P Ψ N j) : Prop :=
  ∃ a : Ψ → Fin N → ℝ,
    (∀ τ i, 0 ≤ a τ i ∧ a τ i ≤ 1 / ((p : ℝ) - 1)) ∧
    (∀ (τ : Ψ) (i : Fin N), (i : ℕ) < j →
      IsPowMul_vp p v (-a τ i - valDifferent_vp p v τ.1)
        (grAt C (wRec P τ.1) (F τ).f i) (grAt C (wHT P τ.1) (F τ).f i)) ∧
    (∀ (τ : Ψ) (i : Fin N), j ≤ (i : ℕ) →
      IsPowMul_vp p v (a τ i)
        (grAt C (omRec P τ.1) (P.alC ∘ (F τ).f) i) (grAt C (omHT P τ.1) (P.alC ∘ (F τ).f) i)) ∧
    (∀ lam : Ψ → Fin N → ℝ, phiDiff_vp F lam = -Real.log p * ∑ τ : Ψ,
      ((∑ i : Fin N with i.val < j, lam τ i * (valDifferent_vp p v τ.1 + a τ i)) -
        ∑ i : Fin N with j ≤ i.val, lam τ i * a τ i)) ∧
    ∀ lam : Ψ → Fin N → ℝ, |phiDiff_vp F lam| ≤ Real.log p * ∑ τ : Ψ,
      (1 / ((p : ℝ) - 1) * ∑ i, |lam τ i| +
        valDifferent_vp p v τ.1 * |∑ i : Fin N with i.val < j, lam τ i|)
end AtAPoint
def PointwiseGeneral : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] (v : Valuation C ℝ≥0) (O : Type) [CommRing O]
    [Algebra O C] [Algebra ℤ_[p] C] [Algebra ℤ_[p] O] [IsScalarTower ℤ_[p] O C] [IsAlgClosed C]
    [CharZero C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
    (E : Type) [Field E] [NumberField E] [StarRing (𝓞 E)] (P : Point p v O (𝓞 E))
    (Ψ : Finset (E →+* C)) (N j : ℕ) (F : Flags P Ψ N j), GradedComparison F
section PadicComplex
@[reducible] def algInt (p : ℕ) [Fact p.Prime] : Algebra ℤ_[p] 𝓞_ℂ_[p] := (padicIntHom p).toAlgebra
@[reducible] def algField (p : ℕ) [Fact p.Prime] : Algebra ℤ_[p] ℂ_[p] :=
  ((algebraMap 𝓞_ℂ_[p] ℂ_[p]).comp (padicIntHom p)).toAlgebra
attribute [local instance] algInt algField
theorem tower (p : ℕ) [Fact p.Prime] :
    @IsScalarTower ℤ_[p] 𝓞_ℂ_[p] ℂ_[p] (algInt p).toSMul Algebra.toSMul (algField p).toSMul :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
theorem fact_not_isUnit (p : ℕ) [Fact p.Prime] : Fact ¬IsUnit (p : 𝓞_ℂ_[p]) :=
  ⟨PadicComplexHost.not_isUnit_p p⟩
attribute [local instance] tower fact_not_isUnit PadicComplexHost.isAdicComplete
abbrev PointCp (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [NumberField E] [StarRing (𝓞 E)] : Type 1 :=
  Point p (Valued.v : Valuation ℂ_[p] ℝ≥0) 𝓞_ℂ_[p] (𝓞 E)
def Pointwise : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [NumberField E] [StarRing (𝓞 E)] (P : PointCp p E)
    (Ψ : Finset (E →+* ℂ_[p])) (N j : ℕ) (F : Flags P Ψ N j), GradedComparison F
def ramifiedOrLevel (E : Type) [Field E] [NumberField E] (level : ℕ) : Finset ℕ :=
  (2 * (NumberField.discr E).natAbs * level).primeFactors
def badPrimes (E : Type) [Field E] [NumberField E] (level : ℕ) (B : ℝ) : Finset ℕ :=
  (Finset.range (⌊B⌋₊ + 1)).filter Nat.Prime ∪ ramifiedOrLevel E level
instance factPrime {E : Type} [Field E] [NumberField E] {level : ℕ} {B : ℝ}
    (p : badPrimes E level B) : Fact (p : ℕ).Prime :=
  ⟨(Finset.mem_union.1 p.2).elim (fun h => (Finset.mem_filter.1 h).2) Nat.prime_of_mem_primeFactors⟩
def SumOverBadPrimes : Prop :=
  ∃ K : ℝ, ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] [StarRing (𝓞 E)]
    (level : ℕ) (B : ℝ), 1 ≤ level → 2 ≤ B → ((ramifiedOrLevel E level).card : ℝ) ≤ B →
    ∀ (I : Type) [Fintype I] (N j : ℕ) (lam : I → Fin N → ℝ)
      (P : ∀ p : badPrimes E level B, PointCp p E)
      (Ψ : ∀ p : badPrimes E level B, Finset (E →+* ℂ_[p])) (e : ∀ p, Ψ p ≃ I)
      (F : ∀ p, Flags (P p) (Ψ p) N j),
      let lhs := ∑ p : badPrimes E level B, |phiDiff_vp (F p) fun τ => lam (e p τ)|
      let size := ∑ τ, ∑ i, |lam τ i|
      let first := (3 * Real.log B + 1) * size +
        Real.log (NumberField.rootDiscr E) * ∑ τ, |∑ i : Fin N with i.val < j, lam τ i|
      let second := (3 * Real.log B + 1 + Real.log (NumberField.rootDiscr E)) * size
      lhs ≤ first ∧ first ≤ K * Real.log (B * NumberField.rootDiscr E) * size ∧ first ≤ second ∧
        (3 ≤ B → second ≤ 4 * Real.log (B * NumberField.rootDiscr E) * size)
end PadicComplex
def Statement : Prop := Pointwise ∧ SumOverBadPrimes
end GlobalTheory.IndefiniteRowSideFullHecke.GradedDifferentComparison


