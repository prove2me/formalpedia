-- Prove2me | Definitions.hex_27.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSeventh
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSeventh
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:12:24.388026+00:00
-- url     : https://prove2.me/theorems/27511d6c-a635-52c6-b7e0-308acf6aa0b8
-- title:
--   Flag Cover Arithmetic Seventh
-- statement:
--   Definitions and structural lemmas for Flag Cover Arithmetic Seventh, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverArithmeticSeventh.lean

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Theorems.hex_2d.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_PB_ValRing_isValueAt_add
import Theorems.hex_c9.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_PB_ValRing_isValueAt_zero_self
import Theorems.hex_97.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_add_2f0a77fa72a1
import Theorems.hex_ec.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_intCast_7d5de349ae80
import Theorems.hex_b3.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_mul_d91c22cfe178
import Theorems.hex_02.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_pow_d9d354672a82
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
section Root
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
end Root
section Fields
end Fields
section Forms
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
abbrev ev (f : MRing ι) (w : (Σ k, ι k) → ℂ) : ℂ := eval w (map (Int.castRingHom ℂ) f)
def fr (g h : MRing ι) (w : (Σ k, ι k) → ℂ) : ℂ := ev g w / ev h w
end Forms
section Values
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {x : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
theorem isValueAt_finset_sum {α : Type} (s : Finset α) (f : α → Ω) (g : α → ℂ)
    (h : ∀ a ∈ s, IsValueAt x (f a) z (g a)) : IsValueAt x (∑ a ∈ s, f a) z (∑ a ∈ s, g a) := by
  induction s using Finset.induction_on with
  | empty => simpa using ValRing.isValueAt_zero_self x z
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isValueAt_add (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
def PolyVal (x : (Σ k, ι k) → Ω) (z : (Σ k, ι k) → ℂ) (P : Polynomial Ω) (Q : Polynomial ℂ) : Prop :=
  ∀ e, IsValueAt x (P.coeff e) z (Q.coeff e)
theorem PolyVal.derivative {P : Polynomial Ω} {Q : Polynomial ℂ} (h : PolyVal x z P Q) :
    PolyVal x z (Polynomial.derivative P) (Polynomial.derivative Q) := fun e => by
  rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]
  refine isValueAt_mul (h (e + 1)) ?_
  simpa using isValueAt_intCast x z ((e : ℤ) + 1)
theorem PolyVal.eval {P : Polynomial Ω} {Q : Polynomial ℂ} (h : PolyVal x z P Q) {t : Ω} {τ : ℂ}
    (ht : IsValueAt x t z τ) : IsValueAt x (P.eval t) z (Q.eval τ) := by
  have h1 : P.natDegree < P.natDegree + Q.natDegree + 1 := by omega
  have h2 : Q.natDegree < P.natDegree + Q.natDegree + 1 := by omega
  rw [Polynomial.eval_eq_sum_range' h1, Polynomial.eval_eq_sum_range' h2]
  exact isValueAt_finset_sum _ _ _ fun e _ => isValueAt_mul (h e) (isValueAt_pow ht e)
end Values
section Core
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Ω : Type} [Field Ω]
  {κ : K → K'} {v : (Σ k, ι k) → (Σ k, ι' k)}
def IsRep (y : (Σ k, ι k) → Ω) (P : Polynomial Ω) (n : ℕ) (d : ℕ → K → ℕ) (g h : ℕ → MRing ι) : Prop :=
  P.natDegree < n ∧ ∀ e, IsMultiHomog (g e) (d e) ∧ IsMultiHomog (h e) (d e) ∧ aeval y (h e) ≠ 0 ∧
    aeval y (g e) = P.coeff e * aeval y (h e)
def valPoly (n : ℕ) (g h : ℕ → MRing ι) (w : (Σ k, ι k) → ℂ) : Polynomial ℂ :=
  ∑ e ∈ Finset.range n, Polynomial.C (fr (g e) (h e) w) * Polynomial.X ^ e
end Core
section General
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Ω : Type} [Field Ω]
  {κ : K → K'} {v : (Σ k, ι k) → (Σ k, ι' k)}
end General
end GlobalTheory.CompanionTheory.Ar.PB.BaseEtale


