-- Prove2me | Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMatrixMetricMeans
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMatrixMetricMeans
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T15:54:07.180968+00:00
-- url     : https://prove2.me/theorems/70b7efe9-35eb-57a6-981e-a07c0e01c568
-- title:
--   Dual Matrix Metric Means
-- statement:
--   Definitions and structural lemmas for Dual Matrix Metric Means, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualMatrixMetricMeans.lean

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_a3.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_InfinitePlaceDepthSums
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_FreeLiftMetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix MatrixOrder ComplexOrder
open Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.PairingDivisionLocalBalance Formalism.HN GlobalTheory.IndefiniteRowSideFullHecke.InfinitePlaceDepthSums
noncomputable section
namespace GlobalTheory.Proof.DualMatrixMetricMeans
section Mat
open scoped Matrix.Norms.L2Operator
end Mat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
def SameMetric {a : ℕ} (X' XM : InfinitePlace K → Matrix (Fin a) (Fin a) ℂ) : Prop :=
  ∀ v, (X' v)⁻¹ = (dualFrame XM v)⁻¹
def dualMat {n a : ℕ} (vm : (Fin n → K) →ₗ[K] Module.Dual K (Fin a → K)) : Matrix (Fin a) (Fin n) K :=
  LinearMap.toMatrix (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin a)).dualBasis vm
def LinTie (O : FunData K Df) (XM : InfinitePlace K → Matrix (Fin O.n) (Fin O.n) ℂ)
    (vm : (Fin (Df.nV Bs.μ0) → K) →ₗ[K] Module.Dual K (Fin O.n → K)) : Prop :=
  SameMetric O.X' XM ∧ O.vmu Bs.μ0 = dualMat vm
def NumTie (O : FunData K Df) (E : Type) [Field E] [NumberField E]
    (S0 : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E))))
    (e : HeightOneSpectrum (𝓞 (maximalRealSubfield E)) → ℕ) (C b : ℝ) : Prop :=
  O.f = numF E ∧ O.m = Fintype.card Bs.J ∧
    ∃ φ : O.Sq → HeightOneSpectrum (𝓞 (maximalRealSubfield E)),
      Set.BijOn φ O.S0 S0 ∧ ∀ q ∈ O.S0, O.qq q = Ideal.absNorm (φ q).asIdeal ∧ e (φ q) = O.ee C b q
open Classical in

def recordOf (Df : DefSide Bs) {a : ℕ} (XM : InfinitePlace K → Matrix (Fin a) (Fin a) ℂ)
    (vm : (Fin (Df.nV Bs.μ0) → K) →ₗ[K] Module.Dual K (Fin a → K)) (E : Type) [Field E] [NumberField E]
    (S0 : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E)))) (v₀ : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (k t g₁ g₂ p p' : ℕ) : FunData K Df where
  n := a
  X' := dualFrame XM
  M := ⊥
  vmu := Function.update (fun _ => 0) Bs.μ0 (dualMat vm)
  Tf := ∅
  dF := 0
  m := Fintype.card Bs.J
  rq := fun _ _ => 1
  dl := 0
  Sd := ∅
  Se := ∅
  N0 := 0
  zA := 0
  zA' := 0
  zT := 0
  zTd := 0
  gT := 0
  ch := fun _ => true
  dd := 0
  hd := 0
  yy := 0
  Sq := HeightOneSpectrum (𝓞 (maximalRealSubfield E))
  S0 := S0
  sv0 := v₀
  cc := 0
  qq := fun v => Ideal.absNorm v.asIdeal
  f := numF E
  k := k
  tt := t
  cl := 0
  g1 := g₁
  g2 := g₂
  pd := p
  pd' := p'
  dE := discr E
  Bw := 0
example : IsCMField (CyclotomicField 3 ℚ) := IsCyclotomicExtension.Rat.isCMField (S := {3}) _ ⟨3, rfl, by norm_num⟩
end GlobalTheory.Proof.DualMatrixMetricMeans


