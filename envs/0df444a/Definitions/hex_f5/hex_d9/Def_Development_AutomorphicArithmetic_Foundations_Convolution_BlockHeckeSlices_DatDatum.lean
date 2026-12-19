-- Prove2me | Definitions.hex_f5.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatDatum
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatDatum
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:47:17.540271+00:00
-- url     : https://prove2.me/theorems/f5d9c4c0-966f-5660-8433-4fbcf0ac25dd
-- title:
--   Dat Datum
-- statement:
--   Definitions and structural lemmas for Dat Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/DatDatum.lean

import Mathlib
import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_7b.hex_11.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_DecayTraceClassAlt
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum PositivityTheory.Rg.Fx UpperTheory.ConvolutionTheory.C
namespace UpperTheory.ConvolutionTheory.BW
structure Rep {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ} (μ : Measure (normOneGL E n))
    (v : LL μ) (φ : Sm E n) : Prop where
  umg : Umg φ
  cen : ∀ t g, φ.1 (zt E n t * g) = φ.1 g
  ae : (v : RightCosetSpace (rationalGLOne E n) → ℂ) =ᵐ[quotientMeasure (rationalGLOne E n) μ]
    fun y => φ.1 ((Quotient.out y : normOneGL E n) : GA E n)
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]
def RepOps : Prop := ∀ (n : ℕ) (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure], 0 < n → ∀ (v : LL μ) (φ : Sm E n), Rep μ v φ →
  (∀ ψ, Rep μ v ψ → φ = ψ) ∧ (∀ (v' : LL μ) ψ (c : ℂ), Rep μ v' ψ → Rep μ (c • v + v') (c • φ + ψ)) ∧
  (Cusp φ.1 → v ∈ cuspidalL2 μ) ∧
  ∀ (w : Pl E) (i : Fin n), (∀ k ∈ GlobalTheory.LFun.KGL w n, rw n w k φ = φ) → Rep μ (Tsph μ w i v) (hk n w (i + 1) φ)
def AmpRep : Prop := ∀ (n : ℕ) (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure] (𝔞 : Amp μ), 0 < n →
  ∃ (ρ : Typ E n) (N : ℕ) (L : LL μ →ₗ[ℂ] Sm E n),
    (∀ v, Rep μ (𝔞.A v) (L v) ∧ Killed ρ.ρ (L v).1 ∧ Sph 𝔞.S (L v)) ∧
    (∀ u : UpperTheory.V.Cm.UC E n, ∃ B : ℝ, ∀ v g, ‖(UpperTheory.V.Cm.uC E n u (L v)).1 g‖ ≤ B * ‖v‖ * AutomorphicForm.height g ^ N) ∧
    ∀ x v, Rep μ (𝔞.Z x v) (zop (MvPolynomial.X x) (L v))
def DatDatum : Prop := ∀ (S : Set (Pl E)) (n : ℕ) (d : Dat S n), 2 ≤ d.len → ∃ b : Datum E n, (∃ Λ t, b.Pt S Λ t) ∧
  ∀ F : KF (Ix E n) (UpperTheory.ConvolutionTheory.Pl E × Fin n), (∀ x ∈ F.vars, x.1 ∉ S) → Kills S F b → d.Kills F
def BandRep : Prop := ∀ (n : ℕ) (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure] (𝔞 : Amp μ) (η : ℝ), 0 < n → 0 < η →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ χ : ℝ → ℝ, Continuous χ → (∀ x ≤ η / 2, χ x = 0) → ∀ (u : LL μ) (φ : Sm E n),
    Rep μ (fcalc χ 𝔞.A u) φ → Band C φ
end UpperTheory.ConvolutionTheory.BW


