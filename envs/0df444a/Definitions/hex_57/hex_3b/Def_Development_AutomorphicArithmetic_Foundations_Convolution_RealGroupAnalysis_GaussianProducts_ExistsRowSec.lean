-- Prove2me | Definitions.hex_57.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_ExistsRowSec
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_ExistsRowSec
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T00:41:51.658869+00:00
-- url     : https://prove2.me/theorems/573b3a0b-4bf9-531a-b4b7-4868a35d8479
-- title:
--   Exists Row Sec
-- statement:
--   Definitions and structural lemmas for Exists Row Sec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianProducts/ExistsRowSec.lean

import Definitions.hex_48.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_Smooth
import Definitions.hex_03.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousAdelicGL2OfContinuousEntries
import Definitions.hex_3c.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_ContinuousEntry
import Definitions.hex_91.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_IsotypicQuotients_NormWfLe
import Definitions.hex_bb.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneAddInvPowMulRpowLe
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_0c.hex_63.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sum
import Theorems.hex_57.hex_27.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_zero
import Theorems.hex_c1.hex_3f.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sum
import Theorems.hex_92.hex_a3.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_zero
import Theorems.hex_1f.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sum
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2
open scoped Classical ENNReal nonZeroDivisors
namespace UpperTheory.ConvolutionTheory.R2.G
section Base
variable {F : Type} [Field F] [NumberField F]
abbrev Rw (F : Type) [Field F] : Type := {r : Fin 2 → F // r ≠ 0}
abbrev FS2 (F : Type) [Field F] [NumberField F] : Set (Fin 2 → A F) := Set.univ.pi fun _ : Fin 2 => fundamentalSet F
def row (g : G1 F) : Fin 2 → A F := fun j => g 1 j
def pt (ξ : Fin 2 → F) : V4 F := ![0, 1, rt (ξ 0), rt (ξ 1)]
def chi (δ : F) (ξ : Fin 2 → F) (u : Fin 2 → A F) : ℂ := ψ (-(2 * (u 0 * rt (ξ 0) - rt δ * (u 1 * rt (ξ 1)))))
def av (u : G1 F → ℂ) (g : G1 F) : ℂ := ∫ b in fundamentalSet F, u (nU b * g) ∂(adeleMeasure F)
def abelian₂ (M : Meas F) (u : G1 F → ℂ) : ℝ≥0∞ :=
  _root_.UpperTheory.ConvolutionTheory.R2.M.J0 M fun g => ∫⁻ b in fundamentalSet F, ‖u (nU b * g)‖ₑ ∂(adeleMeasure F)
def NInv (u : G1 F → ℂ) : Prop := Measurable u ∧ ∀ (c : F) g, u (nU (rt c) * g) = u g
def wt4 (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (N : ℕ) (v : V4 F) : ℝ := ∏ i, GlobalTheory.CompanionTheory.EpConvB.adeleWeight L N (v i)
variable [IsTotallyReal F]
def qInf (δ : F) (v : V4 F) : ℝ := ∑ w, TR.pInf F (v 0 ^ 2 + v 1 ^ 2 + 2 * (v 2 ^ 2 - rt δ * v 3 ^ 2)) w
def FockFn (δ : F) : Submodule ℂ (V4 F → ℂ) :=
  Submodule.span ℂ {φ : V4 F → ℂ | ∃ p ∈ polyFn (F := F), ∃ g ∈ finiteSchwartzBruhatPi F (ι := Fin 4),
    φ = fun v => p v * gauss δ v * g (finPartPi v)}
def polyOn (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (ι : Type) : Subalgebra ℂ ((ι → A F) → ℂ) :=
  Algebra.adjoin ℂ {p | ∃ i w, p = fun v => ((TR.pInf F (v i) w : ℝ) : ℂ)}
def sz (r : Fin 2 → A F) : ℝ := ∑ i, ∑ w, |TR.pInf F (r i) w|
end Base
section Ext
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def nE (D : Dat F E) (u : Fin 2 → A F) : GL (Fin 2) (A E) := gl (nU (D.mkE (u 0) (u 1)))
def al (D : Dat F E) (ξ : Fin 2 → F) : (A E)ˣ :=
  if h : algebraMap F E (ξ 0) - algebraMap F E (ξ 1) * D.θ = 0 then 1 else IdeleGroup.diagonal E (Units.mk0 _ h)
structure Good (D : Dat F E) (Φ : GL (Fin 2) (A E) → ℂ) : Prop where
  left : ∀ γ h, Φ (ratGL E 2 γ * h) = Φ h
  int0 : ∀ h, IntegrableOn (fun u => Φ (nE D u * h)) (FS2 F) (adeleMeasurePi F)
  int1 : ∀ h, IntegrableOn (fun u => Φ (nE D u * h) * ψ (2 * u 0)) (FS2 F) (adeleMeasurePi F)
  zero : ∀ h, ∫ u in FS2 F, Φ (nE D u * h) ∂(adeleMeasurePi F) = 0
  sum : ∀ h, HasSum (fun ξ : Rw F => WE D Φ (aE (al D ξ.1) * h)) (Φ h)
variable [IsTotallyReal F] [IsTotallyComplex E] {D : Dat F E} (W : Weil D) (M : Meas F)
def ux (f : GL (Fin 2) (A F) → ℂ) (φ : S4 F) (h : GL (Fin 2) (A E)) (ξ : Fin 2 → F) (g : G1 F) : ℂ :=
  f (gl g * dM (nu F h)) * hat (W.Om g (W.L h φ)).1 (pt ξ)
def wx (f : GL (Fin 2) (A F) → ℂ) (φ : S4 F) (h : GL (Fin 2) (A E)) (ξ : Fin 2 → F) (g : G1 F) : ℂ :=
  (∫ b in fundamentalSet F, f (gl (nU b) * (gl g * dM (nu F h))) * ψ (rt (ξ 0 ^ 2 - D.δ * ξ 1 ^ 2) * b) ∂(adeleMeasure F)) *
    hat (W.Om g (W.L h φ)).1 (pt ξ)
def Wx (f : GL (Fin 2) (A F) → ℂ) (φ : S4 F) (h : GL (Fin 2) (A E)) (ξ : Fin 2 → F) : ℂ := M.I0 (wx W f φ h ξ)
end Ext
end UpperTheory.ConvolutionTheory.R2.G
end


