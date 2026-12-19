-- Prove2me | Definitions.hex_33.hex_82.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_PairCases
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_PairCases
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:52:57.867824+00:00
-- url     : https://prove2.me/theorems/33822d00-633e-5647-871e-54423b145fa8
-- title:
--   Pair Cases
-- statement:
--   Definitions and structural lemmas for Pair Cases, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/PairCases.lean

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_e4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvOneSubBound
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_a3.hex_e0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairCases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.ConvolutionTheory.R2
open UpperTheory.ConvolutionTheory.RankTwoDescent GroundTheory.Global
namespace UpperTheory.ConvolutionTheory.RankTwoDescent.MultiplicativeMajorants
def Maj (f : PowerSeries ℂ) (A : ℝ) : Prop := ∀ k, ‖PowerSeries.coeff k f‖ ≤ A ^ k
def Gs (x : ℂ) : PowerSeries ℂ := PowerSeries.mk fun k => x ^ k
variable {E : Type} [Field E] [NumberField E]
noncomputable def Qs (a b a' b' c : ℂˣ) : PowerSeries ℂ :=
  (1 - PowerSeries.C ((a * a' * c : ℂˣ) : ℂ) * PowerSeries.X) *
    (1 - PowerSeries.C ((a * b' * c : ℂˣ) : ℂ) * PowerSeries.X) *
    (1 - PowerSeries.C ((b * a' * c : ℂˣ) : ℂ) * PowerSeries.X) *
    (1 - PowerSeries.C ((b * b' * c : ℂˣ) : ℂ) * PowerSeries.X)
noncomputable def Qi (a b c : ℂˣ) : PowerSeries ℂ :=
  (1 - PowerSeries.C ((a * c : ℂˣ) : ℂ) * PowerSeries.X) *
    (1 - PowerSeries.C ((b * c : ℂˣ) : ℂ) * PowerSeries.X) * (1 - PowerSeries.X ^ 2)
variable [IsTotallyComplex E]
def Den (P : CuspSub E 2) (χ : HChar ℚ) (v : H.P ℚ) (Q : PowerSeries ℂ) : Prop :=
  (∃ (w w' : H.P E) (α β α' β' : ℂˣ), w ≠ w' ∧ w.under (𝓞 ℚ) = v ∧ w'.under (𝓞 ℚ) = v ∧
    (CG.mk P).HasSat w {α, β} ∧ (CG.mk P).HasSat w' {α', β'} ∧ Q = Qs α β α' β' (χ.val v)) ∨
  (∃ (w : H.P E) (α β : ℂˣ), w.under (𝓞 ℚ) = v ∧ normV w = normV v ^ 2 ∧
    (CG.mk P).HasSat w {α, β} ∧ Q = Qi α β (χ.val v))
end UpperTheory.ConvolutionTheory.RankTwoDescent.MultiplicativeMajorants


