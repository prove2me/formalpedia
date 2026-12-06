-- Prove2me | Definitions.hex_7d.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RSplitCore2
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RSplitCore2
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:14:25.144568+00:00
-- url     : https://prove2.me/theorems/7d02a317-a4f7-5cb3-80aa-78726f52bb10
-- title:
--   RSplit Core2
-- statement:
--   Definitions and structural lemmas for RSplit Core2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RSplitCore2.lean

import Definitions.hex_cb.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_PowerBoundFastDecay
import Definitions.hex_98.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_DescentOfLocalGlobalInputs
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.L2.Host PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.F PositivityTheory.RgJS
namespace PositivityTheory.Rg.BcB.Desc
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def prg (D : Dom E n 0) (ψ : Sm E n) (u : ℝ → ℂ) (φ : Sm E n) : ℂ :=
  ∫ x, starRingEnd ℂ (ψ.1 x.1 * u (ldet x)) * φ.1 x.1 ∂D.ν
def Orth (D : Dom E n 0) (π : CuspSub E n) (φ : Sm E n) : Prop :=
  ∀ ψ ∈ π.V, ∀ u : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u → prg D ψ u φ = 0
def OrthCount : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ (D : Dom E n 0) (π : CuspSub E n),
  ThetaFix π → ∃ (ψ : ℕ → Sm E n) (u : ℕ → ℝ → ℂ), (∀ j, ψ j ∈ π.V ∧ Continuous (u j) ∧ HasCompactSupport (u j)) ∧
    ∀ φ : Sm E n, IsAutForm φ → (∀ j, prg D (ψ j) (u j) φ = 0) → Orth D π φ
def OrthAct : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ (D : Dom E n 0) (π : CuspSub E n),
  ThetaFix π → ∀ φ : Sm E n, IsAutForm φ → Orth D π φ → ∀ o, Orth D π (act o φ)
def NoPi : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ (D : Dom E n 0) (π : CuspSub E n),
  ThetaFix π → ∀ U : Submodule ℂ (Sm E n), IsStable U → (∀ φ ∈ U, IsAutForm φ ∧ Orth D π φ) →
    ∀ (z : ℂ), ∀ T : Sm E n →ₗ[ℂ] Sm E n, (∀ o, ∀ φ ∈ U, T (act o φ) = act o (T φ)) →
      (∀ φ ∈ U, ∃ ψ ∈ π.V, ∀ g, (T φ).1 g = ψ.1 g * Complex.exp (z * logAbs g.val.det)) → ∀ φ ∈ U, T φ = 0
def RNoPi : Prop := GlobalTheory.Published.JacquetShalikaRigidity → GlobalTheory.Published.CuspidalMultiplicityOne → NoPi
def TwTrEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ (D : Dom E n 0) (π : CuspSub E n),
  ThetaFix π → ∀ φ : H E n 0 → ℂ, IsTestH φ → FinOn D.μ π φ → ∃! t, IsTwTr D.μ π φ t
def AbsSplit : Prop := ForSys fun {W} q X _ A => ∀ (I : Set W), (Summable fun w : I => (q w : ℝ)⁻¹) → ∀ x₀ : X,
  (∀ w ∈ I, ∀ a, ‖A x₀ w a‖ ≤ 1) → ∀ (ι : Type) [Fintype ι] (y : ι → X),
    (∀ w, w ∉ I → ∀ k : ℕ, ∑ a, A x₀ w a ^ (k + 1) = ∑ j, ∑ b, A (y j) w b ^ (k + 1)) → ∃ j, y j = x₀
def RAbsSplit : Prop := EulerLog → Conv1 → Unb → AbsSplit
def InertThin : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
  Summable fun w : {w : HeightOneSpectrum (𝓞 E) // ¬ IsSplitAt w} => (Ideal.absNorm w.1.asIdeal : ℝ)⁻¹
def RSplitCore2 : Prop := AbsSplit → InertThin → DetOne → PrimeOff → RSplitCore
end PositivityTheory.Rg.BcB.Desc
end


