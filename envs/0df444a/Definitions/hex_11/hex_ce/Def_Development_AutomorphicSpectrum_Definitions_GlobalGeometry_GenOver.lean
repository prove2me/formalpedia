-- Prove2me | Definitions.hex_11.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenOver
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenOver
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:50:17.783862+00:00
-- url     : https://prove2.me/theorems/11ce5522-f937-5cf0-8bae-d9059b7d714e
-- title:
--   Gen Over
-- statement:
--   Definitions and structural lemmas for Gen Over, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GenOver.lean

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_6e.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CountAsm
import Definitions.hex_87.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpolationModelInequalities
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_c9.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_QuotientIsHausdorff
import Definitions.hex_93.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_TheoremA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y MeasureTheory Topology Filter
open scoped ContDiff ENNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Deg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω]
def delG (D : ℕ) {N : ℕ} (x : Fin (N + 1) → Ω) : ℕ :=
  Module.finrank (IntermediateField.adjoin K (Set.range
    (ReciprocityTheory.ChartRestriction.G.T0.sImg (D := D) (0 : Fin (N + 1)) (fun k : Fin N => x k.succ / x 0))))
    (ReciprocityTheory.ChartRestriction.G.T0.OmS Ω D N)
variable {K}
def GenOver (σ : K →+* ℂ) {I : Type} (t : I → ℂ) : Prop :=
  ∀ Q : MvPolynomial I K, Q ≠ 0 → MvPolynomial.eval₂ σ t Q ≠ 0
def OnCone (σ : K →+* ℂ) {N : ℕ} (x : Fin (N + 1) → Ω) (v : Fin (N + 1) → ℂ) : Prop :=
  ∀ (Q : MvPolynomial (Fin (N + 1)) K) (d : ℕ), Q.IsHomogeneous d → MvPolynomial.aeval x Q = 0 →
    MvPolynomial.eval₂ σ v Q = 0
def IsAtPt {N : ℕ} (x : Fin (N + 1) → Ω) (P : Ω →+* ℂ) (v : Fin (N + 1) → ℂ) : Prop :=
  v 0 ≠ 0 ∧ ∀ j, v j = P (x j / x 0) * v 0
def FnTie (σ : K →+* ℂ) (X : Data E r) {N : ℕ} (x : Fin (N + 1) → Ω) (w : Fin (N + 1) → Frame X.Ψ r → ℂ) : Prop :=
  x 0 ≠ 0 ∧ IntermediateField.adjoin K (Set.range fun j => x j / x 0) = ⊤ ∧
  (∀ y ∈ X.dom, (∃ j, w j y ≠ 0) ∧ OnCone σ x fun j => w j y) ∧
  ∀ P : Ω →+* ℂ, P.comp (algebraMap K Ω) = σ →
    (∃ y ∈ X.dom, IsAtPt x P fun j => w j y) ∧
    ∀ y ∈ X.dom, ∀ y' ∈ X.dom, (IsAtPt x P fun j => w j y) → (IsAtPt x P fun j => w j y') →
      ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, y' = lact γ (rmul y b)
end GlobalTheory.CompanionTheory.Ar.Deg


