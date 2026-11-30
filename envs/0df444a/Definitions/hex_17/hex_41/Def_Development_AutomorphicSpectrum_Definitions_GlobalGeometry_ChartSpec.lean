-- Prove2me | Definitions.hex_17.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ChartSpec
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ChartSpec
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:51:25.212974+00:00
-- url     : https://prove2.me/theorems/17416fff-2e47-5f2c-b104-d4e03044d51f
-- title:
--   Chart Spec
-- statement:
--   Definitions and structural lemmas for Chart Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ChartSpec.lean

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_6e.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CountAsm
import Definitions.hex_87.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpolationModelInequalities
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_c9.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_QuotientIsHausdorff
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
def sq2 (X : Data E r) {N : ℕ} (la : Wt X.Ψ r) (w : Fin N → Frame X.Ψ r → ℂ) (x : Frame X.Ψ r) : ℝ :=
  ∑ k, X.pnorm la (w k) x ^ 2
def IndepOn (X : Data E r) {m : ℕ} (f : Fin m → Frame X.Ψ r → ℂ) : Prop :=
  ∀ a : Fin m → ℂ, (∀ x ∈ X.dom, ∑ q, a q * f q x = 0) → a = 0
def dimSS (X : Data E r) (la : Wt X.Ψ r) : ℕ := Module.finrank ℂ (spanDom X (X.SS la))
def volSS (X : Data E r) (la : Wt X.Ψ r) : ℝ :=
  Filter.limsup (fun n : ℕ => ((nd X).factorial : ℝ) * (dimSS X (n • la) : ℝ) / (n : ℝ) ^ nd X) atTop
def rootPair (X : Data E r) (v : X.Ψ → Fin r → ℝ) (e : Ent X) : ℝ :=
  if (e.2.1.2 : ℕ) < X.p0 ∧ X.p0 ≤ (e.2.1.1 : ℕ) then v e.1 e.2.1.1 - v e.1 e.2.1.2
  else v e.1 e.2.1.2 - v e.1 e.2.1.1
def vdeg (X : Data E r) (v : X.Ψ → Fin r → ℝ) : ℝ := ∏ e : Ent X, rootPair X v e
def wtR (X : Data E r) (la : Wt X.Ψ r) : X.Ψ → Fin r → ℝ := fun τ a => (la τ a : ℝ)
open Classical in

def covol (X : Data E r) : ℝ≥0∞ :=
  if h : ∃ FF, IsFundSet X (x0F X) FF then muF X (x0F X) h.choose else 0
def ivol (X : Data E r) (v : X.Ψ → Fin r → ℝ) : ℝ :=
  ((nd X).factorial : ℝ) / Real.pi ^ nd X * (covol X).toReal * vdeg X v
def ChartSpec (X : Data E r) (e : X.dom → OpenPartialHomeomorph (Yq X) (V (nd X))) : Prop :=
  ∀ i : X.dom, q X i ∈ (e i).source ∧ e i (q X i) = 0 ∧
    ∀ z ∈ (e i).target, ∃ h : cpt X i.1 z ∈ X.dom, (e i).symm z = q X ⟨_, h⟩
def frE (X : Data E r) (e : X.dom → OpenPartialHomeomorph (Yq X) (V (nd X))) (i : X.dom) (y : Yq X) : Frame X.Ψ r :=
  cpt X i.1 (e i y)
open Classical in

def tgE (X : Data E r) (e : X.dom → OpenPartialHomeomorph (Yq X) (V (nd X))) (i j : X.dom) (y : Yq X) :
    GL (Fin r) E :=
  if h : ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, frE X e i y = lact γ (rmul (frE X e j y) b) then h.choose else 1
open Classical in

def tbE (X : Data E r) (e : X.dom → OpenPartialHomeomorph (Yq X) (V (nd X))) (i j : X.dom) (y : Yq X) :
    Frame X.Ψ r :=
  if h : ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, frE X e i y = lact γ (rmul (frE X e j y) b)
  then h.choose_spec.2.choose else 0
def gE (X : Data E r) (e : X.dom → OpenPartialHomeomorph (Yq X) (V (nd X))) (la : Wt X.Ψ r) (i j : X.dom)
    (y : Yq X) : ℂ :=
  X.χ la (tgE X e i j y) * bchar la (tbE X e i j y)
def phE (X : Data E r) (e : X.dom → OpenPartialHomeomorph (Yq X) (V (nd X))) (la : Wt X.Ψ r) (i : X.dom)
    (y : Yq X) : ℝ :=
  phla X la (frE X e i y)
def FitsP (X : Data E r) [T2Space (Yq X)] [SecondCountableTopology (Yq X)]
    (A : WeightedAtlas (nd X) (Yq X) X.dom (Wt X.Ψ r)) : Prop :=
  Fits X A ∧ ∀ la i y, y ∈ (A.chart i).source → A.ph la i y = phla X la (cpt X i.1 (A.chart i y))
def hAux (X : Data E r) (L : Wt X.Ψ r) (m k : ℕ) (P b w0 : Frame X.Ψ r → ℂ) (s : Fin (nd X) → Frame X.Ψ r → ℂ)
    (ε β α : ℝ) (x : Frame X.Ψ r) : ℝ :=
  X.pnorm (m • L) P x ^ 2 * (X.pnorm (k • L) b x ^ 2) ^ ε * (X.pnorm L w0 x ^ 2) ^ β / sq2 X L s x ^ α
def MarginC (X : Data E r) (Xa : ArchInM X) : Prop :=
  ∃ bb m : ℝ, 4 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 < bb ∧ bb < m ∧
    ∀ x0, IsOrth X x0 → ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      m * leviRh X x0 z ξ ≤ leviO X x0 (phla X Xa.Fp) z ξ - leviDens X x0 z ξ -
        (nd X : ℝ) * leviO X x0 (phla X Xa.L) z ξ + (1 + Xa.c1 / Xa.a1) * leviO X x0 Xa.ps0 z ξ
end GlobalTheory.CompanionTheory.Ar.Deg


