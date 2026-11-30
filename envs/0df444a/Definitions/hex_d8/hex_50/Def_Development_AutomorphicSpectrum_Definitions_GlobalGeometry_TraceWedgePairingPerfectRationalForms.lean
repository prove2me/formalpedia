-- Prove2me | Definitions.hex_d8.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TraceWedgePairingPerfectRationalForms
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TraceWedgePairingPerfectRationalForms
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:49:09.809192+00:00
-- url     : https://prove2.me/theorems/d850067e-bdec-56d7-bc27-8ae0a4a92dbe
-- title:
--   Trace Wedge Pairing Perfect Rational Forms
-- statement:
--   Definitions and structural lemmas for Trace Wedge Pairing Perfect Rational Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/TraceWedgePairingPerfectRationalForms.lean

import Mathlib
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_56.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_NonvanishingNearMaximum
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_ba.hex_11.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_LambdaLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.abelian₂
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
def ball1 (r p : ℕ) (η : ℝ) : Set (Upq r p) :=
  {g | ∀ a b : Fin r, ‖((g : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) a b - (if a = b then 1 else 0)‖ ≤ η}
def ballVol (r p : ℕ) (η : ℝ) : ℝ≥0∞ := haarU r p (ball1 r p η)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
def uBall (X : Data E r) (η : ℝ) : Set (RealGrp X) := {g | ∀ τ, g τ ∈ ball1 r X.p0 η}
def VolLe (X : Data E r) (V : ℝ) : Prop :=
  quotInt X (fun _ => 1) ≤ ENNReal.ofReal (Real.exp V) * ballVol r X.p0 1 ^ fdeg E
def Thick (X : DataX E r) (ε : ℝ) (x : Frame X.Ψ r) : Prop :=
  ∀ v ∈ X.L', v ≠ 0 → ε ≤ ∑ τ, X.maj x τ (Data.emb τ.1 v)
def Transv (X : DataX E r) (la : Wt X.Ψ r) (M : ℝ) : Prop :=
  ∀ v ∈ X.L', herm X.Gm v v = 0 → ∀ b : E, cc b = b → IsIntegral ℤ b →
    ∃ γ ∈ X.Γ, X.χ la γ = 1 ∧
      ∀ τ : X.Ψ, (γ : Matrix (Fin r) (Fin r) E).map τ.1 = X.flowMat v τ ((M : ℂ) * τ.1 b)
def wtAbs {Ψ : Finset (E →+* ℂ)} (la : Wt Ψ r) : ℝ := ∑ τ, ∑ i, |(la τ i : ℝ)|
def shortB (f r d ε : ℝ) : ℝ := max 1 ((2 * f * r) ^ 4 * d ^ 2 / (4 * ε))
def injRad (f r d N ε : ℝ) : ℝ := Real.sqrt (ε / shortB f r d ε) / (8 * r ^ 2 * N)
def zNum (f r L d Om : ℝ) : ℝ := f * r + L + Real.log d + |Om|
def lamConst (C f r L d Om S : ℝ) : ℝ :=
  C * zNum f r L d Om ^ 2 * (1 + Real.log S) * S + C * (f * r * L) ^ 3
end GlobalTheory.CompanionTheory.Ar.abelian₂


