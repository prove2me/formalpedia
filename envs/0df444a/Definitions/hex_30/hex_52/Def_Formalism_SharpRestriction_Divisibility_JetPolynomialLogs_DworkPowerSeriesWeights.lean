-- Prove2me | Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
-- name    : Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T07:11:22.403647+00:00
-- url     : https://prove2.me/theorems/305292c9-1b9c-49dd-8d14-f876a452b2f6
-- title:
--   Dwork Power Series Weights
-- statement:
--   Definitions and structural lemmas for Dwork Power Series Weights, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/DworkPowerSeriesWeights.lean

import Mathlib
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_dc.hex_08.Def_Formalism_GaussJetBounds_ThmAGauss
import Definitions.hex_f9.hex_e9.Def_Formalism_GaussJetBounds_OneLetterGauss
import Definitions.hex_3d.hex_af.Def_Formalism_GaussJetBounds_GaussJetProofs_WeightsAddOverOrbitFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds
section Loc
variable (L : product_zeroth_first_parts.Loc)
end Loc
def TieB : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (d : ℕ) [NeZero d], 5 ≤ l → 2 ≤ d → Even d →
    ∀ be : MvPowerSeries (ZMod d) ℂ_[l], product_zeroth_first_parts.B1 l d be → product_zeroth_first_parts.B2 l d be → product_zeroth_first_parts.B3 l d be → product_zeroth_first_parts.B4 l d be →
      ∃ (K0 : Subfield ℂ_[l]) (ζ : ℂ_[l]), Unram l K0 ∧ IsPrimitiveRoot ζ (l ^ d - 1) ∧ BHyp l d K0 ζ be
def KernelFromExponentialTwist : Prop :=
  ∀ (L : product_zeroth_first_parts.Loc) (ep : ℂ_[L.l]) (be : MvPowerSeries (ZMod L.d) ℂ_[L.l]), ‖ep‖ = 1 → L.B0 ep be →
    ∃ (g : ZV L.d L.N0 L.N1 → MvPowerSeries (ZV L.d L.N0 L.N1) ℂ_[L.l])
      (U : MvPowerSeries (ZV L.d L.N0 L.N1) ℂ_[L.l]) (ε : ℂ_[L.l]),
      (∀ y, MvPowerSeries.constantCoeff (g y) = 0) ∧
      (∀ y, MvPowerSeries.subst g (entLog (K := ℂ_[L.l]) L.l y) = MvPowerSeries.X y) ∧
      Integral U ∧ (ε = 1 ∨ ε = -1) ∧
      MvPowerSeries.subst (fun v : ZV L.d L.N0 L.N1 =>
        MvPowerSeries.C ep * (MvPowerSeries.X v : MvPowerSeries (ZV L.d L.N0 L.N1) ℂ_[L.l])) L.Th =
        thetaZ g U ε be
def TieFrame : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (d N0 N1 : ℕ) [NeZero d] (nu : ZMod d → YoungDiagram)
    (hp : ∀ s (c : Fin ((nu s).rowLen 0)), (nu s).colLen c ≤ N0)
    (Th : MvPowerSeries (ZMod d × Fin N0 × Fin N1) ℂ_[l]) (ep : ℂ_[l]) (B : ℝ), ‖ep‖ = 1 →
    (∀ (I : ∀ s (c : Fin ((nu s).rowLen 0)), Fin ((nu s).colLen c) → Fin N1)
      (n : (ZMod d × Fin N0 × Fin N0) →₀ ℕ),
      ‖MvPolynomial.coeff n (frameJet (fun s => (nu s).rowLen 0) (fun s c => (nu s).colLen c) hp I
        (MvPowerSeries.subst (fun v : ZMod d × Fin N0 × Fin N1 =>
          MvPowerSeries.C ep * (MvPowerSeries.X v : MvPowerSeries (ZMod d × Fin N0 × Fin N1) ℂ_[l])) Th))‖ ≤
        (l : ℝ) ^ (-B)) →
    product_zeroth_first_parts.KvalGe N0 N1 l nu Th B
def KernelFromTwistOneLetter : Prop :=
  ∀ (L : product_zeroth_first_parts.Loc1) (ep0 : ℂ_[L.l]) (be : MvPowerSeries (ZMod 2) ℂ_[L.l]), ‖ep0‖ = 1 → product_zeroth_first_parts.B3 L.l 2 be → L.B0 ep0 be →
    ∃ (g : Fin L.N0 × Fin L.N1 → MvPowerSeries (Fin L.N0 × Fin L.N1) ℂ_[L.l])
      (U : MvPowerSeries (Fin L.N0 × Fin L.N1) ℂ_[L.l]) (sgn ep : ℂ_[L.l]), ‖ep‖ = 1 ∧
      (∀ y, MvPowerSeries.constantCoeff (g y) = 0) ∧
      (∀ y, MvPowerSeries.subst g (oneLog (K := ℂ_[L.l]) L.l y) = MvPowerSeries.X y) ∧
      Integral U ∧ (sgn = 1 ∨ sgn = -1) ∧
      MvPowerSeries.subst (fun v : ZMod 1 × Fin L.N0 × Fin L.N1 =>
        MvPowerSeries.C ep0 * (MvPowerSeries.X v.2 : MvPowerSeries (Fin L.N0 × Fin L.N1) ℂ_[L.l])) L.Th =
        thetaOne g U sgn ep be
def TieFrameOne : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (N0 N1 : ℕ) (nu : YoungDiagram)
    (hp : ∀ c : Fin (nu.rowLen 0), nu.colLen c ≤ N0)
    (Th : MvPowerSeries (ZMod 1 × Fin N0 × Fin N1) ℂ_[l]) (ep0 : ℂ_[l]) (B : ℝ), ‖ep0‖ = 1 →
    (∀ (I : ∀ c : Fin (nu.rowLen 0), Fin (nu.colLen c) → Fin N1) (n : (Fin N0 × Fin N0) →₀ ℕ),
      ‖MvPolynomial.coeff n (frameJetOne (fun c : Fin (nu.rowLen 0) => nu.colLen c) hp I
        (MvPowerSeries.subst (fun v : ZMod 1 × Fin N0 × Fin N1 =>
          MvPowerSeries.C ep0 * (MvPowerSeries.X v.2 : MvPowerSeries (Fin N0 × Fin N1) ℂ_[l])) Th))‖ ≤
        (l : ℝ) ^ (-B)) →
    product_zeroth_first_parts.KvalGe N0 N1 l (fun _ : ZMod 1 => nu) Th B
end Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights


