-- Prove2me | Definitions.hex_62.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpRootCut
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpRootCut
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:19:51.8794+00:00
-- url     : https://prove2.me/theorems/6285fe0e-00f1-5698-879b-16fe9e2f21d8
-- title:
--   Amp Root Cut
-- statement:
--   Definitions and structural lemmas for Amp Root Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/AmpRootCut.lean

import Definitions.hex_84.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpUnif
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Formalism.MainNotions.S.Pv.LemmaJ
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
def RootJac : Prop :=
  ∀ (k r : ℕ) (L : LocBessel k r) (p : Point ℂ (r + 1)) (g₀ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (μ₀ : Measure (Mt k r)), IsPtRepO L p g₀ → 0 < Gf k r L.z L.z' g₀ →
    μ₀ {x | Matrix.of x ∉ Rset k r g₀} = 0 →
    μ₀.map (rootCoords k r L.z' p) = ENNReal.ofReal ((‖L.c‖ / (2 * Real.pi)) ^ (rootPat p).card) • volume →
    IsRootMeas L p g₀ (μ₀.map (fun x => fun i j => (g₀ * Matrix.of x * g₀⁻¹) i j))
def RootHaar : Prop :=
  ∀ (k r : ℕ) (L : LocBessel k r) (p : Point ℂ (r + 1)) (g₀ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (μ₀ : Measure (Mt k r)), L.c ≠ 0 → IsPtRepO L p g₀ → 0 < Gf k r L.z L.z' g₀ →
    μ₀ {x | Matrix.of x ∉ Rset k r g₀} = 0 →
    μ₀.map (rootCoords k r L.z' p) = ENNReal.ofReal ((‖L.c‖ / (2 * Real.pi)) ^ (rootPat p).card) • volume →
    IsHaarOn (RStab k r g₀) (μ₀.map (fun x => fun i j => (g₀ * Matrix.of x * g₀⁻¹) i j))
def OrbQuotEx : Prop :=
  ∀ (k r : ℕ) (L : LocBessel k r) (p : Point ℂ (r + 1)) (g₀ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (μR : Measure (Mt k r)), IsPtRepO L p g₀ → 0 < Gf k r L.z L.z' g₀ → IsHaarOn (RStab k r g₀) μR →
    ∃ ν : Measure (PairSp k r), IsOrbQuot L g₀ μR ν
def RelAtPt : Prop :=
  ∀ (k r : ℕ) (L : LocBessel k r) (p : Point ℂ (r + 1)) (g₀ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ),
    star L.c = L.c → IsPtRepO L p g₀ → 0 < Gf k r L.z L.z' g₀ → IsRelStab L g₀
def CellRep : Prop :=
  ∀ (D : D7) (W : LocW D.R.k D.R.rS) (γ : MatKR D.R.k D.R.rS) (p : Point ℂ (D.R.rS + 1)) (θ' : ℝ)
    (νR : Measure (Mt D.R.k D.R.rS)), inWb D.R.k D.R.rS W.z → inWb D.R.k D.R.rS W.z' →
    0 < Tz D.R.k D.R.rS W.z → 0 < Tz D.R.k D.R.rS W.z' → RelPt D W.z W.z' γ p → RMeas D W γ θ' νR →
    ∃ n ∈ Nset D.R.k D.R.rS, ∃ n' ∈ Nset D.R.k D.R.rS, ∃ g₀ : MatKR D.R.k D.R.rS,
      γ = n * g₀ * n' ∧ g₀ ∈ UH (Hpk D.R.k D.R.rS) ∧ ZhatO D.R.k D.R.rS W.z W.z' g₀ = ptMat p ∧
      0 < Gf D.R.k D.R.rS W.z W.z' g₀ ∧ Formalism.FourierDecayAlt.C2.IsMonomial (Formalism.QuantumDeterminants.Zhat D.R.k D.R.rS W.z W.z' g₀) ∧
      ∃ μ₀ : Measure (Mt D.R.k D.R.rS),
        μ₀ {x | Matrix.of x ∉ Rset D.R.k D.R.rS g₀} = 0 ∧
        μ₀.map (rootCoords D.R.k D.R.rS W.z' p) =
          ENNReal.ofReal ((2 * D.host.ka / gg D / (2 * Real.pi)) ^ (rootPat p).card) • volume ∧
        IsQuotMeas W.μG (ENNReal.ofReal θ' • μ₀.map (fun x => fun i j => (n'⁻¹ * Matrix.of x * n') i j)) νR
def AmpTransport : Prop :=
  ∀ (D : D7) (τ : D.what₂.Tau) (w w' : D.what₂.Word) (θ : ℝ) (W : LocW D.R.k D.R.rS), GoodW D τ w w' θ W →
    ∀ (lam' : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (A : LocS W), GoodS D lam' A → 0 < Tr D w → 0 < Tr D w' →
    ∀ (n n' g₀ : MatKR D.R.k D.R.rS), n ∈ Nset D.R.k D.R.rS → n' ∈ Nset D.R.k D.R.rS → g₀ ∈ UH (Hpk D.R.k D.R.rS) →
    ∀ (θ' : ℝ), 0 < θ' → ∀ (μ₀ νR : Measure (Mt D.R.k D.R.rS)),
      μ₀ {x | Matrix.of x ∉ Rset D.R.k D.R.rS g₀} = 0 →
      IsQuotMeas W.μG (ENNReal.ofReal θ' • μ₀.map (fun x => fun i j => (n'⁻¹ * Matrix.of x * n') i j)) νR →
      IsQuotMeas W.μG μ₀ (ENNReal.ofReal θ' • νR.map (fun x => fun i j => (n' * Matrix.of x) i j)) ∧
      ENNReal.ofReal (hsNormSq (A.J νR (n * g₀ * n'))) =
        ENNReal.ofReal (θ' ^ (-(2 : ℤ))) *
          ENNReal.ofReal (hsNormSq (A.J (ENNReal.ofReal θ' • νR.map (fun x => fun i j => (n' * Matrix.of x) i j)) g₀))
end Formalism.MainNotions.S.Pv.LemmaJ


