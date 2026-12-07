-- Prove2me | Definitions.hex_6b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmR
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmR
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:22:53.06657+00:00
-- url     : https://prove2.me/theorems/6b2e5d2e-dd51-54ae-9284-0c73b5f48082
-- title:
--   Om R
-- statement:
--   Definitions and structural lemmas for Om R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OmR.lean

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
noncomputable section
namespace GlobalTheory.CompanionTheory.CenTheta
variable {K : Type} [Field K] [NumberField K]
def omW {c : HeckeCharacter K} {v : Pl} : LM c v → (Qv v)ˣ → ℂ
  | LM.sp w₁ w₂ _ => fun a => ((cAt c v w₁ a * cAt c v w₂ a : ℂˣ) : ℂ)
  | LM.ns w _ η _ => fun a => (((GL2LocalData.resF (F := Qv v) (localChar c w) * η) a : ℂˣ) : ℂ)
def om0 {c : HeckeCharacter K} {v : Pl} : LM c v → (Qv v)ˣ → ℂ
  | LM.sp w₁ _ _ => fun a => ((cAt c v w₁ a * cAt c v w₁ a : ℂˣ) : ℂ)
  | LM.ns w _ η _ => fun a => (((GL2LocalData.resF (F := Qv v) (localChar c w) * η) a : ℂˣ) : ℂ)
def omR (n : ℤ) (t : ℝ) (a : ℝˣ) : ℂ :=
  chC n (Complex.I * t) (Units.mk0 ((|(a : ℝ)| : ℝ) : ℂ)
      (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr a.ne_zero))) * sgR a *
    (if 0 < (a : ℝ) then 1 else (-1 : ℂ) ^ n)
def uW {c : HeckeCharacter K} (n : ℤ) (t : ℝ) (M : ∀ v : Pl, LM c v) (z : Jd) : ℂ :=
  omR n t (RationalIdeles.realPart z) * ∏ᶠ v, omW (M v) (Ad3.R.lc v z)
def u0 {c : HeckeCharacter K} (n : ℤ) (t : ℝ) (M : ∀ v : Pl, LM c v) (z : Jd) : ℂ :=
  omR n t (RationalIdeles.realPart z) * ∏ᶠ v, om0 (M v) (Ad3.R.lc v z)
end GlobalTheory.CompanionTheory.CenTheta


