-- Prove2me | Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T13:43:09.61234+00:00
-- url     : https://prove2.me/theorems/3b910fe8-e859-5e10-8217-ecc6af2a54fb
-- title:
--   Theta ZJets Three
-- statement:
--   Definitions and structural lemmas for Theta ZJets Three, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ThetaZJetsThree.lean

import Mathlib
import Definitions.hex_42.hex_c6.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementH
import Definitions.hex_75.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementJ
import Definitions.hex_fa.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementE
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_dc.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Theorems.hex_03.hex_b8.Thm_Formalism_ELL_jetsTwo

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
open Formalism.L2.Th1.H (cmL CmOK matH IsSelfDual Th alphaQ)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.Th1.E (IntCurve Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
namespace GlobalTheory.ThLoc
def LatAt (a₀ : ℕ) (b₀ c₀ : ℤ) (dK : ℕ) (ha : 0 < a₀) (hdK : 0 < dK) (lam : ℂ) (hlam : lam ≠ 0) {n : Type} [Fintype n]
    [DecidableEq n] (h : Matrix n n ℂ) (Λ : AddSubgroup (n → ℂ)) (θ : (n → ℂ) → ℂ) (p : ℕ) [Fact p.Prime]
    (ι : ℂ ≃+* ℂ_[p]) : Prop :=
  CmOK a₀ b₀ c₀ dK ∧ IsSelfDual (matH h) Λ ∧ (∀ x ∈ Λ, Formalism.L2.Th1.F.cmTheta b₀ dK • x ∈ Λ) ∧
    θ ∈ Th (matH h) (alphaQ (Real.sqrt dK / 2) (matH h)) Λ ∧ LocNorm a₀ b₀ dK ha hdK lam hlam h Λ θ p ι
def ThetaZJetsThree : Prop :=
  ∀ (d : ℕ) (L : PeriodPair), d % 8 = 7 → d % 3 = 2 → Formalism.L2.Th1.CM.HasCMBy d L →
  ∀ (ι : ℂ ≃+* ℂ_[3]) (W : WeierstrassCurve ℂ_[3]), Unif 3 L ι W → IntCurve W →
  ∀ ω₀ : ℂ, ω₀ ∈ L.lattice → Formalism.L2.Th1.CM.omegaK d * (ω₀ / 2) ∉ L.lattice →
    (starRingEnd ℂ) (Formalism.L2.Th1.CM.omegaK d) * (ω₀ / 2) ∉ L.lattice →
  ∀ (n : Type) [Fintype n] (κ : Type) [Fintype κ] (r : κ → ℂ_[3]) (s : κ → n → ℂ) (N : ℕ),
    (∀ k, ‖r k‖ ≤ 1) → 0 < N → ¬ 3 ∣ N → (∀ k i, (N : ℂ) * s k i ∈ L.lattice) →
    JetsIntegral (Formalism.L2.Th1.Top.thetaZ 3 L ι ω₀ r s)
structure Inputs : Prop where

  jInt : Formalism.L2.Th1.CM.JInvariantIntegrality

  modelTwo : Formalism.L2.Th1.Top.GoodModelTwo

  jetsOdd : Formalism.L2.Th1.GD.IntOpLoc

  jetsTwo : Formalism.L2.Th1.GD.IntOpTwoLoc

  jetsThree : ThetaZJetsThree

  shape : Formalism.L2.Th1.GD.EmbSep → Formalism.L2.Th1.GD.ShapeEigenLoc

  algT : Formalism.L2.KerInert.AlgTAll

  lamExt : Formalism.L2.KerInert.LamExt
namespace LatAt
variable {a₀ : ℕ} {b₀ c₀ : ℤ} {dK : ℕ} {ha : 0 < a₀} {hdK : 0 < dK} {lam : ℂ} {hlam : lam ≠ 0} {n : Type} [Fintype n]
  [DecidableEq n] {h : Matrix n n ℂ} {Λ : AddSubgroup (n → ℂ)} {θ : (n → ℂ) → ℂ} {p : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]}
end LatAt
example : CmOK 1 1 2 7 := ⟨by norm_num, by decide, by norm_num, by norm_num⟩
example : CmOK 1 1 6 23 ∧ 23 % 8 = 7 ∧ 23 % 3 = 2 := ⟨⟨by norm_num, by decide, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
end GlobalTheory.ThLoc


