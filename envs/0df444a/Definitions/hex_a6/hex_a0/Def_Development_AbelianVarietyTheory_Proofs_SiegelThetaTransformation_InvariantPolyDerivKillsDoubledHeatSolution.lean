-- Prove2me | Definitions.hex_a6.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InvariantPolyDerivKillsDoubledHeatSolution
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InvariantPolyDerivKillsDoubledHeatSolution
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:26:22.304184+00:00
-- url     : https://prove2.me/theorems/a6a0f0a8-3ed8-5fd6-a977-db5617a36b6e
-- title:
--   Invariant Poly Deriv Kills Doubled Heat Solution
-- statement:
--   Definitions and structural lemmas for Invariant Poly Deriv Kills Doubled Heat Solution, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/InvariantPolyDerivKillsDoubledHeatSolution.lean

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InvariantPolynomialEqAevalPairingsStatement
import Definitions.hex_38.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivPairingEqZeroOfIsHeatStatement
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero


set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
namespace GlobalTheory.SW.InvKill
noncomputable section
section General
open MvPolynomial
variable {ι σ W : Type} [Fintype σ] [DecidableEq σ] [NormedAddCommGroup W] [NormedSpace ℂ W]
def lin (d : σ → ℂ) : MvPolynomial σ ℂ := ∑ v, C (d v) * X v
abbrev crdDir (σ : Type) [DecidableEq σ] : σ → σ → ℂ := fun v => Pi.single v 1
end General
section Letters
open MvPolynomial
variable {T J : Type} [Fintype T] [Fintype J] {n r g p q : ℕ}
abbrev Ell (T : Type) (n r : ℕ) : Type := T × Bool × Fin n × Fin r
def act (c : T → Bool → Matrix (Fin n) (Fin n) ℂ) : (Ell T n r → ℂ) →L[ℂ] (Ell T n r → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y v => ∑ l, c v.1 v.2.1 v.2.2.1 l * y (v.1, v.2.1, l, v.2.2.2)
      map_add' := fun x y => by funext v; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by funext v; simp [Finset.mul_sum, mul_left_comm] }
def uc (u : T → Matrix (Fin n) (Fin n) ℂ) (t : T) (b : Bool) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k l => if b then u t k l else conj (u t k l)
def gauss (c : T → ℂ) (M : T → Matrix (Fin r) (Fin r) ℂ) (x : Ell T n r → ℂ) : ℂ :=
  ∏ τ, c τ * cexp (Real.pi * ∑ k, (fun a => x (τ, true, k, a)) ⬝ᵥ M τ *ᵥ
    fun a => x (τ, false, k, a))
def lift (idx : Fin g ≃ T × Fin r) (N : T → Bool → Fin r → Fin r → ℂ) :
    (Fin n → Fin g → ℂ) →L[ℂ] (Ell T n r → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z v => ∑ a, N v.1 v.2.1 v.2.2.2 a * z v.2.2.1 (idx.symm (v.1, a))
      map_add' := fun x y => by funext v; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by funext v; simp [Finset.mul_sum, mul_left_comm] }
end Letters
section Core
open MvPolynomial
variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] {n r g p q : ℕ}
end Core
section Doubled
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} (X : Data E r)
  (idx : Fin g ≃ X.Ψ × Fin r) (x₁ x₂ : Frame X.Ψ r)
def ellM (τ : X.Ψ) (b : Bool) : Matrix (Fin r) (Fin r) ℂ :=
  if b then (τ.1 X.κ0 / 2) • ((X.Gm.map τ.1)ᵀ * (aLin X x₁ x₂ τ)⁻¹)
  else (-(τ.1 X.κ0 / 2)) • (X.Gm.map τ.1 * (aAnti X x₁ x₂ τ)⁻¹)
def ellN (s : Bool) (τ : X.Ψ) (b : Bool) (c a : Fin r) : ℂ :=
  if ((a : ℕ) < X.p0 ↔ b = s) then ellM X x₁ x₂ τ b c a else 0
end Doubled
end
end GlobalTheory.SW.InvKill
namespace GlobalTheory.SW
open InvKill
end GlobalTheory.SW


