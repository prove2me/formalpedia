-- Prove2me | Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:36:22.174975+00:00
-- url     : https://prove2.me/theorems/e98847fa-3861-5d04-b5d3-990148186eb8
-- title:
--   Exists Is Chart
-- statement:
--   Definitions and structural lemmas for Exists Is Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsIsChart.lean

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Theorems.hex_e9.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_cst_add
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit
variable {n a g : ℕ} {Λ : Type} [AddCommGroup Λ]
def tauAt (ha : a ≤ n) (T0 : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ) (B : Fin a → Matrix (Fin g) (Fin g) ℤ)
    (w : Fin n → ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  T0 (expCover a w) + ∑ j, (w (Fin.castLE ha j) / (2 * Real.pi * Complex.I)) • (B j).map (fun x : ℤ => (x : ℂ))
structure IsChart (L : Flat.LogPeriods n a g Λ) (bas : Module.Basis (Fin g ⊕ Fin g) ℤ Λ)
    (A T0 : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ) (B : Fin a → Matrix (Fin g) (Fin g) ℤ) (c ρ : ℝ) : Prop where
  form : ∀ i j, L.E (bas (.inl i)) (bas (.inl j)) = 0 ∧ L.E (bas (.inr i)) (bas (.inr j)) = 0 ∧
    L.E (bas (.inl i)) (bas (.inr j)) = if i = j then -1 else 0
  A_cont : ContinuousOn A (Metric.ball 0 1)
  A_det : (A 0).det ≠ 0
  T_cont : ContinuousOn T0 (Metric.ball 0 1)
  B_psd : ∀ j, ((B j).map (fun x : ℤ => (x : ℝ))).PosSemidef
  c_pos : 0 < c
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ 1
  im_lower : ∀ z ∈ Metric.ball (0 : Fin n → ℂ) ρ, ∀ l : Fin a → ℂ,
    (∀ j, Complex.exp (l j) = z (Fin.castLE L.a_le j)) →
    ((T0 z + ∑ j, (l j / (2 * Real.pi * Complex.I)) • (B j).map (fun x : ℤ => (x : ℂ))).map
      Complex.im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef
  sym : ∀ w ∈ logCover L.a_le, (tauAt L.a_le T0 B w)ᵀ = tauAt L.a_le T0 B w
  im_pos : ∀ w ∈ logCover L.a_le, ((tauAt L.a_le T0 B w).map Complex.im).PosDef
  per : ∀ w ∈ logCover L.a_le, ∀ x, L.P w x =
    (A (expCover a w))ᵀ *ᵥ (cst (uCo bas x) + tauAt L.a_le T0 B w *ᵥ cst (vCo bas x))
def chartS (bas : Module.Basis (Fin g ⊕ Fin g) ℤ Λ) (A T0 : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ) (x : Λ)
    (z : Fin n → ℂ) : Fin g → ℂ :=
  (A z)ᵀ *ᵥ (cst (uCo bas x) + T0 z *ᵥ cst (vCo bas x))
def chartW (bas : Module.Basis (Fin g ⊕ Fin g) ℤ Λ) (B : Fin a → Matrix (Fin g) (Fin g) ℤ) : Submodule ℤ Λ :=
  LinearMap.ker ((∑ j, B j).mulVecLin ∘ₗ vCo bas)
def chartPer (bas : Module.Basis (Fin g ⊕ Fin g) ℤ Λ) (A T0 : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ)
    (B : Fin a → Matrix (Fin g) (Fin g) ℤ) : chartW bas B →+ (Fin g → ℂ) :=
  AddMonoidHom.mk' (fun x => chartS bas A T0 (x : Λ) 0) (fun x y => by
    simp only [chartS, Submodule.coe_add, map_add, cst_add, mulVec_add]
    abel_nf)
def IsKerProj (S : Matrix (Fin g) (Fin g) ℤ) (Pr : Matrix (Fin g) (Fin g) ℝ) : Prop :=
  Pr * Pr = Pr ∧ Prᵀ = Pr ∧ ∀ v : Fin g → ℝ, S.map (fun x : ℤ => (x : ℝ)) *ᵥ v = 0 ↔ Pr *ᵥ v = v
def compInv (Pr Y : Matrix (Fin g) (Fin g) ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  Pr * (Pr * Y * Pr + (1 - Pr))⁻¹ * Pr
def chartQ (Pr : Matrix (Fin g) (Fin g) ℝ) (A T0 : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ) (z : Fin n → ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (A z)⁻¹ * (compInv Pr ((T0 z).map Complex.im)).map (fun x : ℝ => (x : ℂ)) * ((A z)ᴴ)⁻¹
end GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit


