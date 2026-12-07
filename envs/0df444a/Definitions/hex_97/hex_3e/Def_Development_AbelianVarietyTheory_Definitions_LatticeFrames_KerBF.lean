-- Prove2me | Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T20:51:32.106436+00:00
-- url     : https://prove2.me/theorems/973e03dc-8195-52ac-ac42-0c2dccc89e0e
-- title:
--   Ker BF
-- statement:
--   Definitions and structural lemmas for Ker BF, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/KerBF.lean

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Theorems.hex_ba.hex_ed.Thm_GlobalTheory_BesselChar_mt_inv_mul
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_11.hex_08.Thm_GlobalTheory_BesselChar_mt_one
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_a9.hex_0a.Thm_GlobalTheory_MixModel_mt_inv_mul
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.mt_one


set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Unf
variable {D : D7}
def gramQ (W : HSp D) {ρ : ℕ} (x : Matrix (Fin W.rank) (Fin ρ) D.host.E) : Matrix (Fin ρ) (Fin ρ) D.host.E :=
  xᴴ ⬝ (W.gram ⬝ x)
def Orb (W : HSp D) {ρ : ℕ} (x₀ : Matrix (Fin W.rank) (Fin ρ) D.host.E) : Set (Matrix (Fin W.rank) (Fin ρ) D.host.E) :=
  {x | LinearIndependent D.host.E x.transpose ∧ gramQ W x = gramQ W x₀}
def Rgrp (W : HSp D) {ρ : ℕ} (x : Mx D W.rank ρ) : Subgroup (GA D W) where
  carrier := {r | ∃ u ∈ UX D ρ, mt W r ⬝ x = x ⬝ u.1}
  one_mem' := ⟨1, one_mem _, by rw [mt_one, Matrix.one_mul, Units.val_one, Matrix.mul_one]⟩
  mul_mem' := by
    rintro a b ⟨u, hu, ha⟩ ⟨v, hv, hb⟩
    exact ⟨u * v, mul_mem hu hv, by
      rw [mt_mul, Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Units.val_mul, Matrix.mul_assoc]⟩
  inv_mem' := by
    rintro a ⟨u, hu, ha⟩
    refine ⟨u⁻¹, inv_mem hu, ?_⟩
    have h : mt W a⁻¹ ⬝ (x ⬝ u.1) = x := by rw [← ha, ← Matrix.mul_assoc, mt_inv_mul, Matrix.one_mul]
    calc mt W a⁻¹ ⬝ x = mt W a⁻¹ ⬝ (x ⬝ u.1) ⬝ (u⁻¹).1 := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = x ⬝ (u⁻¹).1 := by rw [h]
section Source
variable (ψ : AddChar (AF D.host.F) ℂ) {V V₀ : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ) (W : HSp D)
def Nfix (j : Fin ρ) : Subgroup (GA D V) :=
  flagN d ⊓ ⨅ i : {i : Fin ρ // i ≤ j}, fixer V (d.jX.submatrix id fun _ : Fin 1 => i.1)
def term (v : VolM D W.rank ρ) (Ψ : WO V W → ℂ) (x : Matrix (Fin W.rank) (Fin ρ) D.host.E) : ℂ :=
  d.mixS W ψ v.μ v.𝓕 Ψ (rat x) 0
structure IsTh (x₀ : Matrix (Fin W.rank) (Fin ρ) D.host.E) (Th : GA D V → ℂ) : Prop where
  cont : Continuous fun n : flagN d => Th n.1
  left : ∀ γ ∈ GQ V, γ ∈ flagN d → ∀ n ∈ flagN d, Th (γ * n) = Th n
  cen : ∀ c, ∀ n ∈ flagN d, Th (d.nC c * n) = star (ψ (d.qS W c (rat x₀))) * Th n
  dep : ∀ (j : Fin ρ) (a : Fin ρ → D.host.E), a j = 1 → (∀ i, j < i → a i = 0) → gramQ W x₀ *ᵥ a = 0 →
    ∃ (v : GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.VA V) (u : GA D V) (c : ℂ),
      GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.form V (GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.vecX d (GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.ratVec a)) v = 0 ∧
      GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.IsTransv V (GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.vecX d (GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.ratVec a)) v u ∧ u ∈ Nfix d j ∧ c ≠ 1 ∧
      ∀ n ∈ flagN d, ∀ n' ∈ flagN d, Th (n * u * n') = c * Th (n * n')
def IsBase (x₀ : Matrix (Fin W.rank) (Fin ρ) D.host.E) : Prop :=
  LinearIndependent D.host.E x₀.transpose ∧
    ∀ u ∈ UX D ρ, adj u.1 ⬝ ((rat (gramQ W x₀) : Mx D ρ ρ) ⬝ u.1) = rat (gramQ W x₀)
def flFun (v : VolM D W.rank ρ) (Th : GA D V → ℂ) (x : Mx D W.rank ρ) (Ψ : WO V W → ℂ) (u : UX D ρ)
    (b : Mx D ρ V₀.rank) : ℂ :=
  Th (d.nB b * d.levi u.1) * d.mixS W ψ v.μ v.𝓕 Ψ (x ⬝ u.1.1) (x ⬝ b)
def fl (v : VolM D W.rank ρ) (vb : VolM D ρ V₀.rank) (vU : VolU D ρ) (Th : GA D V → ℂ) (x : Mx D W.rank ρ)
    (Ψ : WO V W → ℂ) : ℂ :=
  ∫ u, (∫ b in vb.𝓕, flFun ψ d W v Th x Ψ u b ∂vb.μ) ∂vU.ν
end Source
def kerBF {ψ : AddChar (AF D.host.F) ℂ} {ρ : ℕ} {B : BesLev D ρ} {J : JacLev D ρ} (s : StepBF ψ B J) (φ : GA D B.A → ℂ)
    (G : GA D J.W → ℂ) (Φ : WO B.V J.W → ℂ) (h : GA D J.W) : ℂ :=
  G h * ∫ h₀ in B.vA.𝓕, φ h₀ * flatBF s (s.om (embA B.d B.o h₀, h) Φ) 0 ∂B.vA.μ
end GlobalTheory.Unf
end


