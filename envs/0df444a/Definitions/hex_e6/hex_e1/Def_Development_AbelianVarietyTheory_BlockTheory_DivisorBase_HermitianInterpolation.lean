-- Prove2me | Definitions.hex_e6.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianInterpolation
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianInterpolation
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:58:47.423545+00:00
-- url     : https://prove2.me/theorems/e6e197bb-25ff-4e19-8ae4-ef6b9c42fddf
-- title:
--   Hermitian Interpolation
-- statement:
--   Definitions and structural lemmas for Hermitian Interpolation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/HermitianInterpolation.lean

import Mathlib
import Definitions.hex_bd.hex_dd.Def_ReciprocityTheory_AnalyticForms_MaIntEmpty
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame
open scoped ComplexOrder ContDiff
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation
structure IsCutoff (χ : ℝ → ℝ) : Prop where

  smooth : ContDiffOn ℝ ∞ χ (Ici 0)

  mem : ∀ y, 0 ≤ y → χ y ∈ Icc (0 : ℝ) 1

  eq_one : ∀ y ∈ Icc (0 : ℝ) 2, χ y = 1

  eq_zero : ∀ y, 3 ≤ y → χ y = 0

  smooth_sqrt : ContDiffOn ℝ ∞ (fun y => √(χ y)) (Ici 0)
variable {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
def cutWeight (χ : ℝ → ℝ) (κ R : ℝ) (r : (ι → ℂ) → ℝ) (z : ι → ℂ) : ℝ :=
  χ (Real.log (r z) / Real.log R) / (1 + (r z / R) ^ κ)
def interp (H₀ H : (ι → ℂ) → Matrix n n ℂ) (s : (ι → ℂ) → ℝ) (z : ι → ℂ) : Matrix n n ℂ :=
  ((1 - s z : ℝ) : ℂ) • H₀ z + ((s z : ℝ) : ℂ) • H z
def IsWeight (χ : ℝ → ℝ) (κ : ℝ) (r s : (ι → ℂ) → ℝ) : Prop :=
  (∃ c ∈ Icc (0 : ℝ) 1, s = fun _ => c) ∨
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ R : ℝ, 2 ≤ R ∧ s = fun z => t * cutWeight χ κ R r z
def PowComparable (U : Set (ι → ℂ)) (r : (ι → ℂ) → ℝ) (C : ℝ)
    (H₀ H : (ι → ℂ) → Matrix n n ℂ) : Prop :=
  ∀ z ∈ U, ∀ v : n → ℂ,
    r z ^ (-C) * (form (H₀ z) v v).re ≤ (form (H z) v v).re ∧
      (form (H z) v v).re ≤ r z ^ C * (form (H₀ z) v v).re
def gradForm (r : (ι → ℂ) → ℝ) (z ξ η : ι → ℂ) : ℂ :=
  kappa * (del (fun x => (r x : ℂ)) z ξ * dbar (fun x => (r x : ℂ)) z η)
def IsBlockDiag {σ : Type} (blk : n → σ) (U : Set (ι → ℂ)) (H : (ι → ℂ) → Matrix n n ℂ) : Prop :=
  ∀ z ∈ U, ∀ a b, blk a ≠ blk b → H z a b = 0
structure IsData (Cμ C₀ C₂ C₃ CP : ℝ) (U : Set (ι → ℂ)) (H₀ H : (ι → ℂ) → Matrix n n ℂ)
    (r : (ι → ℂ) → ℝ) (G : (ι → ℂ) → Matrix ι ι ℂ) : Prop where

  pos₀ : IsPosFrame U H₀

  pos : IsPosFrame U H

  smooth_r : ContDiffOn ℝ ∞ r U

  exp_le : ∀ z ∈ U, Real.exp 1 ≤ r z

  smooth_G : ∀ k l, ContDiffOn ℝ ∞ (fun x => G x k l) U

  posSemidef_G : ∀ z ∈ U, (G z).PosSemidef

  comparable : PowComparable U r Cμ H₀ H

  conn_le : OneFormBound U H₀ G (fun z ξ => conn H z ξ - conn H₀ z ξ) C₂

  curv_le : TwoFormBound U H G (curv H) C₃

  curv₀_le : TwoFormBound U H₀ G (curv H₀) C₀

  grad_le : ∀ z ∈ U, FormLe (fun ξ η => gradForm r z ξ η / ((r z : ℂ) ^ 2))
    fun ξ η => CP * formOf (G z) ξ η

  ddc_log_le : ∀ z ∈ U, FormAbsLe (ddc (fun x => Real.log (r x)) z) CP (formOf (G z))
def Conclusion (Cμ κ : ℝ) (χ : ℝ → ℝ) (C : ℝ) (U : Set (ι → ℂ)) (H₀ H : (ι → ℂ) → Matrix n n ℂ)
    (r : (ι → ℂ) → ℝ) (G : (ι → ℂ) → Matrix ι ι ℂ) : Prop :=

  (∀ s, IsWeight χ κ r s →
    IsPosFrame U (interp H₀ H s) ∧
    TwoFormBound U (interp H₀ H s) G (curv (interp H₀ H s)) C ∧
    PowComparable U r Cμ H₀ (interp H₀ H s) ∧
    ∀ (σ : Type) (blk : n → σ), IsBlockDiag blk U H₀ → IsBlockDiag blk U H →
      IsBlockDiag blk U (interp H₀ H s)) ∧

  (∀ t ∈ Icc (0 : ℝ) 1, ∀ R : ℝ, 2 ≤ R →
    (∀ z ∈ U, R ^ 3 ≤ r z → interp H₀ H (fun x => t * cutWeight χ κ R r x) z = H₀ z) ∧
    ∀ V : Set (ι → ℂ), U ⊆ V → IsPosFrame V H₀ →
      (∀ z ∈ V \ U, Tendsto r (𝓝[U] z) atTop) →
      IsPosFrame V fun z => open Classical in
        if z ∈ U then interp H₀ H (fun x => t * cutWeight χ κ R r x) z else H₀ z) ∧

  ∀ K : Set (ι → ℂ), IsCompact K → K ⊆ U → ∀ (k : ℕ) (a b : n),
    TendstoUniformlyOn
      (fun (R : ℝ) z => iteratedFDeriv ℝ k (fun x => interp H₀ H (cutWeight χ κ R r) x a b) z)
      (iteratedFDeriv ℝ k fun x => H x a b) atTop K
def InterpCurvBound : Prop :=
  ∀ (Cμ C₀ C₂ C₃ CP κ : ℝ) (χ : ℝ → ℝ), 2 * Cμ + 2 < κ → IsCutoff χ →
    ∃ C : ℝ, ∀ (ι n : Type) [Fintype ι] [Fintype n] [DecidableEq n] (U : Set (ι → ℂ))
      (H₀ H : (ι → ℂ) → Matrix n n ℂ) (r : (ι → ℂ) → ℝ) (G : (ι → ℂ) → Matrix ι ι ℂ),
      IsData Cμ C₀ C₂ C₃ CP U H₀ H r G → Conclusion Cμ κ χ C U H₀ H r G
end GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation


