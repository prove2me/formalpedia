-- Prove2me | solution 1 for GlobalTheory.AscFin.Cond.of_mul_grpOff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:22:17.856478+00:00
-- url     : https://prove2.me/submissions/3789006e-dc27-467c-95f6-e64ef498173e

import Mathlib
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_db.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OfMulTrivialAtPlacesSubset
import Theorems.hex_71.hex_2f.Thm_GlobalTheory_AscFin_CondCut_idOff_sub
import Theorems.hex_fc.hex_4c.Thm_GlobalTheory_AscFin_CondCut_idAt_sup
import Theorems.hex_9b.hex_5a.Thm_GlobalTheory_AscFin_CondCut_mt_mul_of_grpOff
import Theorems.hex_71.hex_49.Thm_GlobalTheory_AscFin_CondCut_mul_mem_idAt
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b7.hex_a1.Thm_GlobalTheory_FinPlLoc_mem_congGrp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory.AscFin.CondCut
namespace GlobalTheory.AscFin.Cond
theorem _root_.solution : ∀ {D : D7} {V₀ W W₀ : HSp D} {ρ σ : ℕ} (dW : HypDec W W₀ σ) (p : Pieces V₀ W W₀ ρ σ) (x : Mx D W.rank ρ) (y : Mx D V₀.rank σ) (ψ : AddChar (AF D.host.F) ℂ) (P Q : GlobalTheory.FinPl.Pl D → Prop) (g₁ g₂ : GA D W), (∀ v, Q v → P v) → g₁ ∈ grpAt W Q → g₂ ∈ grpOff W Q → g₁ * g₂ = g₂ * g₁ → Cond dW p x y ψ P (g₁ * g₂) → Cond dW p x y ψ Q g₁ := by
  intro D V₀ W W₀ ρ σ dW p x y ψ P Q g₁ g₂ hQP _hg₁ hg₂ _hcomm H
  have hg₂i : g₂⁻¹ ∈ grpOff W Q := inv_mem hg₂
  have emt : ∀ {k : ℕ} (M : Matrix (Fin W.rank) (Fin k) (AE D)),
      mt W (g₁ * g₂)⁻¹ ⬝ M = mt W g₂⁻¹ ⬝ (mt W g₁⁻¹ ⬝ M) := by
    intro k M
    rw [_root_.mul_inv_rev]
    exact Matrix.mul_assoc _ _ _
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨u, a, ha, hoff⟩ := H.pt
    refine ⟨u, a, ha, fun i j => ?_⟩
    have h1 := idOff_sub hQP (hoff i j)
    have h2 : ((mt W g₂⁻¹ - 1) ⬝ (mt W g₁⁻¹ ⬝ (x ⬝ u.1.1))) i j ∈ idOff D Q := by
      rw [Matrix.mul_apply]
      exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (by
        rw [Matrix.sub_apply]; exact (GlobalTheory.FinPlLoc.mem_congGrp _ _).1 hg₂i i l)
    have e : mt W g₁⁻¹ ⬝ (x ⬝ u.1.1) - x - a =
        (mt W (g₁ * g₂)⁻¹ ⬝ (x ⬝ u.1.1) - x - a) - (mt W g₂⁻¹ - 1) ⬝ (mt W g₁⁻¹ ⬝ (x ⬝ u.1.1)) := by
      rw [emt, Matrix.sub_mul, Matrix.one_mul]; abel
    rw [e, Matrix.sub_apply]
    exact sub_mem h1 h2
  · intro N hN hlow hA
    refine H.shift N (fun i j => idAt_sup hQP (hN i j)) hlow ?_
    rw [emt, mt_mul_of_grpOff hg₂i _ (mul_mem_idAt _ _ (mul_mem_idAt _ _ hN))]
    exact hA
  · intro ξ hξ ξ' hξQ he
    refine H.iso ξ hξ ξ' (fun i j => idAt_sup hQP (hξQ i j)) ?_
    have hinc : ∀ i j, (dW.incX V₀ ξ) i j ∈ idAt D Q := mul_mem_idAt _ _ hξQ
    show mt W g₁ ⬝ mt W g₂ ⬝ dW.incX V₀ ξ = _
    rw [Matrix.mul_assoc, mt_mul_of_grpOff hg₂ _ hinc]
    exact he
end GlobalTheory.AscFin.Cond
