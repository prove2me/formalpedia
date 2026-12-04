-- Prove2me | solution 1 for Formalism.IndefR.Mi.s_entry_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:19:10.574488+00:00
-- url     : https://prove2.me/submissions/df4c2464-762c-41b9-851b-54e484bfbf1e

import Definitions.hex_e6.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_Continuous
import Definitions.hex_c6.hex_47.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NormInfLeOfEntries
import Theorems.hex_18.hex_6d.Thm_Formalism_IndefR_Mi_rect_entry_mul_le
import Theorems.hex_79.hex_4f.Thm_Formalism_IndefR_Mi_entry_le_sum
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_c9.hex_ff.Thm_Formalism_IndefR_Mi_mt_of_embRel
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Eqv MeasureTheory
  IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Mi
set_option synthInstance.maxHeartbeats 400000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {D : D7}
variable {A T : HSp D} {ι : A.V →ₗ[D.host.E] T.V} {s : GA D A →* GA D T}
set_option maxHeartbeats 2000000
namespace Formalism.IndefR.Mi
theorem _root_.solution (θ : InfFam D) (hι : HSpace.IsIsomEmb A T ι) (hemb : IsEmbHom ι s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : GA D A) (τ : D.what₂.Tau) (b : ℝ), 0 ≤ b →
      (∀ k l, ‖θ τ (infPart D (mt A h k l))‖ ≤ b) → ∀ i j, ‖θ τ (infPart D (mt T (s h) i j))‖ ≤ C * (b + 1) := by
  set F := (frameMat T A ι).map (incA D)
  set P := (embP' A T ι).map (incA D)
  set Q := (1 : Matrix (Fin T.rank) (Fin T.rank) (AE D)) - (frameMat T A ι * embP' A T ι).map (incA D)
  let φ : D.what₂.Tau → AE D →+* ℂ := fun τ => (θ τ).comp (infPart D)
  let bF : D.what₂.Tau → ℝ := fun τ => ∑ i, ∑ k, ‖φ τ (F i k)‖
  let bP : D.what₂.Tau → ℝ := fun τ => ∑ k, ∑ j, ‖φ τ (P k j)‖
  let cQ : D.what₂.Tau → ℝ := fun τ => ∑ i, ∑ j, ‖φ τ (Q i j)‖
  have hbF0 : ∀ τ, 0 ≤ bF τ := fun τ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hbP0 : ∀ τ, 0 ≤ bP τ := fun τ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcQ0 : ∀ τ, 0 ≤ cQ τ := fun τ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  let C : ℝ := ∑ τ, ((A.rank : ℝ) * ((A.rank : ℝ) * bF τ) * bP τ + cQ τ)
  have hterm0 : ∀ τ, 0 ≤ (A.rank : ℝ) * ((A.rank : ℝ) * bF τ) * bP τ + cQ τ := fun τ => by
    have := hbF0 τ; have := hbP0 τ; have := hcQ0 τ; positivity
  have hCτ : ∀ τ, (A.rank : ℝ) * ((A.rank : ℝ) * bF τ) * bP τ + cQ τ ≤ C := fun τ =>
    Finset.single_le_sum (fun τ' _ => hterm0 τ') (Finset.mem_univ τ)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun τ _ => hterm0 τ
  refine ⟨C, hC0, fun h τ b hb hh i j => ?_⟩
  rw [mt_of_embRel hι (hemb h)]
  have hFe : ∀ i k, ‖φ τ (F i k)‖ ≤ bF τ := fun i k =>
    entry_le_sum (fun i k => ‖φ τ (F i k)‖) (fun _ _ => norm_nonneg _) i k
  have hPe : ∀ k j, ‖φ τ (P k j)‖ ≤ bP τ := fun k j =>
    entry_le_sum (fun k j => ‖φ τ (P k j)‖) (fun _ _ => norm_nonneg _) k j
  have hQe : ‖φ τ (Q i j)‖ ≤ cQ τ := entry_le_sum (fun i j => ‖φ τ (Q i j)‖) (fun _ _ => norm_nonneg _) i j
  have hFM : ∀ i l, ‖φ τ ((F * mt A h) i l)‖ ≤ A.rank * (bF τ * b) := fun i l =>
    rect_entry_mul_le (φ τ) F (mt A h) i l hFe hh
  have hFMP : ‖φ τ ((F * mt A h * P) i j)‖ ≤ A.rank * ((A.rank * (bF τ * b)) * bP τ) :=
    rect_entry_mul_le (φ τ) (F * mt A h) P i j hFM hPe
  have hsum : ‖φ τ ((F * mt A h * P + Q) i j)‖ ≤ A.rank * ((A.rank * (bF τ * b)) * bP τ) + cQ τ := by
    rw [Matrix.add_apply, map_add]
    exact (norm_add_le _ _).trans (add_le_add hFMP hQe)
  show ‖φ τ ((F * mt A h * P + Q) i j)‖ ≤ C * (b + 1)
  refine hsum.trans ?_
  have h1 := hCτ τ
  have hA0 : (0 : ℝ) ≤ A.rank := Nat.cast_nonneg _
  set X : ℝ := (A.rank : ℝ) * ((A.rank : ℝ) * bF τ) * bP τ with hXd
  have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg hA0 (mul_nonneg hA0 (hbF0 τ))) (hbP0 τ)
  have e : (A.rank : ℝ) * ((A.rank : ℝ) * (bF τ * b) * bP τ) + cQ τ = X * b + cQ τ := by rw [hXd]; ring
  rw [e]
  have hX : X ≤ C := le_trans (le_add_of_nonneg_right (hcQ0 τ)) h1
  have hY : cQ τ ≤ C := le_trans (le_add_of_nonneg_left hX0) h1
  nlinarith [mul_le_mul_of_nonneg_right hX hb]
end Formalism.IndefR.Mi
