-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.kills_indep
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:09:02.072932+00:00
-- url     : https://prove2.me/submissions/3668a084-bdeb-4cab-8007-0fa973b00e36

import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
import Definitions.hex_89.hex_fb.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LocalFieldT2Space
import Theorems.hex_7f.hex_c7.Thm_PositivityTheory_ThKEnd_Cusp_colL_apply
import Theorems.hex_1f.hex_c5.Thm_PositivityTheory_ThKEnd_Cusp_colL_colL
import Theorems.hex_bb.hex_d6.Thm_PositivityTheory_ThKEnd_Cusp_colL_cont
import Theorems.hex_f5.hex_1a.Thm_PositivityTheory_ThKEnd_Cusp_dead
import Theorems.hex_bf.hex_a5.Thm_PositivityTheory_ThKEnd_Cusp_exists_ne_one
import Theorems.hex_9c.hex_a4.Thm_PositivityTheory_ThKEnd_Cusp_exists_rows
import Theorems.hex_7b.hex_f2.Thm_PositivityTheory_ThKEnd_Cusp_intM_compact
import Theorems.hex_d3.hex_df.Thm_PositivityTheory_ThKEnd_Cusp_intM_open
import Theorems.hex_94.hex_db.Thm_PositivityTheory_ThKEnd_Cusp_killsM
import Theorems.hex_f9.hex_3f.Thm_PositivityTheory_ThKEnd_Cusp_loc_neBot
import Theorems.hex_56.hex_b8.Thm_PositivityTheory_ThKEnd_Cusp_sb_sq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace PositivityTheory.ThKEnd.Cusp
open Filter Topology GlobalTheory.WeilM Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
variable {ψ : AddChar k ℂ} {i₀ i₁ i₂ : Fin d} {ξ : kˣ →* ℂˣ} {l : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] ℂ}
theorem deadM {U : Set (Matrix (Fin n) (Fin d) k)} (hU : Kills l U) (Y₀ : Matrix (Fin n) (Fin d) k)
    (A B : Matrix (Fin n) (Fin d) k → Matrix (Fin n) (Fin d) k →ₗ[k] Matrix (Fin n) (Fin d) k)
    (hA : ∀ v, ContinuousAt (fun p : Matrix (Fin n) (Fin d) k × Matrix (Fin n) (Fin d) k => A p.1 p.2) (Y₀, v))
    (hB : ∀ v, ContinuousAt (fun p : Matrix (Fin n) (Fin d) k × Matrix (Fin n) (Fin d) k => B p.1 p.2) (Y₀, v))
    (hA0 : ∀ v, A Y₀ (A Y₀ v) = 0) (hB0 : ∀ v, B Y₀ (B Y₀ v) = 0) (hAB : ∀ v, A Y₀ (B Y₀ v) = B Y₀ (A Y₀ v))
    (h : ∀ᶠ Y in 𝓝 Y₀, Y ∉ U → ((∀ v, A Y (A Y v) = 0) ∧ (∀ v, B Y (B Y v) = 0) ∧ Y + B Y Y + A Y (Y + B Y Y) = Y ∧
      ∃ c : ℂ, c ≠ 1 ∧ ∀ φ ∈ SB (Matrix (Fin n) (Fin d) k), l (fun y => φ (y + B Y y + A Y (y + B Y y))) = c * l φ)) :
    ∃ Ω ∈ 𝓝 Y₀, Kills l Ω := by
  haveI := loc_neBot k
  exact dead (V := Matrix (Fin n) (Fin d) k) (k := k) (Λ₀ := intM k n d) (intM_open (k := k) (n := n) (d := d))
    (intM_compact (k := k) (n := n) (d := d)) l hU Y₀ A B hA hB hA0 hB0 hAB (h.mono fun Y hY => or_iff_not_imp_left.2 hY)
end PositivityTheory.ThKEnd.Cusp
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open Filter Topology GlobalTheory.WeilM Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
variable {ψ : AddChar k ℂ} {i₀ i₁ i₂ : Fin d} {ξ : kˣ →* ℂˣ} {l : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] ℂ}
theorem solution (hψ : ψ ≠ 1) (hL : LeftLaw ξ l) (hC : ColLaw ψ {i₀} i₀ i₁ l) :
    Kills l {Y | LinearIndependent k ![fun a => Y a i₀, fun a => Y a i₁]} := by
  obtain ⟨t, ht⟩ := exists_ne_one hψ
  refine killsM fun Y₀ hY => ?_
  obtain ⟨μ, ν, h1, h2, h3⟩ := exists_rows hY
  let c₀ : Matrix (Fin n) (Fin d) k → Fin n → k := fun Y a => Y a i₀
  let c₁ : Matrix (Fin n) (Fin d) k → Fin n → k := fun Y a => Y a i₁
  let Dt : Matrix (Fin n) (Fin d) k → k := fun Y => (ν ⬝ᵥ c₀ Y) * (μ ⬝ᵥ c₁ Y) - (μ ⬝ᵥ c₀ Y) * (ν ⬝ᵥ c₁ Y)
  let lam : Matrix (Fin n) (Fin d) k → Fin n → k := fun Y => (Dt Y)⁻¹ • ((ν ⬝ᵥ c₀ Y) • μ - (μ ⬝ᵥ c₀ Y) • ν)
  have cD : Continuous Dt := by simp only [Dt, c₀, c₁]; fun_prop
  have hD : Dt Y₀ ≠ 0 := by simp only [Dt, c₀, c₁, h1, h2, h3]; simp
  have cl : ContinuousAt lam Y₀ := (cD.continuousAt.inv₀ hD).smul (by simp only [c₀]; fun_prop)
  have l0 : ∀ Y, lam Y ⬝ᵥ c₀ Y = 0 := fun Y => by
    simp only [lam, smul_dotProduct, sub_dotProduct, smul_eq_mul]; ring
  have l1 : ∀ Y, Dt Y ≠ 0 → lam Y ⬝ᵥ c₁ Y = 1 := fun Y hY => by
    simp only [lam, smul_dotProduct, sub_dotProduct, smul_eq_mul]
    exact inv_mul_cancel₀ hY
  let N : Matrix (Fin n) (Fin d) k → Matrix (Fin n) (Fin n) k := fun Y => vecMulVec (-t • c₀ Y) (lam Y)
  have hN : ∀ Y, N Y * N Y = 0 := fun Y => by
    simp only [N, vecMulVec_mul_vecMulVec, dotProduct_smul, l0]; simp
  let A : Matrix (Fin n) (Fin d) k → Matrix (Fin n) (Fin d) k →ₗ[k] Matrix (Fin n) (Fin d) k := fun Y =>
    { toFun := fun v => N Y * v, map_add' := Matrix.mul_add _, map_smul' := fun c v => Matrix.mul_smul _ c v }
  have hA : ∀ Y v, A Y v = N Y * v := fun _ _ => rfl
  have hAA : ∀ Y v, A Y (A Y v) = 0 := fun Y v => by rw [hA, hA, ← Matrix.mul_assoc, hN, Matrix.zero_mul]
  let ρ : Matrix (Fin n) (Fin d) k → Fin d → k := fun Y b => t * (lam Y ⬝ᵥ fun a => Y a b)
  have r0 : ∀ Y, ρ Y i₀ = 0 := fun Y => by simp only [ρ]; rw [l0 Y, mul_zero]
  have cN : ContinuousAt N Y₀ := continuousAt_pi.2 fun a => continuousAt_pi.2 fun b =>
    (show Continuous fun Y => (-t • c₀ Y) a by simp only [c₀]; fun_prop).continuousAt.mul (continuousAt_pi.1 cl b)
  have hAe : ∀ Y v a b, A Y v a b = -t * Y a i₀ * (lam Y ⬝ᵥ fun a => v a b) := fun Y v a b => by
    simp only [hA, N, c₀, mul_apply, vecMulVec_apply, dotProduct, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine deadM (U := ∅) (fun φ _ h => by
    rw [show φ = 0 from funext fun y => by by_contra e; exact h y e, map_zero]) Y₀ A (fun Y => colL i₀ (ρ Y)) (fun v => ?_)
    (fun v => ?_) (hAA Y₀) (fun v => colL_colL (r0 Y₀) v) (fun v => ?_) ?_
  · have e : ContinuousAt (fun p : Matrix (Fin n) (Fin d) k × Matrix (Fin n) (Fin d) k => (N p.1, p.2)) (Y₀, v) :=
      (ContinuousAt.comp (g := N) (f := Prod.fst) cN continuousAt_fst).prodMk continuousAt_snd
    exact ContinuousAt.comp (g := fun q : Matrix (Fin n) (Fin n) k × Matrix (Fin n) (Fin d) k => q.1 * q.2)
      (continuous_fst.matrix_mul continuous_snd).continuousAt e
  · refine colL_cont i₀ (ρ := ρ) (continuousAt_pi.2 fun b => continuousAt_const.mul ?_) v
    exact ContinuousAt.comp (g := fun q : (Fin n → k) × (Fin n → k) => q.1 ⬝ᵥ q.2) (f := fun Y => (lam Y, fun a => Y a b))
      (continuous_fst.dotProduct continuous_snd).continuousAt (cl.prodMk (continuous_pi fun a =>
        show Continuous fun Y : Matrix (Fin n) (Fin d) k => Y a b by fun_prop).continuousAt)
  · ext a b
    simp only [hA, colL_apply, mul_apply, Finset.sum_mul, mul_assoc]
  · filter_upwards [cD.continuousAt.eventually_ne hD] with Y hDY
    refine fun _ => ⟨hAA Y, colL_colL (r0 Y), ?_, ψ t, ht, fun φ hφ => ?_⟩
    · ext a b
      have e : (lam Y ⬝ᵥ fun a => Y a b + Y a i₀ * ρ Y b) = lam Y ⬝ᵥ fun a => Y a b := by
        have := l0 Y
        simp only [dotProduct, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, c₀] at this ⊢
        rw [this, zero_mul, add_zero]
      simp only [Matrix.add_apply, hAe, colL_apply, e]
      simp only [ρ]
      ring
    · let γ : GL (Fin n) k := ⟨1 + N Y, 1 - N Y, by rw [add_mul, mul_sub, mul_sub, hN]; simp, by rw [sub_mul, mul_add, mul_add, hN]; simp⟩
      have hγ : Matrix.GeneralLinearGroup.det γ = 1 := Units.ext (by
        show (1 + N Y).det = 1
        simp only [N]
        rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, l0]; simp)
      have e1 := hL φ hφ γ
      rw [hγ, map_one, Units.val_one, one_mul] at e1
      have e0 : ∀ y : Matrix (Fin n) (Fin d) k, γ.1 * y = y + A Y y := fun y => by
        show (1 + N Y) * y = _
        rw [Matrix.add_mul, Matrix.one_mul, hA]
      simp only [e0] at e1
      have e2 := hC _ (sb_sq hφ (A Y) (continuous_const.matrix_mul continuous_id) (hAA Y)) (ρ Y) (by simpa using r0 Y)
      rw [e1, show ρ Y i₁ = t from by simp only [ρ]; rw [l1 Y hDY, mul_one]] at e2
      exact e2
