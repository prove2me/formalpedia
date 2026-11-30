-- Prove2me | solution 1 for Arxiv2412_13833.monopole_green_time_reversal
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-27T21:00:47.335779+00:00
-- url     : https://prove2.me/submissions/d58bb914-c577-4584-bbf0-8e0308a4ad74

import Mathlib
import Definitions.hex_83.hex_8e.Def_Arxiv2412_13833_Basic

open TopologicalSpace
open Arxiv2412_13833

noncomputable def trR (n : ℕ) : SpaceTime n ≃L[ℝ] SpaceTime n :=
  (ContinuousLinearEquiv.refl ℝ (Space n)).prodCongr (ContinuousLinearEquiv.neg ℝ)

@[simp] lemma trR_apply {n : ℕ} (p : SpaceTime n) : trR n p = (p.1, -p.2) := rfl

lemma pderiv_trR {n : ℕ} (v : SpaceTime n) (f : SpaceTime n → ℝ) :
    pderiv v (f ∘ trR n) = fun p => pderiv (trR n v) f (trR n p) := by
  funext p
  simp only [pderiv]
  rw [ContinuousLinearEquiv.comp_right_fderiv]
  rfl

lemma waveOp_trR {n : ℕ} (M : Medium n) (f : SpaceTime n → ℝ) :
    waveOp M (f ∘ trR n) = (waveOp M f) ∘ trR n := by
  funext p
  have hh : ∀ i : Fin n, trR n (hDir i) = hDir i := by intro i; simp [hDir]
  have hz : trR n (zDir) = zDir := by simp [zDir]
  have ht : trR n (tDir) = -tDir := by simp [tDir]
  have e1 : ∀ v : SpaceTime n, trR n v = v →
      pderiv v (fun q => (M.rho q.1)⁻¹ * pderiv v (f ∘ trR n) q) p
        = pderiv v (fun q => (M.rho q.1)⁻¹ * pderiv v f q) (trR n p) := by
    intro v hv
    have : (fun q => (M.rho q.1)⁻¹ * pderiv v (f ∘ trR n) q)
        = (fun q => (M.rho q.1)⁻¹ * pderiv v f q) ∘ trR n := by
      funext q; rw [pderiv_trR, hv]; rfl
    rw [this, pderiv_trR, hv]
  have e2 : pderiv tDir (pderiv tDir (f ∘ trR n)) p
      = pderiv tDir (pderiv tDir f) (trR n p) := by
    have : pderiv tDir (f ∘ trR n) = (fun q => -pderiv tDir f q) ∘ trR n := by
      rw [pderiv_trR, ht]; funext q; simp [pderiv]
    rw [this, pderiv_trR, ht]
    simp only [pderiv, ContinuousLinearMap.map_neg]
    rw [show (fun q => -(fderiv ℝ f q) tDir) = -(fun q => (fderiv ℝ f q) tDir) from rfl, fderiv_neg]
    simp
    rfl
  simp only [waveOp, Function.comp]
  rw [Finset.sum_congr rfl (fun i _ => e1 (hDir i) (hh i)), e1 zDir hz]
  rw [e2]
  rfl

noncomputable def trTF {n : ℕ} (φ : TestFn n) : TestFn n :=
  ⟨⇑φ ∘ trR n,
   (TestFunctionClass.map_contDiff φ).comp (trR n).contDiff,
   (TestFunctionClass.map_hasCompactSupport φ).comp_homeomorph (trR n).toHomeomorph,
   by simp⟩

@[simp] lemma trTF_coe {n : ℕ} (φ : TestFn n) : ⇑(trTF φ) = ⇑φ ∘ trR n := rfl

theorem solution {n : ℕ} (hn : n = 1 ∨ n = 2) (M : Medium n)
    (x' : Space n) (G GR : Distrib n)
    (hG : IsMonopoleGreen M x' G) (hR : IsTimeReversal G GR) :
    SolvesWave M (-GR) (monopoleSource x') ∧ SolvesWave M (G + GR) 0 := by
  have key : ∀ φ ψ : TestFn n, ⇑ψ = waveOp M ⇑φ → GR ψ = - monopoleSource x' φ := by
    intro φ ψ h
    rw [hR ψ (trTF ψ) rfl]
    rw [hG.1 (trTF φ) (trTF ψ) (by rw [trTF_coe, trTF_coe, h, waveOp_trR])]
    simp only [monopoleSource]
    rw [trTF_coe, pderiv_trR]
    simp only [tDir, pderiv, trR_apply, neg_zero, Function.comp]
    rw [show ((0:Space n), (-1:ℝ)) = -((0:Space n), (1:ℝ)) by simp, map_neg]
  constructor
  · intro φ ψ h
    simp [key φ ψ h]
  · intro φ ψ h
    have := hG.1 φ ψ h
    simp [key φ ψ h, this]
