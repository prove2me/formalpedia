-- Prove2me | solution 1 for OpCharQT.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:33:00.776485+00:00
-- url     : https://prove2.me/submissions/f2e14a24-962a-479c-9b9e-d275f2fa3d26

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic
import Definitions.hex_99.hex_30.Def_OpCharQT_GPT
import Definitions.hex_58.hex_2d.Def_OpCharQT_Experiment
import Definitions.hex_bd.hex_ae.Def_OpCharQT_Semigroup
import Theorems.hex_9b.hex_54.Thm_OpCharQT_lemma_5
import Theorems.hex_75.hex_c8.Thm_OpCharQT_corollary_6

set_option autoImplicit false

open OpCharQT

namespace L11

/-- the diagonal entries of `K_μ` -/
noncomputable def kv (μ : Z22) (ν : Fin 4) : ℝ := k10 ν ^ μ.1.val * k01 ν ^ μ.2.val

lemma K_eq (μ : Z22) : K μ = Matrix.diagonal (kv μ) := rfl

lemma pow_add_val (k : ℝ) (hk : k ^ 2 = 1) (a b : ZMod 2) :
    k ^ (a + b).val = k ^ a.val * k ^ b.val := by
  rw [ZMod.val_add]
  have ha : a.val < 2 := ZMod.val_lt a
  have hb : b.val < 2 := ZMod.val_lt b
  interval_cases a.val <;> interval_cases b.val <;> norm_num <;> nlinarith [hk]

lemma k10_sq (ν : Fin 4) : k10 ν ^ 2 = 1 := by fin_cases ν <;> simp [k10]
lemma k01_sq (ν : Fin 4) : k01 ν ^ 2 = 1 := by fin_cases ν <;> simp [k01]

lemma kv_add (x y : Z22) (ν : Fin 4) : kv (x + y) ν = kv x ν * kv y ν := by
  unfold kv
  rw [Prod.fst_add, Prod.snd_add, pow_add_val _ (k10_sq ν), pow_add_val _ (k01_sq ν)]
  ring

lemma kv_zero (ν : Fin 4) : kv 0 ν = 1 := by simp [kv]

/-- the diagonal correlation of the all-zero setting -/
lemma corr_diag (θ : ℝ) (μ : Z22) (rest : List Z22) (ν : Fin 4) :
    corrTarget θ [] 0 μ rest ν ν = M0 ν ν * kv (μ + vartheta rest) ν := by
  unfold corrTarget C
  have hM : M θ 0 = M0 := rfl
  rw [hM, K_eq, K_eq, K_eq, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_mul]
  have hv : vartheta [] = 0 := by simp [vartheta]
  rw [hv, kv_zero, kv_add]
  ring

variable {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- the separating functional -/
noncomputable def F (I : Instance VA W) (ν : Fin 4) (x : W →L[ℝ] W) : ℝ := I.B ν (x (I.ρ (I.A ν)))

lemma F_cont (I : Instance VA W) (ν : Fin 4) : Continuous (F I ν) := by
  unfold F
  have : Continuous fun x : W →L[ℝ] W => x (I.ρ (I.A ν)) :=
    (ContinuousLinearMap.apply ℝ W (I.ρ (I.A ν))).continuous
  exact (I.B ν).continuous.comp this

lemma F_Smu (I : Instance VA W) (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hmeas : I.MeasCond)
    (hC : I.Condition1) (μ : Z22) (ν : Fin 4) (x : W →L[ℝ] W) (hx : x ∈ I.Smu μ) :
    F I ν x = M0 ν ν * kv μ ν := by
  obtain ⟨μs, hne, hϑ, rfl⟩ := hx
  obtain ⟨μ1, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hzp : Instance.zeros (μ1 :: rest) = Instance.zp [] 0 μ1 rest := by
    simp [Instance.zeros, Instance.zp]
  have hprob : 0 < I.prob (Instance.zeros (μ1 :: rest)) := by
    rw [hzp, lemma_5 I hθ hmeas hC]; positivity
  unfold F Instance.normChain
  rw [ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul]
  have h := hC.2 [] 0 μ1 rest ν ν
  rw [← hzp] at h
  rw [h, corr_diag]
  have hϑ' : μ1 + vartheta rest = μ := by
    rw [← hϑ]; simp [vartheta]
  rw [hϑ']
  field_simp

lemma F_closure (I : Instance VA W) (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hmeas : I.MeasCond)
    (hC : I.Condition1) (μ : Z22) (ν : Fin 4) (x : W →L[ℝ] W)
    (hx : x ∈ closure (I.Smu μ)) : F I ν x = M0 ν ν * kv μ ν := by
  have hcl : IsClosed {y : W →L[ℝ] W | F I ν y = M0 ν ν * kv μ ν} :=
    isClosed_eq (F_cont I ν) continuous_const
  exact closure_minimal (fun y hy => F_Smu I hθ hmeas hC μ ν y hy) hcl hx

lemma z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  exact this a

lemma kv_inj (μ μ' : Z22) (h0 : M0 0 0 * kv μ 0 = M0 0 0 * kv μ' 0)
    (h1 : M0 1 1 * kv μ 1 = M0 1 1 * kv μ' 1) : μ = μ' := by
  have hM0 : M0 0 0 = 1 := by simp [M0]
  have hM1 : M0 1 1 = -1 := by simp [M0]
  rw [hM0] at h0; rw [hM1] at h1
  have hv1 : ZMod.val (1 : ZMod 2) = 1 := rfl
  have e0 : ∀ μ : Z22, kv μ 0 = if μ.1 = 0 then 1 else -1 := by
    intro μ; rcases μ with ⟨a, b⟩
    rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
      simp [kv, k10, k01, hv1]
  have e1 : ∀ μ : Z22, kv μ 1 = if μ.2 = 0 then 1 else -1 := by
    intro μ; rcases μ with ⟨a, b⟩
    rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
      simp [kv, k10, k01, hv1]
  rw [e0, e0] at h0
  rw [e1, e1] at h1
  rcases μ with ⟨a, b⟩
  rcases μ' with ⟨a', b'⟩
  simp only at h0 h1
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have ha : a = a' := by
    rcases z2_cases a with rfl | rfl <;> rcases z2_cases a' with rfl | rfl <;>
      simp [h10] at h0 ⊢ <;> norm_num at h0
  have hb : b = b' := by
    rcases z2_cases b with rfl | rfl <;> rcases z2_cases b' with rfl | rfl <;>
      simp [h10] at h1 ⊢ <;> norm_num at h1
  rw [ha, hb]

lemma unique (I : Instance VA W) (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hmeas : I.MeasCond)
    (hC : I.Condition1) (x : W →L[ℝ] W) (μ μ' : Z22) (hx : x ∈ closure (I.Smu μ))
    (hx' : x ∈ closure (I.Smu μ')) : μ = μ' := by
  apply kv_inj
  · rw [← F_closure I hθ hmeas hC μ 0 x hx, ← F_closure I hθ hmeas hC μ' 0 x hx']
  · rw [← F_closure I hθ hmeas hC μ 1 x hx, ← F_closure I hθ hmeas hC μ' 1 x hx']

lemma S_eq (I : Instance VA W) : I.S = ⋃ μ, I.Smu μ := by
  ext x
  simp only [Set.mem_iUnion, Instance.S, Instance.Smu, Set.mem_setOf_eq]
  constructor
  · rintro ⟨μs, hne, rfl⟩; exact ⟨vartheta μs, μs, hne, rfl, rfl⟩
  · rintro ⟨μ, μs, hne, _, rfl⟩; exact ⟨μs, hne, rfl⟩

lemma Sbar_eq (I : Instance VA W) : I.Sbar = ⋃ μ, closure (I.Smu μ) := by
  unfold Instance.Sbar
  rw [S_eq, closure_iUnion_of_finite]

lemma thetaBar_eq (I : Instance VA W) (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hmeas : I.MeasCond)
    (hC : I.Condition1) (x : W →L[ℝ] W) (μ : Z22) (hx : x ∈ closure (I.Smu μ)) :
    I.thetaBar x = μ := by
  unfold Instance.thetaBar
  have h : ∃ μ, x ∈ closure (I.Smu μ) := ⟨μ, hx⟩
  rw [dif_pos h]
  exact unique I hθ hmeas hC x _ _ h.choose_spec hx


lemma chain_append_gen (I : Instance VA W) (l₁ l₂ : List (Fin 3 × Z22)) :
    I.chain (l₁ ++ l₂) = I.chain l₂ * I.chain l₁ := by
  induction l₁ with
  | nil => simp [Instance.chain]
  | cons x l ih =>
    simp only [List.cons_append, Instance.chain, ih, mul_assoc]

lemma normChain_zeros (I : Instance VA W) (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4)
    (hmeas : I.MeasCond) (hC : I.Condition1) (μs : List Z22) (hne : μs ≠ []) :
    I.normChain (Instance.zeros μs) = ((4 : ℝ) ^ μs.length) • I.chain (Instance.zeros μs) := by
  obtain ⟨μ1, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hzp : Instance.zeros (μ1 :: rest) = Instance.zp [] 0 μ1 rest := by
    simp [Instance.zeros, Instance.zp]
  unfold Instance.normChain
  rw [hzp, lemma_5 I hθ hmeas hC, ← hzp]
  have hlen : (Instance.zeros (μ1 :: rest)).length = (μ1 :: rest).length := by
    simp [Instance.zeros]
  rw [hlen, one_div, inv_pow, inv_inv]

lemma Smu_mul (I : Instance VA W) (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hmeas : I.MeasCond)
    (hC : I.Condition1) (μ ν : Z22) (a b : W →L[ℝ] W) (ha : a ∈ I.Smu μ) (hb : b ∈ I.Smu ν) :
    a * b ∈ I.Smu (μ + ν) := by
  obtain ⟨μs, hμs, hϑμ, rfl⟩ := ha
  obtain ⟨νs, hνs, hϑν, rfl⟩ := hb
  have hz : Instance.zeros (νs ++ μs) = Instance.zeros νs ++ Instance.zeros μs := by
    simp [Instance.zeros]
  refine ⟨νs ++ μs, by simp [hνs], ?_, ?_⟩
  · simp only [vartheta, List.sum_append] at hϑμ hϑν ⊢
    rw [hϑμ, hϑν, add_comm]
  · rw [normChain_zeros I hθ hmeas hC _ hμs, normChain_zeros I hθ hmeas hC _ hνs,
      normChain_zeros I hθ hmeas hC _ (by simp [hνs]), hz, chain_append_gen, smul_mul_smul_comm,
      List.length_append, pow_add, mul_comm ((4 : ℝ) ^ νs.length)]

lemma closure_mul (I : Instance VA W) (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hmeas : I.MeasCond)
    (hC : I.Condition1) (μ ν : Z22) (x y : W →L[ℝ] W) (hx : x ∈ closure (I.Smu μ))
    (hy : y ∈ closure (I.Smu ν)) : x * y ∈ closure (I.Smu (μ + ν)) :=
  map_mem_closure₂ continuous_mul hx hy (fun a ha b hb => Smu_mul I hθ hmeas hC μ ν a b ha hb)

lemma Sbar_mul (I : Instance VA W) (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hmeas : I.MeasCond)
    (hC : I.Condition1) (x y : W →L[ℝ] W) (hx : x ∈ I.Sbar) (hy : y ∈ I.Sbar) :
    x * y ∈ I.Sbar := by
  have hS := (corollary_6 I hθ hmeas hC).1
  exact map_mem_closure₂ continuous_mul hx hy (fun a ha b hb => hS a ha b hb)

lemma theta_mul (I : Instance VA W) (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hmeas : I.MeasCond)
    (hC : I.Condition1) (x y : W →L[ℝ] W) (hx : x ∈ I.Sbar) (hy : y ∈ I.Sbar) :
    I.thetaBar (x * y) = I.thetaBar x + I.thetaBar y := by
  rw [Sbar_eq, Set.mem_iUnion] at hx hy
  obtain ⟨μ, hμ⟩ := hx
  obtain ⟨ν, hν⟩ := hy
  rw [thetaBar_eq I hθ hmeas hC x μ hμ, thetaBar_eq I hθ hmeas hC y ν hν,
    thetaBar_eq I hθ hmeas hC _ _ (closure_mul I hθ hmeas hC μ ν x y hμ hν)]

end L11

/-- Lemma 11 (arXiv:2610.03694v2, p. 7). -/
theorem solution {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (G : Theory VA W) (hG : G.IsGPT) (hreg : G.AppBRegular)
    (I : Instance VA W) (hI : I.InGPT G) (hcl : I.closure.Sub G)
    (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hC : I.Condition1)
    (hinv : Function.Bijective I.ρ) :
    (∀ x ∈ I.Sbar, ∃! μ : Z22, x ∈ closure (I.Smu μ)) ∧
    (∀ μs : List Z22, μs ≠ [] → I.thetaBar (I.normChain (Instance.zeros μs)) = vartheta μs) ∧
    (∀ x ∈ I.Sbar, ∀ᶠ y in nhdsWithin x I.Sbar, I.thetaBar y = I.thetaBar x) ∧
    (∀ x ∈ I.Sbar, ∀ y ∈ I.Sbar, I.thetaBar (x * y) = I.thetaBar x + I.thetaBar y) ∧
    ∀ P : W →L[ℝ] W, IsMinIdempotent I.Sbar P →
      I.thetaBar P = 0 ∧
      ∀ g ∈ GP I.Sbar P, ∀ h ∈ GP I.Sbar P, I.thetaBar (g * h) = I.thetaBar g + I.thetaBar h := by
  have hmeas : I.MeasCond := hI.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [L11.Sbar_eq, Set.mem_iUnion] at hx
    obtain ⟨μ, hμ⟩ := hx
    exact ⟨μ, hμ, fun μ' hμ' => L11.unique I hθ hmeas hC x μ' μ hμ' hμ⟩
  · intro μs hne
    exact L11.thetaBar_eq I hθ hmeas hC _ _ (subset_closure ⟨μs, hne, rfl, rfl⟩)
  · intro x hx
    have hx' := hx
    rw [L11.Sbar_eq, Set.mem_iUnion] at hx'
    obtain ⟨μ0, hμ0⟩ := hx'
    set U : Set (W →L[ℝ] W) := ⋂ μ : Z22, {y | μ ≠ μ0 → y ∉ closure (I.Smu μ)} with hU
    have hUo : IsOpen U := by
      apply isOpen_iInter_of_finite
      intro μ
      by_cases hμ : μ = μ0
      · have : {y : W →L[ℝ] W | μ ≠ μ0 → y ∉ closure (I.Smu μ)} = Set.univ := by
          ext y; simp [hμ]
        rw [this]; exact isOpen_univ
      · have : {y : W →L[ℝ] W | μ ≠ μ0 → y ∉ closure (I.Smu μ)} = (closure (I.Smu μ))ᶜ := by
          ext y; simp [hμ]
        rw [this]; exact isClosed_closure.isOpen_compl
    have hxU : x ∈ U := by
      rw [hU, Set.mem_iInter]
      intro μ hne hxμ
      exact hne (L11.unique I hθ hmeas hC x μ μ0 hxμ hμ0)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hUo.mem_nhds hxU] with y hyU hyS
    rw [L11.Sbar_eq, Set.mem_iUnion] at hyS
    obtain ⟨μy, hμy⟩ := hyS
    have : μy = μ0 := by
      by_contra hne
      rw [hU, Set.mem_iInter] at hyU
      exact hyU μy hne hμy
    rw [L11.thetaBar_eq I hθ hmeas hC y μy hμy, L11.thetaBar_eq I hθ hmeas hC x μ0 hμ0, this]
  · intro x hx y hy
    exact L11.theta_mul I hθ hmeas hC x y hx hy
  · intro P hP
    obtain ⟨hPP, R, hR, hPR⟩ := hP
    have hPS : P ∈ I.Sbar := hR.1.2.1 hPR
    have hGP : ∀ g ∈ GP I.Sbar P, g ∈ I.Sbar := by
      rintro g ⟨x, hx, rfl⟩
      exact L11.Sbar_mul I hθ hmeas hC _ _ (L11.Sbar_mul I hθ hmeas hC _ _ hPS hx) hPS
    refine ⟨?_, ?_⟩
    · have h := L11.theta_mul I hθ hmeas hC P P hPS hPS
      rw [hPP] at h
      have h2 : I.thetaBar P + I.thetaBar P = I.thetaBar P + 0 := by rw [← h, add_zero]
      exact (add_left_cancel h2)
    · intro g hg h hh
      exact L11.theta_mul I hθ hmeas hC g h (hGP g hg) (hGP h hh)
