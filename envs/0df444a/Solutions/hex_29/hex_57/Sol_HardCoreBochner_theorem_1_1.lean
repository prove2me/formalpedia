-- Prove2me | solution 1 for HardCoreBochner.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:45:17.733414+00:00
-- url     : https://prove2.me/submissions/dda11be5-18cf-4feb-82d8-6b0ccecabcba

import Definitions.hex_24.hex_04.Def_BlockBochner_lamMin
import Mathlib
import Definitions.hex_94.hex_ec.Def_HardCoreBochner_lamMin
import Definitions.hex_14.hex_bd.Def_mm_coupling
import Definitions.hex_f4.hex_25.Def_mm_mcmc
import Definitions.hex_75.hex_b7.Def_mm_mixing
import Definitions.hex_7f.hex_b4.Def_HardCoreBochner_hcChain
import Theorems.hex_c6.hex_ec.Thm_HardCoreBochner_theorem_1_2
import Theorems.hex_7e.hex_7c.Thm_HardCoreBochner_hardcore_M
import Theorems.hex_9b.hex_b7.Thm_HardCoreBochner_eq_4
import Theorems.hex_14.hex_23.Thm_HardCoreBochner_tmix_le_of_gap
import Theorems.hex_90.hex_af.Thm_HardCoreBochner_log_inv_muMin_le
import Theorems.hex_b7.hex_0e.Thm_HardCoreBochner_lamMin_le_neg_sqrt_two

section
namespace HardCoreBochner.Dev.Spec

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem rayleigh_ge (A : Matrix n n ℝ) (hA : A.IsHermitian) (x : n → ℝ) :
    BlockBochner.lamMin A * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  set c := BlockBochner.lamMin A with hc
  have hherm : (A - c • (1 : Matrix n n ℝ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hA.eq, Matrix.conjTranspose_one]
    simp
  have hB : (A - c • (1 : Matrix n n ℝ)).PosSemidef := by
    rw [posSemidef_iff_isHermitian_and_spectrum_nonneg]
    refine ⟨hherm, ?_⟩
    intro a ha
    have e : A - c • (1 : Matrix n n ℝ) = A - algebraMap ℝ (Matrix n n ℝ) c := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [e, ← spectrum.sub_singleton_eq] at ha
    obtain ⟨b, hb, d, hd, rfl⟩ := ha
    simp only [Set.mem_singleton_iff] at hd; subst hd
    have : c ≤ b := by
      have hbdd : BddBelow (spectrum ℝ A) := by
        rw [hA.spectrum_real_eq_range_eigenvalues]; exact (Set.finite_range _).bddBelow
      exact csInf_le hbdd hb
    simp only [Set.mem_setOf_eq]; linarith
  have := hB.dotProduct_mulVec_nonneg x
  simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul] at this
  simp only [star_trivial] at this
  linarith

end HardCoreBochner.Dev.Spec
end

section
namespace HardCoreBochner

open Matrix

namespace Dev.LM
open HardCoreBochner.Dev.Spec

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem herm : (G.adjMatrix ℝ).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp [SimpleGraph.adjMatrix_apply, G.adj_comm]

end Dev.LM

end HardCoreBochner
end

section
namespace HardCoreBochner

open scoped BigOperators
open Matrix

namespace Dev.T11

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem psd (δ lam : ℝ) (hlam : 0 < lam) (hδ : 1 - δ + lam + lam * lamMin G ≥ 0)
    (σ : V → Bool) (hσ : MarkovMixing.IsHardcore G σ) (x : V → ℝ) :
    0 ≤ x ⬝ᵥ (Mmat (MarkovMixing.hardcoreDist G lam) δ σ *ᵥ x) := by
  set x' : V → ℝ := fun u => if avail G σ u then x u else 0 with hx'
  have hM := (hardcore_M G lam hlam δ).2.2.2 σ hσ
  have key : ∀ u v, x u * (Mmat (MarkovMixing.hardcoreDist G lam) δ σ u v * x v) =
      lam * (1 - δ + lam) * ((if u = v then (1:ℝ) else 0) * (x' u * x' v)) +
        lam * lam * ((G.adjMatrix ℝ) u v * (x' u * x' v)) := by
    intro u v
    rw [hM u v]
    simp only [hx', SimpleGraph.adjMatrix_apply]
    by_cases hu : avail G σ u <;> by_cases hv : avail G σ v <;> simp [hu, hv] <;> split_ifs <;> ring
  have e1 : x' ⬝ᵥ x' = ∑ u, ∑ v, (if u = v then (1:ℝ) else 0) * (x' u * x' v) := by
    unfold dotProduct
    apply Finset.sum_congr rfl; intro u _
    simp
  have e2 : x' ⬝ᵥ ((G.adjMatrix ℝ) *ᵥ x') = ∑ u, ∑ v, (G.adjMatrix ℝ) u v * (x' u * x' v) := by
    unfold dotProduct Matrix.mulVec
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _; ring
  have h1 : x ⬝ᵥ (Mmat (MarkovMixing.hardcoreDist G lam) δ σ *ᵥ x) =
      lam * (1 - δ + lam) * (x' ⬝ᵥ x') + lam * lam * (x' ⬝ᵥ ((G.adjMatrix ℝ) *ᵥ x')) := by
    rw [e1, e2]
    unfold dotProduct Matrix.mulVec
    simp only [dotProduct, Finset.mul_sum, key, Finset.sum_add_distrib]
  have h2 := Dev.Spec.rayleigh_ge (G.adjMatrix ℝ) (Dev.LM.herm G) x'
  have h3 : 0 ≤ x' ⬝ᵥ x' := by
    unfold dotProduct; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have : lamMin G = BlockBochner.lamMin (G.adjMatrix ℝ) := rfl
  rw [h1]
  rw [← this] at h2
  nlinarith [mul_nonneg h3 hδ, mul_nonneg hlam.le (mul_nonneg h3 hδ)]

end Dev.T11

theorem chk_theorem_1_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (δ lam : ℝ), 0 < δ → δ < 1 → 0 < lam → 0 < -lamMin G - 1 →
        lam ≤ (1 - δ) / (-lamMin G - 1) →
        ∀ σ : {σ : V → Bool // MarkovMixing.IsHardcore G σ}, ∃ t : ℕ,
          (t : ℝ) ≤ C * ((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (1 + 1 / lam) ∧
            MarkovMixing.tvDist (MarkovMixing.rowDist (hcChain G lam) t σ) (hcLaw G lam) < 1 / 4 := by
  obtain ⟨C0, hC0, hlog⟩ := log_inv_muMin_le
  refine ⟨3.5 * C0, by positivity, ?_⟩
  intro V _ _ G _ δ lam hδ0 hδ1 hlam hD hle σ
  have hlt : lamMin G < -1 := by linarith
  have hsq := lamMin_le_neg_sqrt_two G hlt
  have hs2 : (1.4:ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hD4 : 0.4 < -lamMin G - 1 := by linarith
  have hlamD : lam * (-lamMin G - 1) ≤ 1 - δ := by rwa [le_div_iff₀ hD] at hle
  have hlam25 : lam ≤ 2.5 := by nlinarith
  have hne : Nonempty V := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    have : lamMin G = 0 := by
      unfold lamMin BlockBochner.lamMin
      rw [spectrum.of_subsingleton, Real.sInf_empty]
    linarith
  have hδ : 1 - δ + lam + lam * lamMin G ≥ 0 := by nlinarith
  have hdc := (hardcore_M G lam hlam δ).1
  have hM : ∀ τ, 0 < MarkovMixing.hardcoreDist G lam τ → ∀ x : V → ℝ,
      0 ≤ x ⬝ᵥ (Mmat (MarkovMixing.hardcoreDist G lam) δ τ *ᵥ x) := fun τ hτ x =>
    Dev.T11.psd G δ lam hlam hδ τ ((hardcore_M G lam hlam δ).2.1 τ |>.1 hτ) x
  have h12 := theorem_1_2 _ hdc δ hδ0 hδ1 hM
  have e4 := eq_4 _ hdc δ h12
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hrate : ∀ (τ : V → Bool) v, MarkovMixing.IsHardcore G τ →
      0 ≤ rate (MarkovMixing.hardcoreDist G lam) v τ ∧ rate (MarkovMixing.hardcoreDist G lam) v τ ≤ lam := by
    intro τ v hτ
    rw [(hardcore_M G lam hlam δ).2.2.1 τ hτ v]
    split_ifs <;> constructor <;> linarith
  obtain ⟨v0⟩ := hne
  have hp : 0 < MarkovMixing.hardcoreDist G lam (fun _ => false) := by
    rw [(hardcore_M G lam hlam δ).2.1]
    intro a b _ ⟨h, _⟩; simp at h
  haveI : Nonempty ({σ : V → Bool // 0 < MarkovMixing.hardcoreDist G lam σ} × V) := ⟨(⟨_, hp⟩, v0)⟩
  have hrmax : rmax (MarkovMixing.hardcoreDist G lam) ≤ lam := by
    unfold rmax
    apply ciSup_le
    intro p
    exact (hrate p.1.1 p.2 ((hardcore_M G lam hlam δ).2.1 _ |>.1 p.1.2)).2
  have hrmax0 : 0 ≤ rmax (MarkovMixing.hardcoreDist G lam) := by
    unfold rmax
    exact le_trans (hrate (fun _ => false) v0 (fun a b _ ⟨h, _⟩ => by simp at h)).1
      (le_ciSup (f := fun p : {σ : V → Bool // 0 < MarkovMixing.hardcoreDist G lam σ} × V =>
        rate (MarkovMixing.hardcoreDist G lam) p.2 p.1.1) (Finite.bddAbove_range _) (⟨⟨_, hp⟩, v0⟩))
  have hvar : ∀ f, 0 ≤ var (MarkovMixing.hardcoreDist G lam) f := by
    intro f; unfold var expect
    exact Finset.sum_nonneg (fun τ _ => mul_nonneg (hdc.nonneg τ) (sq_nonneg _))
  have hgap : ∀ f : (V → Bool) → ℝ,
      δ / ((1 + lam) * Fintype.card V) * var (MarkovMixing.hardcoreDist G lam) f ≤
        dirP (MarkovMixing.hardcoreDist G lam) (MarkovMixing.glauber (MarkovMixing.hardcoreDist G lam)) f := by
    intro f
    refine le_trans ?_ (e4 f)
    apply mul_le_mul_of_nonneg_right _ (hvar f)
    apply div_le_div_of_nonneg_left hδ0.le (by positivity)
    nlinarith
  obtain ⟨t, ht1, ht2⟩ := tmix_le_of_gap G lam δ hlam hδ0 hδ1 hgap σ
  refine ⟨t, ?_, ht2⟩
  have hL := hlog G δ lam hδ0 hδ1 hlam hD hle
  have hl0 : 0 ≤ Real.log (1 + 1 / lam) := by
    apply Real.log_nonneg
    have : 0 < 1 / lam := by positivity
    linarith
  have hδi : 0 < δ⁻¹ := by positivity
  set n : ℝ := (Fintype.card V : ℝ) with hnn
  set Lg := Real.log (4 / muMin (MarkovMixing.hardcoreDist G lam))
  set ℓ := Real.log (1 + 1 / lam)
  calc (t : ℝ) ≤ (1 + lam) * n * δ⁻¹ * Lg := ht1
    _ ≤ (1 + lam) * n * δ⁻¹ * (C0 * n * ℓ) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
    _ ≤ 3.5 * n * δ⁻¹ * (C0 * n * ℓ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hδi.le
        apply mul_le_mul_of_nonneg_right _ hn.le
        linarith
    _ = 3.5 * C0 * (n ^ 2 / δ) * ℓ := by field_simp

end HardCoreBochner
end

theorem solution : type_of% @HardCoreBochner.chk_theorem_1_1 := @HardCoreBochner.chk_theorem_1_1
