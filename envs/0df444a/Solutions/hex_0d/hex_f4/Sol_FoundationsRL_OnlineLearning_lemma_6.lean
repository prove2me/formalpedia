-- Prove2me | solution 1 for FoundationsRL.OnlineLearning.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:30:32.242799+00:00
-- url     : https://prove2.me/submissions/a71ebb4a-c94a-44d1-9fb6-e89f114d95e2

import Mathlib
import Definitions.hex_cc.hex_dc.Def_FoundationsRL_OnlineLearning_Protocol
import Definitions.hex_dd.hex_a2.Def_FoundationsRL_OnlineLearning_Losses

open MeasureTheory

namespace EWVIIIL6
open FoundationsRL.OnlineLearning

/-- Orthogonality: for `𝓖`-measurable square-integrable `Z`, `E[Z (E[y|𝓖] - y)] = 0`. -/
theorem orth {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) (Z y : Ω → ℝ) (hZm : StronglyMeasurable[m] Z) (hZ : MemLp Z 2 P)
    (hy : MemLp y 2 P) :
    ∫ ω, Z ω * ((P[y | m]) ω - y ω) ∂P = 0 := by
  have hg : MemLp (P[y | m]) 2 P := hy.condExp (by norm_num)
  have hZy : Integrable (Z * y) P := hZ.integrable_mul hy
  have hZg : Integrable (Z * P[y | m]) P := hZ.integrable_mul hg
  have hyi : Integrable y P := hy.integrable (by norm_num)
  have h1 : ∫ ω, (Z * y) ω ∂P = ∫ ω, (Z * P[y | m]) ω ∂P := by
    rw [← integral_condExp hm (f := Z * y)]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hZm hZy hyi)
  have : (fun ω => Z ω * ((P[y | m]) ω - y ω)) = fun ω => (Z * P[y | m]) ω - (Z * y) ω := by
    funext ω; simp only [Pi.mul_apply]; ring
  rw [this, integral_sub hZg hZy, h1, sub_self]

end EWVIIIL6

open FoundationsRL.OnlineLearning in
theorem solution {X Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (𝓖 : Filtration ℕ mΩ) (F : Set (X → ℝ)) (fstar : X → ℝ) (hfstar : fstar ∈ F) (T : ℕ)
    (x : ℕ → Ω → X) (y : ℕ → Ω → ℝ) (fhat : ℕ → Ω → X → ℝ)
    (hy : ∀ t, MemLp (y t) 2 P)
    (hfhatm : ∀ t, StronglyMeasurable[𝓖 t] fun ω => fhat t ω (x t ω))
    (hfhat : ∀ t, MemLp (fun ω => fhat t ω (x t ω)) 2 P)
    (hmean : ∀ t, P[y t | 𝓖 t] =ᵐ[P] fun ω => fstar (x t ω))
    (hReg : Integrable (fun ω =>
      regret squareLoss F (fun t => fhat t ω) (fun t => x t ω) (fun t => y t ω) T) P) :
    ∫ ω, ∑ t ∈ Finset.range T, (fhat t ω (x t ω) - fstar (x t ω)) ^ 2 ∂P ≤
      ∫ ω, regret squareLoss F (fun t => fhat t ω) (fun t => x t ω) (fun t => y t ω) T ∂P := by
  -- notation
  set g : ℕ → Ω → ℝ := fun t => P[y t | 𝓖 t] with hgdef
  have hgm : ∀ t, StronglyMeasurable[𝓖 t] (g t) := fun t => stronglyMeasurable_condExp
  have hgL : ∀ t, MemLp (g t) 2 P := fun t => (hy t).condExp (by norm_num)
  have hcL : ∀ t, MemLp (fun ω => fstar (x t ω)) 2 P := fun t => (hgL t).ae_eq (hmean t)
  -- per-round identity
  have hround : ∀ t, ∫ ω, (fhat t ω (x t ω) - fstar (x t ω)) ^ 2 ∂P =
      ∫ ω, ((fhat t ω (x t ω) - y t ω) ^ 2 - (fstar (x t ω) - y t ω) ^ 2) ∂P := by
    intro t
    have hZm : StronglyMeasurable[𝓖 t] (fun ω => fhat t ω (x t ω) - g t ω) :=
      (hfhatm t).sub (hgm t)
    have hZ : MemLp (fun ω => fhat t ω (x t ω) - g t ω) 2 P := (hfhat t).sub (hgL t)
    have ho := EWVIIIL6.orth (𝓖.le t) _ (y t) hZm hZ (hy t)
    have hae1 : (fun ω => (fhat t ω (x t ω) - fstar (x t ω)) ^ 2) =ᵐ[P]
        fun ω => (fhat t ω (x t ω) - g t ω) ^ 2 := by
      filter_upwards [hmean t] with ω hω
      simp only [hgdef, hω]
    have hae2 : (fun ω => (fhat t ω (x t ω) - y t ω) ^ 2 - (fstar (x t ω) - y t ω) ^ 2) =ᵐ[P]
        fun ω => (fhat t ω (x t ω) - g t ω) ^ 2 +
          2 * ((fhat t ω (x t ω) - g t ω) * (g t ω - y t ω)) := by
      filter_upwards [hmean t] with ω hω
      simp only [hgdef, hω]
      ring
    rw [integral_congr_ae hae1, integral_congr_ae hae2]
    have hi1 : Integrable (fun ω => (fhat t ω (x t ω) - g t ω) ^ 2) P := hZ.integrable_sq
    have hi2 : Integrable (fun ω => (fhat t ω (x t ω) - g t ω) * (g t ω - y t ω)) P :=
      hZ.integrable_mul ((hgL t).sub (hy t))
    rw [integral_add hi1 (hi2.const_mul 2), integral_const_mul]
    simp only [hgdef] at ho ⊢
    rw [show (∫ ω, (fhat t ω (x t ω) - P[y t | 𝓖 t] ω) * (P[y t | 𝓖 t] ω - y t ω) ∂P) = 0
      from ho]
    ring
  -- integrability of the round terms
  have hint : ∀ t ∈ Finset.range T, Integrable
      (fun ω => (fhat t ω (x t ω) - y t ω) ^ 2 - (fstar (x t ω) - y t ω) ^ 2) P := by
    intro t _
    exact ((hfhat t).sub (hy t)).integrable_sq.sub ((hcL t).sub (hy t)).integrable_sq
  have hint2 : ∀ t ∈ Finset.range T, Integrable
      (fun ω => (fhat t ω (x t ω) - fstar (x t ω)) ^ 2) P := by
    intro t _
    exact ((hfhat t).sub (hcL t)).integrable_sq
  -- pointwise regret bound
  have hpt : ∀ ω, ∑ t ∈ Finset.range T,
      ((fhat t ω (x t ω) - y t ω) ^ 2 - (fstar (x t ω) - y t ω) ^ 2) ≤
      regret squareLoss F (fun t => fhat t ω) (fun t => x t ω) (fun t => y t ω) T := by
    intro ω
    unfold regret bestCumLoss
    have hbdd : BddBelow (Set.range fun f : F =>
        cumLoss squareLoss (fun _ => (f : X → ℝ)) (fun t => x t ω) (fun t => y t ω) T) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨f, rfl⟩
      exact Finset.sum_nonneg fun t _ => sq_nonneg _
    have hle := ciInf_le hbdd (⟨fstar, hfstar⟩ : F)
    simp only [cumLoss, squareLoss] at hle ⊢
    rw [Finset.sum_sub_distrib]
    linarith
  calc ∫ ω, ∑ t ∈ Finset.range T, (fhat t ω (x t ω) - fstar (x t ω)) ^ 2 ∂P
      = ∑ t ∈ Finset.range T, ∫ ω, (fhat t ω (x t ω) - fstar (x t ω)) ^ 2 ∂P :=
        integral_finsetSum _ hint2
    _ = ∑ t ∈ Finset.range T,
          ∫ ω, ((fhat t ω (x t ω) - y t ω) ^ 2 - (fstar (x t ω) - y t ω) ^ 2) ∂P :=
        Finset.sum_congr rfl fun t _ => hround t
    _ = ∫ ω, ∑ t ∈ Finset.range T,
          ((fhat t ω (x t ω) - y t ω) ^ 2 - (fstar (x t ω) - y t ω) ^ 2) ∂P :=
        (integral_finsetSum _ hint).symm
    _ ≤ _ := integral_mono (integrable_finsetSum _ hint) hReg hpt
