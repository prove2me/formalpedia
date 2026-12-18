-- Prove2me | solution 1 for LaborFisherCE.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:53:42.568437+00:00
-- url     : https://prove2.me/submissions/18a88306-a44c-402c-8355-a6c63840252a

import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market
open LaborFisherCE Finset

theorem solution {n m k : ℕ} (M : LinearMarket n m k) (hM : M.Standing)
    (hA : M.Assumption1) (p : Fin k → ℝ) (x : Fin n → Fin k → ℝ) (y : Fin m → Fin k → ℝ)
    (hCE : M.IsCE p x y) :
    (∀ ℓ, 0 < p ℓ) ∧ (∀ i, ∑ ℓ, p ℓ * x i ℓ = M.B i) ∧ ∀ j, ∑ ℓ, p ℓ * y j ℓ = M.E j := by
  classical
  obtain ⟨hp,hx,hy,hclear⟩ := hCE
  have hb (i) : cost p (x i) ≤ M.B i := (hx i).1.2
  have he (j) : M.E j ≤ cost p (y j) := (hy j).1.2
  have ht : ∑ i, cost p (x i) = ∑ j, cost p (y j) := by
    unfold cost
    rw [sum_comm, sum_comm (s := (univ : Finset (Fin m)))]
    simp_rw [← mul_sum, hclear]
  have hbal : ∑ i, M.B i = ∑ j, M.E j := hM.1.2.2.2.2.2
  have hbs := sum_le_sum (fun i (_ : i ∈ univ) => hb i)
  have hes := sum_le_sum (fun j (_ : j ∈ univ) => he j)
  refine ⟨?_, ?_, ?_⟩
  · intro l
    by_contra! hn
    have hz := le_antisymm hn (hp l)
    obtain ⟨i,hi⟩ := hA.1 l
    let z := fun t => x i t + if t = l then 1 else 0
    have hc : cost p z = cost p (x i) := by simp [cost,z,mul_add,sum_add_distrib,mul_ite,hz]
    have hv : linFun (M.v i) z = linFun (M.v i) (x i) + M.v i l := by
      simp [linFun,z,mul_add,sum_add_distrib,mul_ite]
    have hnn : z ∈ orthant k := by
      intro t
      by_cases h : t = l <;> simp [z,h, (hx i).1.1 t, add_nonneg ((hx i).1.1 l)]
    have hu : linFun (M.v i) z ≤ linFun (M.v i) (x i) := (hx i).2 z ⟨hnn,hc ▸ hb i⟩
    linarith
  · intro i
    apply le_antisymm (hb i)
    by_contra! h
    have := sum_lt_sum (fun t _ => hb t) ⟨i,mem_univ _,h⟩
    linarith
  · intro j
    apply le_antisymm _ (he j)
    by_contra! h
    have := sum_lt_sum (fun t _ => he t) ⟨j,mem_univ _,h⟩
    linarith
