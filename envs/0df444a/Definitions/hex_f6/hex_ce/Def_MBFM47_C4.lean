-- Prove2me | Definitions.hex_f6.hex_ce.Def_MBFM47_C4
-- name    : MBFM47_C4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T01:46:26.27666+00:00
-- url     : https://prove2.me/theorems/f6ced551-78d9-59cc-9aed-a88f9b5a94d5
-- title:
--   Theorem 4.7 program library (C4)
-- statement:
--   Library chunk of the verified oracle-RAM implementation of the Theorem 4.7 mechanism (Multidimensional Budget-Feasible Mechanism Design, Section 4). It contains machine-level semantics lemmas, a high-level language with a verified compiler to the oracle RAM, the parametric LP solver for $\mathrm{BFLP}$/$\mathrm{CDLP}$ (two-constraint linear programs solved with demand queries), and the correctness, work bounds, and output law of each program stage. It is consumed by the proof of `MultidimBFM.theorem_4_7_v2_poly`.
--
--   **Formalization Note** This file is a proof library (definitions together with supporting lemmas), split into chunks only to stay within the compile limit.
-- source:
--   Multidimensional Budget-Feasible Mechanism Design, Theorem 4.7 and Lemma 4.9 (polynomial-time implementation)

import Definitions.hex_30.hex_db.Def_MBFM47_C3
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Theorems.hex_3c.hex_e7.Thm_MultidimBFM_claim_4_1


namespace P47
open SantaClausNSW.MaxMin MultidimBFM Finset

section Mech
variable {n k : ℕ}

noncomputable def cdlpValP (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (c : Profile n k)
    (A : Finset (Fin n)) (κ Val : ℝ) : ℝ :=
  sSup ((fun y => cdlpObj owner v c κ y) '' {y | IsCDLPFeasible v A Val y})

open Classical in

noncomputable def xselM (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B : ℚ) (orc : Profile n k → Oracle) :
    Split k → Profile n k → Finset (Fin n) → ℝ := fun ω c =>
  if (∃ σ, IsRatInstance σ v c) ∧ InClass C c then mixSol (mainr (orc c) owner B ω)
  else if h : ∃ x, IsCDLPOptimal owner v c (U2 owner ω) (1 / 2 * lpV1 owner v (B : ℝ) c ω / B)
      (1 / 2 * lpV1 owner v (B : ℝ) c ω) x then Classical.choose h else fun _ => 0

open Classical in

noncomputable def payM (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B : ℚ) (orc : Profile n k → Oracle) :
    Split k → Profile n k → Finset (Fin n) → Fin k → ℝ := fun ω c T i =>
  c i (T ∩ G owner i) +
    (if T ∩ G owner i = ∅ then 0 else
      (if 0 < ∑ T', bfInExpCondProb owner v (B : ℝ) (xselM owner C v B orc) ω c T' *
            (if T' ∩ G owner i = ∅ then 0 else 1) then
        (if 0 < lpV1 owner v (B : ℝ) c ω then
          (cdlpObj owner v c (1 / 2 * lpV1 owner v (B : ℝ) c ω / B) (xselM owner C v B orc ω c) -
            cdlpValP owner v c (U2 owner ω \ G owner i) (1 / 2 * lpV1 owner v (B : ℝ) c ω / B)
              (1 / 2 * lpV1 owner v (B : ℝ) c ω)) / (1 / 2 * lpV1 owner v (B : ℝ) c ω / B)
         else 0) /
        ∑ T', bfInExpCondProb owner v (B : ℝ) (xselM owner C v B orc) ω c T' *
            (if T' ∩ G owner i = ∅ then 0 else 1)
       else 0))

end Mech

variable {n k : ℕ}

end P47



open Finset

namespace MchG_T47
open MultidimBFM

noncomputable def cdlpVal {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ)
    (c : Profile n k) (A : Finset (Fin n)) (κ Val : ℝ) : ℝ :=
  sSup ((fun y => cdlpObj owner v c κ y) '' {y | IsCDLPFeasible v A Val y})

section BudHelpers
variable {n k : ℕ} (owner : Fin n → Fin k)

theorem Bud_costfn_nonneg {i : Fin k} {c : CostFn n} (hc : IsCostFn owner i c)
    (S : Finset (Fin n)) : 0 ≤ c S := by
  have := hc.2.2 ∅ S (Finset.empty_subset S)
  rw [hc.2.1] at this
  exact this

theorem Bud_totalCost_nonneg {c : Profile n k} (hc : ∀ i, IsCostFn owner i (c i))
    (S : Finset (Fin n)) : 0 ≤ totalCost owner c S :=
  Finset.sum_nonneg (fun i _ => Bud_costfn_nonneg owner (hc i) _)

theorem Bud_totalCost_mono {c : Profile n k} (hc : ∀ i, IsCostFn owner i (c i))
    {S T : Finset (Fin n)} (h : S ⊆ T) : totalCost owner c S ≤ totalCost owner c T :=
  Finset.sum_le_sum (fun i _ => (hc i).2.2 _ _ (Finset.inter_subset_inter_right h))

theorem Bud_totalCost_empty {c : Profile n k} (hc : ∀ i, IsCostFn owner i (c i)) :
    totalCost owner c ∅ = 0 := by
  unfold totalCost
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.empty_inter, (hc i).2.1]

theorem Bud_G_disj {i j : Fin k} (h : i ≠ j) : Disjoint (G owner i) (G owner j) := by
  rw [Finset.disjoint_left]
  intro e hi hj
  simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact h (hi.symm.trans hj)

theorem Bud_totalCost_sdiff_G {c : Profile n k} (hc : ∀ i, IsCostFn owner i (c i)) (i : Fin k)
    (S : Finset (Fin n)) :
    totalCost owner c S = totalCost owner c (S \ G owner i) + c i (S ∩ G owner i) := by
  unfold totalCost
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h1 : (S \ G owner i) ∩ G owner i = ∅ := by
    ext e; simp
  rw [h1, (hc i).2.1, zero_add, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  congr 1
  ext e
  simp only [Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, ?_⟩, h2⟩
    intro h3
    exact Finset.disjoint_left.mp (Bud_G_disj owner hji) h2 h3
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩

theorem Bud_bdd (v : Finset (Fin n) → ℝ) (c : Profile n k) (A : Finset (Fin n)) (κ Val : ℝ) :
    BddAbove ((fun y => cdlpObj owner v c κ y) '' {y | IsCDLPFeasible v A Val y}) := by
  refine ⟨∑ S, |v S - κ * totalCost owner c S|, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  unfold cdlpObj
  apply Finset.sum_le_sum
  intro S _
  have h0 := hy.1 S
  have h1 : y S ≤ 1 :=
    le_trans (Finset.single_le_sum (fun T _ => hy.1 T) (Finset.mem_univ S)) hy.2.2.2
  calc (v S - κ * totalCost owner c S) * y S ≤ |v S - κ * totalCost owner c S| * y S :=
        mul_le_mul_of_nonneg_right (le_abs_self _) h0
    _ ≤ |v S - κ * totalCost owner c S| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = _ := mul_one _

theorem Bud_le_cdlpVal (v : Finset (Fin n) → ℝ) (c : Profile n k) (A : Finset (Fin n))
    (κ Val : ℝ) {y : Finset (Fin n) → ℝ} (hy : IsCDLPFeasible v A Val y) :
    cdlpObj owner v c κ y ≤ cdlpVal owner v c A κ Val :=
  le_csSup (Bud_bdd owner v c A κ Val) ⟨y, hy, rfl⟩

end BudHelpers

noncomputable def Bud_push {n : ℕ} (g : Finset (Fin n) → Finset (Fin n))
    (x : Finset (Fin n) → ℝ) : Finset (Fin n) → ℝ :=
  fun T => ∑ S, if g S = T then x S else 0

theorem Bud_push_sum {n : ℕ} (g : Finset (Fin n) → Finset (Fin n)) (x f : Finset (Fin n) → ℝ) :
    ∑ T, f T * Bud_push g x T = ∑ S, f (g S) * x S := by
  unfold Bud_push
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  simp [Finset.sum_ite_eq]

noncomputable def Bud_pert {n : ℕ} (x : Finset (Fin n) → ℝ) (S0 S' T : Finset (Fin n))
    (ε δ : ℝ) : Finset (Fin n) → ℝ :=
  fun S => x S + ε * (if S = S' then 1 else 0) - ε * (if S = S0 then 1 else 0) -
    δ * (if S = T then 1 else 0)

theorem Bud_pert_sum {n : ℕ} (x : Finset (Fin n) → ℝ) (S0 S' T : Finset (Fin n))
    (ε δ : ℝ) (f : Finset (Fin n) → ℝ) :
    ∑ S, f S * Bud_pert x S0 S' T ε δ S =
      ∑ S, f S * x S + ε * f S' - ε * f S0 - δ * f T := by
  have e : ∀ (P : Finset (Fin n)) (a : ℝ),
      ∑ S, f S * (a * if S = P then (1:ℝ) else 0) = a * f P := by
    intro P a
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ P]
    simp [mul_comm]
  unfold Bud_pert
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, e]

theorem Bud_perturb {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ)
    (c : Profile n k) (A : Finset (Fin n)) (κ Val : ℝ) {x : Finset (Fin n) → ℝ}
    (hx : IsCDLPOptimal owner v c A κ Val x) {S0 S' T : Finset (Fin n)}
    (hS0 : S0 ⊆ A) (hS' : S' ⊆ A) (hT : T ⊆ A) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (h1 : ε ≤ x S0) (h2 : δ ≤ x T) (h3 : T = S0 → ε + δ ≤ x S0)
    (hval : ∑ S, v S * x S + ε * v S' - ε * v S0 - δ * v T ≤ Val) :
    ε * (v S' - κ * totalCost owner c S') - ε * (v S0 - κ * totalCost owner c S0) -
      δ * (v T - κ * totalCost owner c T) ≤ 0 := by
  have hfeas : IsCDLPFeasible v A Val (Bud_pert x S0 S' T ε δ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro S
      have hxS := hx.1.1 S
      have e1 : 0 ≤ ε * (if S = S' then (1:ℝ) else 0) :=
        mul_nonneg hε (by split_ifs <;> norm_num)
      unfold Bud_pert
      by_cases hA : S = S0 <;> by_cases hB : S = T
      · rw [if_pos hA, if_pos hB]
        have := h3 (hB.symm.trans hA)
        have hx' : x S = x S0 := by rw [hA]
        linarith
      · rw [if_pos hA, if_neg hB]
        have hx' : x S = x S0 := by rw [hA]
        linarith
      · rw [if_neg hA, if_pos hB]
        have hx' : x S = x T := by rw [hB]
        linarith
      · rw [if_neg hA, if_neg hB]
        linarith
    · intro S hS
      unfold Bud_pert
      have a1 : S ≠ S' := by rintro rfl; exact hS hS'
      have a2 : S ≠ S0 := by rintro rfl; exact hS hS0
      have a3 : S ≠ T := by rintro rfl; exact hS hT
      rw [if_neg a1, if_neg a2, if_neg a3, hx.1.2.1 S hS]
      ring
    · rw [Bud_pert_sum]
      exact hval
    · have := Bud_pert_sum x S0 S' T ε δ (fun _ => 1)
      simp only [one_mul, mul_one] at this
      rw [this]
      linarith [hx.1.2.2.2]
  have hopt := hx.2 _ hfeas
  unfold cdlpObj at hopt
  rw [Bud_pert_sum] at hopt
  linarith

theorem budget_split {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ)
    (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (A : Finset (Fin n)) (κ Val : ℝ) (hκ : 0 < κ)
    (hVal : 0 < Val) (x : Finset (Fin n) → ℝ) (hx : IsCDLPOptimal owner v c A κ Val x) :
    ∑ S, totalCost owner c S * x S +
      ∑ i, (cdlpObj owner v c κ x - cdlpVal owner v c (A \ G owner i) κ Val) / κ ≤ Val / κ := by
  have hclaim : ∀ S : Finset (Fin n), ∑ i, (v S - v (S \ G owner i)) ≤ v S :=
    fun S => claim_4_1 v hv hxos S owner
  have key : κ * ∑ S, totalCost owner c S * x S +
      ∑ i, (cdlpObj owner v c κ x - cdlpVal owner v c (A \ G owner i) κ Val) ≤ Val := by
    by_cases hcase : ∀ S i, 0 < x S → v (S \ G owner i) ≤ v S
    ·
      have hOPTi : ∀ i, ∑ S, (v (S \ G owner i) - κ * totalCost owner c (S \ G owner i)) * x S ≤
          cdlpVal owner v c (A \ G owner i) κ Val := by
        intro i
        have hfeas : IsCDLPFeasible v (A \ G owner i) Val (Bud_push (· \ G owner i) x) := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro T
            unfold Bud_push
            apply Finset.sum_nonneg
            intro S _
            split_ifs
            · exact hx.1.1 S
            · exact le_rfl
          · intro T hT
            unfold Bud_push
            apply Finset.sum_eq_zero
            intro S _
            split_ifs with h
            · apply hx.1.2.1
              intro hSA
              apply hT
              rw [← h]
              exact Finset.sdiff_subset_sdiff hSA le_rfl
            · rfl
          · rw [Bud_push_sum]
            refine le_trans (Finset.sum_le_sum fun S _ => ?_) hx.1.2.2.1
            rcases (hx.1.1 S).lt_or_eq with h | h
            · exact mul_le_mul_of_nonneg_right (hcase S i h) h.le
            · rw [← h]; simp
          · have := Bud_push_sum (· \ G owner i) x (fun _ => 1)
            simp only [one_mul] at this
            rw [this]
            exact hx.1.2.2.2
        have := Bud_le_cdlpVal owner v c (A \ G owner i) κ Val hfeas
        unfold cdlpObj at this
        rw [Bud_push_sum (· \ G owner i) x (fun T => v T - κ * totalCost owner c T)] at this
        exact this
      have step : ∀ i, cdlpObj owner v c κ x - cdlpVal owner v c (A \ G owner i) κ Val ≤
          ∑ S, ((v S - v (S \ G owner i)) * x S - κ * (c i (S ∩ G owner i) * x S)) := by
        intro i
        have h := hOPTi i
        have hsum : cdlpObj owner v c κ x -
            ∑ S, (v (S \ G owner i) - κ * totalCost owner c (S \ G owner i)) * x S =
            ∑ S, ((v S - v (S \ G owner i)) * x S - κ * (c i (S ∩ G owner i) * x S)) := by
          unfold cdlpObj
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro S _
          rw [Bud_totalCost_sdiff_G owner hc i S]
          ring
        linarith
      have hperS : ∀ S, ∑ i, ((v S - v (S \ G owner i)) * x S - κ * (c i (S ∩ G owner i) * x S))
          ≤ v S * x S - κ * (totalCost owner c S * x S) := by
        intro S
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        have := mul_le_mul_of_nonneg_right (hclaim S) (hx.1.1 S)
        unfold totalCost
        linarith
      calc κ * ∑ S, totalCost owner c S * x S +
            ∑ i, (cdlpObj owner v c κ x - cdlpVal owner v c (A \ G owner i) κ Val)
          ≤ κ * ∑ S, totalCost owner c S * x S + ∑ i, ∑ S,
              ((v S - v (S \ G owner i)) * x S - κ * (c i (S ∩ G owner i) * x S)) := by
            gcongr with i
            exact step i
        _ = κ * ∑ S, totalCost owner c S * x S + ∑ S, ∑ i,
              ((v S - v (S \ G owner i)) * x S - κ * (c i (S ∩ G owner i) * x S)) := by
            rw [Finset.sum_comm]
        _ ≤ κ * ∑ S, totalCost owner c S * x S + ∑ S,
              (v S * x S - κ * (totalCost owner c S * x S)) := by
            gcongr with S
            exact hperS S
        _ = ∑ S, v S * x S := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            ring
        _ ≤ Val := hx.1.2.2.1
    ·
      push Not at hcase
      obtain ⟨S0, i0, hxS0, hvlt⟩ := hcase
      have hS0A : S0 ⊆ A := by
        by_contra h
        have := hx.1.2.1 S0 h
        linarith
      set S' := S0 \ G owner i0 with hS'def
      have hS'A : S' ⊆ A := Finset.sdiff_subset.trans hS0A
      have hcS' : totalCost owner c S' ≤ totalCost owner c S0 :=
        Bud_totalCost_mono owner hc Finset.sdiff_subset
      have hd : 0 < v S' - v S0 := sub_pos.2 hvlt
      set Vs := ∑ S, v S * x S with hVsdef

      have hV : Vs = Val := by
        by_contra hne
        have hlt : Vs < Val := lt_of_le_of_ne hx.1.2.2.1 hne
        set ε := min (x S0) ((Val - Vs) / (v S' - v S0)) with hεdef
        have hε : 0 < ε := lt_min hxS0 (div_pos (sub_pos.2 hlt) hd)
        have hε1 : ε ≤ x S0 := min_le_left _ _
        have hε2 : ε * (v S' - v S0) ≤ Val - Vs := (le_div_iff₀ hd).1 (min_le_right _ _)
        have := Bud_perturb owner v c A κ Val hx (T := S0) (δ := 0) hS0A hS'A hS0A hε.le le_rfl
          hε1 hxS0.le (fun _ => by linarith) (by nlinarith)
        have e : ε * (v S' - κ * totalCost owner c S') - ε * (v S0 - κ * totalCost owner c S0) -
            0 * (v S0 - κ * totalCost owner c S0) =
            ε * (v S' - v S0) + ε * (κ * (totalCost owner c S0 - totalCost owner c S')) := by ring
        have p1 := mul_pos hε hd
        have p2 := mul_nonneg hε.le (mul_nonneg hκ.le (sub_nonneg.2 hcS'))
        linarith

      have hcost0 : ∀ T, 0 < x T → totalCost owner c T = 0 := by
        intro T hxT
        by_contra hne
        have hcT : 0 < totalCost owner c T :=
          lt_of_le_of_ne (Bud_totalCost_nonneg owner hc T) (Ne.symm hne)
        have hTA : T ⊆ A := by
          by_contra h
          have := hx.1.2.1 T h
          linarith
        rcases (hv.2 T).lt_or_eq with hvT | hvT
        · set r := (v S' - v S0) / v T with hrdef
          have hr : 0 < r := div_pos hd hvT
          have hrv : r * v T = v S' - v S0 := div_mul_cancel₀ _ hvT.ne'
          set ε := min (x S0 / (1 + r)) (x T / r) with hεdef
          have hε : 0 < ε := lt_min (div_pos hxS0 (by linarith)) (div_pos hxT hr)
          have hε1 : ε * (1 + r) ≤ x S0 := (le_div_iff₀ (by linarith)).1 (min_le_left _ _)
          have hε2 : ε * r ≤ x T := (le_div_iff₀ hr).1 (min_le_right _ _)
          have hεr : 0 ≤ ε * r := (mul_pos hε hr).le
          have e1 : ε * (1 + r) = ε + ε * r := by ring
          have e2 : ε * r * v T = ε * (v S' - v S0) := by rw [mul_assoc, hrv]
          have := Bud_perturb owner v c A κ Val hx (T := T) (δ := ε * r) hS0A hS'A hTA hε.le hεr
            (by linarith) hε2 (fun _ => by linarith) (by
              have : ε * v S' - ε * v S0 = ε * (v S' - v S0) := by ring
              linarith [hx.1.2.2.1])
          have e : ε * (v S' - κ * totalCost owner c S') - ε * (v S0 - κ * totalCost owner c S0) -
              ε * r * (v T - κ * totalCost owner c T) =
              ε * (κ * (totalCost owner c S0 - totalCost owner c S')) +
                ε * r * (κ * totalCost owner c T) +
                (ε * (v S' - v S0) - ε * r * v T) := by ring
          have p1 := mul_nonneg hε.le (mul_nonneg hκ.le (sub_nonneg.2 hcS'))
          have p2 := mul_pos (mul_pos hε hr) (mul_pos hκ hcT)
          linarith
        · have := Bud_perturb owner v c A κ Val hx (T := T) (ε := 0) (δ := x T) hS0A hS'A hTA
            le_rfl hxT.le hxS0.le le_rfl (fun h => by rw [h]; linarith) (by
              rw [← hvT]; linarith [hx.1.2.2.1])
          rw [← hvT] at this
          have p := mul_pos hxT (mul_pos hκ hcT)
          nlinarith
      have hE : ∑ S, totalCost owner c S * x S = 0 := by
        apply Finset.sum_eq_zero
        intro S _
        rcases (hx.1.1 S).lt_or_eq with h | h
        · rw [hcost0 S h, zero_mul]
        · rw [← h, mul_zero]
      have hOPT : cdlpObj owner v c κ x = Val := by
        unfold cdlpObj
        have : ∑ S, (v S - κ * totalCost owner c S) * x S =
            Vs - κ * ∑ S, totalCost owner c S * x S := by
          rw [hVsdef, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro S _
          ring
        rw [this, hE, hV]
        ring

      set Z := A.powerset.filter (fun S => totalCost owner c S = 0) with hZdef
      have hZne : Z.Nonempty :=
        ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset A, Bud_totalCost_empty owner hc⟩⟩
      obtain ⟨Smax, hSmaxZ, hmax⟩ := Finset.exists_max_image Z v hZne
      have hSmaxA : Smax ⊆ A := Finset.mem_powerset.1 (Finset.mem_filter.1 hSmaxZ).1
      have hSmaxc : totalCost owner c Smax = 0 := (Finset.mem_filter.1 hSmaxZ).2
      set W := v Smax with hWdef
      have hW0 : 0 ≤ W := hv.2 Smax
      have hVW : Val ≤ W := by
        rw [← hV, hVsdef]
        calc ∑ S, v S * x S ≤ ∑ S, W * x S := by
              apply Finset.sum_le_sum
              intro S _
              rcases (hx.1.1 S).lt_or_eq with h | h
              · apply mul_le_mul_of_nonneg_right _ h.le
                apply hmax
                have hSA : S ⊆ A := by
                  by_contra hh
                  have := hx.1.2.1 S hh
                  linarith
                exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSA, hcost0 S h⟩
              · rw [← h]; simp
          _ = W * ∑ S, x S := by rw [Finset.mul_sum]
          _ ≤ W * 1 := mul_le_mul_of_nonneg_left hx.1.2.2.2 hW0
          _ = W := mul_one W
      have hW : 0 < W := lt_of_lt_of_le hVal hVW
      have hsubZ : ∀ i, Smax \ G owner i ∈ Z := by
        intro i
        refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.sdiff_subset.trans hSmaxA), ?_⟩
        apply le_antisymm
        · rw [← hSmaxc]; exact Bud_totalCost_mono owner hc Finset.sdiff_subset
        · exact Bud_totalCost_nonneg owner hc _
      have hOPTi : ∀ i, Val / W * v (Smax \ G owner i) ≤
          cdlpVal owner v c (A \ G owner i) κ Val := by
        intro i
        have hvi : v (Smax \ G owner i) ≤ W := hmax _ (hsubZ i)
        have hci : totalCost owner c (Smax \ G owner i) = 0 := (Finset.mem_filter.1 (hsubZ i)).2
        have hq : 0 ≤ Val / W := div_nonneg hVal.le hW0
        have hfeas : IsCDLPFeasible v (A \ G owner i) Val
            (fun T => if T = Smax \ G owner i then Val / W else 0) := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro T
            beta_reduce
            split_ifs
            · exact hq
            · exact le_rfl
          · intro T hT
            beta_reduce
            rw [if_neg]
            rintro rfl
            exact hT (Finset.sdiff_subset_sdiff hSmaxA le_rfl)
          · simp only [mul_ite, mul_zero]
            rw [Finset.sum_ite_eq' Finset.univ]
            simp only [Finset.mem_univ, if_true]
            calc v (Smax \ G owner i) * (Val / W) ≤ W * (Val / W) :=
                  mul_le_mul_of_nonneg_right hvi hq
              _ = Val := by field_simp
          · rw [Finset.sum_ite_eq' Finset.univ]
            simp only [Finset.mem_univ, if_true]
            exact (div_le_one hW).2 hVW
        have := Bud_le_cdlpVal owner v c (A \ G owner i) κ Val hfeas
        unfold cdlpObj at this
        simp only [mul_ite, mul_zero] at this
        rw [Finset.sum_ite_eq' Finset.univ] at this
        simp only [Finset.mem_univ, if_true, hci, mul_zero, sub_zero] at this
        linarith
      rw [hE, hOPT, mul_zero, zero_add]
      calc ∑ i, (Val - cdlpVal owner v c (A \ G owner i) κ Val)
          ≤ ∑ i, (Val - Val / W * v (Smax \ G owner i)) := by
            gcongr with i
            exact hOPTi i
        _ = Val / W * ∑ i, (W - v (Smax \ G owner i)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            field_simp
        _ ≤ Val / W * W := mul_le_mul_of_nonneg_left (hclaim Smax) (div_nonneg hVal.le hW0)
        _ = Val := by field_simp
  have e : ∑ S, totalCost owner c S * x S +
      ∑ i, (cdlpObj owner v c κ x - cdlpVal owner v c (A \ G owner i) κ Val) / κ =
      (κ * ∑ S, totalCost owner c S * x S +
        ∑ i, (cdlpObj owner v c κ x - cdlpVal owner v c (A \ G owner i) κ Val)) / κ := by
    rw [← Finset.sum_div]
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right key hκ.le

theorem Val_le_fmax {α : Type*} {F : Finset α} {f : α → ℝ} {a : α} (ha : a ∈ F) : f a ≤ fmax F f := by
  unfold fmax
  rw [dif_pos ⟨a, ha⟩]
  exact Finset.le_sup' f ha

theorem Val_fmax_le {α : Type*} {F : Finset α} {f : α → ℝ} {b : ℝ} (hF : F.Nonempty)
    (h : ∀ a ∈ F, f a ≤ b) : fmax F f ≤ b := by
  unfold fmax
  rw [dif_pos hF]
  exact Finset.sup'_le hF f h

theorem Val_fmax_le' {α : Type*} {F : Finset α} {f : α → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ a ∈ F, f a ≤ b) : fmax F f ≤ b := by
  by_cases hF : F.Nonempty
  · exact Val_fmax_le hF h
  · unfold fmax; rw [dif_neg hF]; exact hb

theorem Val_exists_fmax {α : Type*} {F : Finset α} {f : α → ℝ} (hF : F.Nonempty) :
    ∃ a ∈ F, f a = fmax F f := by
  unfold fmax
  rw [dif_pos hF]
  obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_sup' hF f
  exact ⟨a, ha, h.symm⟩

theorem Val_fmin_le {α : Type*} {F : Finset α} {f : α → ℝ} {a : α} (ha : a ∈ F) : fmin F f ≤ f a := by
  unfold fmin
  rw [dif_pos ⟨a, ha⟩]
  exact Finset.inf'_le f ha

theorem Val_le_fmin {α : Type*} {F : Finset α} {f : α → ℝ} {b : ℝ} (hF : F.Nonempty)
    (h : ∀ a ∈ F, b ≤ f a) : b ≤ fmin F f := by
  unfold fmin
  rw [dif_pos hF]
  exact Finset.le_inf' hF f h

section costs
variable {n k : ℕ} (owner : Fin n → Fin k)

theorem Val_costfn_nonneg {i : Fin k} {c : CostFn n} (hc : IsCostFn owner i c) (S : Finset (Fin n)) :
    0 ≤ c S := by
  have := hc.2.2 ∅ S (Finset.empty_subset S)
  rw [hc.2.1] at this
  exact this

theorem Val_totalCost_nonneg {c : Profile n k} (hc : ∀ i, IsCostFn owner i (c i)) (S : Finset (Fin n)) :
    0 ≤ totalCost owner c S :=
  Finset.sum_nonneg (fun i _ => Val_costfn_nonneg owner (hc i) _)

theorem Val_totalCost_mono {c : Profile n k} (hc : ∀ i, IsCostFn owner i (c i)) {S T : Finset (Fin n)}
    (h : S ⊆ T) : totalCost owner c S ≤ totalCost owner c T :=
  Finset.sum_le_sum (fun i _ => (hc i).2.2 _ _ (Finset.inter_subset_inter_right h))

end costs

theorem Val_card_filter_comp_invol {α : Type*} [Fintype α] (σ : α → α) (hσ : ∀ x, σ (σ x) = x)
    (P : α → Prop) [DecidablePred P] :
    (univ.filter (fun x => P (σ x))).card = (univ.filter P).card := by
  apply Finset.card_bij' (fun x _ => σ x) (fun x _ => σ x)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [hσ]; exact ha
  · intro a _; exact hσ a
  · intro a _; exact hσ a

theorem Val_card_half_of_invol {α : Type*} [Fintype α] [DecidableEq α] (σ : α → α) (hσ : ∀ x, σ (σ x) = x)
    (P : α → Prop) [DecidablePred P] (h : ∀ x, P x ∨ P (σ x)) :
    Fintype.card α ≤ 2 * (univ.filter P).card := by
  have h1 : (univ : Finset α) ⊆ univ.filter P ∪ univ.filter (fun x => P (σ x)) := by
    intro x _
    rcases h x with hx | hx
    · exact Finset.mem_union_left _ (by simp [hx])
    · exact Finset.mem_union_right _ (by simp [hx])
  calc Fintype.card α = (univ : Finset α).card := rfl
    _ ≤ (univ.filter P ∪ univ.filter (fun x => P (σ x))).card := Finset.card_le_card h1
    _ ≤ (univ.filter P).card + (univ.filter (fun x => P (σ x))).card := Finset.card_union_le _ _
    _ = 2 * (univ.filter P).card := by rw [Val_card_filter_comp_invol σ hσ P]; ring

theorem Val_card_split (k : ℕ) : Fintype.card (Split k) = 2 ^ k := by
  simp [Split]

section l42
variable {n k : ℕ} (owner : Fin n → Fin k)

def Val_pref (S : Finset (Fin n)) (j : ℕ) : Finset (Fin n) := S.filter (fun e => (owner e : ℕ) < j)

theorem Val_lemma42a_mono (hk : 0 < k) (g : Finset (Fin n) → ℝ)
    (hg0 : g ∅ = 0) (hgnn : ∀ S, 0 ≤ g S) (hsub : IsSubadditive g) (hmono : IsMonotone g)
    (S : Finset (Fin n)) :
    2 ^ k ≤ 2 * (univ.filter (fun ω : Split k => vMinusOne owner g S / 4 ≤ g (S ∩ U2 owner ω) ∧
        vMinusOne owner g S / 4 ≤ g (S ∩ U1 owner ω))).card := by
  classical
  set m := vMinusOne owner g S with hm
  by_cases hm0 : m ≤ 0
  · have : (univ.filter (fun ω : Split k => m / 4 ≤ g (S ∩ U2 owner ω) ∧
        m / 4 ≤ g (S ∩ U1 owner ω))) = univ := by
      apply Finset.filter_true_of_mem
      intro ω _
      exact ⟨by linarith [hgnn (S ∩ U2 owner ω)], by linarith [hgnn (S ∩ U1 owner ω)]⟩
    rw [this, Finset.card_univ, Val_card_split]
    omega
  push Not at hm0

  have hQk : m / 2 ≤ g (Val_pref owner S k) := by
    have hpk : Val_pref owner S k = S := by
      unfold Val_pref; apply Finset.filter_true_of_mem; intro e _; exact (owner e).2
    rw [hpk]
    have h1 : m ≤ g (S \ G owner ⟨0, hk⟩) := by
      rw [hm]; unfold vMinusOne
      exact Val_fmin_le (f := fun i => g (S \ G owner i)) (Finset.mem_univ _)
    have h2 := hmono _ _ (Finset.sdiff_subset (s := S) (t := G owner ⟨0, hk⟩))
    linarith
  have hex : ∃ j, m / 2 ≤ g (Val_pref owner S j) := ⟨k, hQk⟩
  set j := Nat.find hex with hj
  have hjQ : m / 2 ≤ g (Val_pref owner S j) := Nat.find_spec hex
  have hjk : j ≤ k := Nat.find_min' hex hQk
  have hj0 : j ≠ 0 := by
    intro h0
    have : Val_pref owner S 0 = ∅ := by
      unfold Val_pref; apply Finset.filter_false_of_mem; intro e _; omega
    rw [h0, this, hg0] at hjQ
    linarith
  have hjm : g (Val_pref owner S (j - 1)) < m / 2 := by
    have := Nat.find_min hex (show j - 1 < j by omega)
    push Not at this; exact this
  set ℓ : Fin k := ⟨j - 1, by omega⟩
  set A1 := Val_pref owner S j
  set A2 := S \ Val_pref owner S j
  have hA2 : m / 2 < g A2 := by
    have h1 : m ≤ g (S \ G owner ℓ) := by
      rw [hm]; unfold vMinusOne
      exact Val_fmin_le (f := fun i => g (S \ G owner i)) (Finset.mem_univ _)
    have h2 : S \ G owner ℓ ⊆ Val_pref owner S (j - 1) ∪ A2 := by
      intro e he
      simp only [Finset.mem_sdiff, G, Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp only [A2, Val_pref, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
      by_cases hlt : (owner e : ℕ) < j - 1
      · left; exact ⟨he.1, hlt⟩
      · right
        refine ⟨he.1, fun h => he.2 ?_⟩
        apply Fin.ext
        simp only [ℓ]
        omega
    have h3 := hmono _ _ h2
    have h4 := hsub (Val_pref owner S (j - 1)) A2
    linarith

  set φ : Split k → Split k := fun ω i => if (i : ℕ) < j then !ω i else ω i
  have hφ : ∀ ω, φ (φ ω) = ω := by
    intro ω; funext i; simp only [φ]; split_ifs <;> simp
  have hA1sub : A1 ⊆ S := Finset.filter_subset _ _
  have hA2sub : A2 ⊆ S := Finset.sdiff_subset
  have eA1 : ∀ ω, A1 ∩ U2 owner (φ ω) = A1 ∩ U1 owner ω := by
    intro ω; ext e
    simp only [A1, Val_pref, U1, U2, φ, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [if_pos h2] at h3; exact ⟨⟨h1, h2⟩, by simpa using h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [if_pos h2]; exact ⟨⟨h1, h2⟩, by simpa using h3⟩
  have eA1' : ∀ ω, A1 ∩ U1 owner (φ ω) = A1 ∩ U2 owner ω := by
    intro ω
    have := eA1 (φ ω)
    rw [hφ] at this
    exact this.symm
  have eA2 : ∀ ω, A2 ∩ U2 owner (φ ω) = A2 ∩ U2 owner ω := by
    intro ω; ext e
    simp only [A2, Val_pref, U2, φ, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and, not_and, not_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [if_neg (by have := h2 h1; omega)] at h3; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [if_neg (by have := h2 h1; omega)]; exact ⟨⟨h1, h2⟩, h3⟩
  have eA2' : ∀ ω, A2 ∩ U1 owner (φ ω) = A2 ∩ U1 owner ω := by
    intro ω; ext e
    simp only [A2, Val_pref, U1, φ, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and, not_and, not_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [if_neg (by have := h2 h1; omega)] at h3; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [if_neg (by have := h2 h1; omega)]; exact ⟨⟨h1, h2⟩, h3⟩
  have split_le : ∀ (A : Finset (Fin n)) (ω : Split k),
      g A ≤ g (A ∩ U1 owner ω) + g (A ∩ U2 owner ω) := by
    intro A ω
    have : A = (A ∩ U1 owner ω) ∪ (A ∩ U2 owner ω) := by
      ext e
      simp only [U1, U2, Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and]
      cases ω (owner e) <;> simp
    conv_lhs => rw [this]
    exact hsub _ _
  have mono_inter : ∀ (A : Finset (Fin n)) (U : Finset (Fin n)), A ⊆ S → g (A ∩ U) ≤ g (S ∩ U) :=
    fun A U hA => hmono _ _ (Finset.inter_subset_inter_right hA)
  have key : ∀ ω : Split k, (m / 4 ≤ g (S ∩ U2 owner ω) ∧ m / 4 ≤ g (S ∩ U1 owner ω)) ∨
      (m / 4 ≤ g (S ∩ U2 owner (φ ω)) ∧ m / 4 ≤ g (S ∩ U1 owner (φ ω))) := by
    intro ω
    have s1 := split_le A1 ω
    have s2 := split_le A2 ω
    have u1 := mono_inter A1 (U1 owner ω) hA1sub
    have u2 := mono_inter A1 (U2 owner ω) hA1sub
    have u3 := mono_inter A2 (U1 owner ω) hA2sub
    have u4 := mono_inter A2 (U2 owner ω) hA2sub
    have v1 := mono_inter A1 (U1 owner (φ ω)) hA1sub
    have v2 := mono_inter A1 (U2 owner (φ ω)) hA1sub
    have v3 := mono_inter A2 (U1 owner (φ ω)) hA2sub
    have v4 := mono_inter A2 (U2 owner (φ ω)) hA2sub
    rw [eA1 ω] at v2
    rw [eA1' ω] at v1
    rw [eA2 ω] at v4
    rw [eA2' ω] at v3
    by_cases b1 : m / 4 ≤ g (A1 ∩ U2 owner ω)
    · by_cases b2 : m / 4 ≤ g (A2 ∩ U1 owner ω)
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    · by_cases b2 : m / 4 ≤ g (A2 ∩ U1 owner ω)
      · right; constructor <;> linarith
      · left; constructor <;> linarith
  have := Val_card_half_of_invol φ hφ
    (fun ω : Split k => m / 4 ≤ g (S ∩ U2 owner ω) ∧ m / 4 ≤ g (S ∩ U1 owner ω)) key
  rw [Val_card_split] at this
  exact this

end l42

theorem Val_card_le_two_mul_of_invol {α : Type*} [Fintype α] [DecidableEq α] (σ : α → α)
    (hσ : ∀ x, σ (σ x) = x) (Q P : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, Q x → P x ∨ P (σ x)) :
    (univ.filter Q).card ≤ 2 * (univ.filter P).card := by
  have h1 : univ.filter Q ⊆ univ.filter P ∪ univ.filter (fun x => P (σ x)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases h x hx with hx | hx
    · exact Finset.mem_union_left _ (by simp [hx])
    · exact Finset.mem_union_right _ (by simp [hx])
  calc (univ.filter Q).card
      ≤ (univ.filter P ∪ univ.filter (fun x => P (σ x))).card := Finset.card_le_card h1
    _ ≤ (univ.filter P).card + (univ.filter (fun x => P (σ x))).card := Finset.card_union_le _ _
    _ = 2 * (univ.filter P).card := by rw [Val_card_filter_comp_invol σ hσ P]; ring

section compl
variable {n k : ℕ} (owner : Fin n → Fin k)

theorem Val_U1_compl (ω : Split k) : U1 owner (fun i => !ω i) = U2 owner ω := by
  ext e; simp [U1, U2]

theorem Val_U2_compl (ω : Split k) : U2 owner (fun i => !ω i) = U1 owner ω := by
  ext e; simp [U1, U2]

end compl

section vh
variable {n : ℕ}

theorem Val_vh_ge (v : Finset (Fin n) → ℝ) (S : Finset (Fin n)) : v S ≤ fmax S.powerset v :=
  Val_le_fmax (Finset.mem_powerset_self S)

theorem Val_vh_mono (v : Finset (Fin n) → ℝ) : IsMonotone (fun S => fmax S.powerset v) := by
  intro S T hST
  apply Val_fmax_le ⟨∅, Finset.empty_mem_powerset S⟩
  intro a ha
  exact Val_le_fmax (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp ha).trans hST))

theorem Val_vh_empty (v : Finset (Fin n) → ℝ) (hv : IsValuation v) :
    fmax (∅ : Finset (Fin n)).powerset v = 0 := by
  rw [Finset.powerset_empty]
  unfold fmax
  rw [dif_pos (Finset.singleton_nonempty _)]
  simp [hv.1]

theorem Val_vh_nonneg (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (S : Finset (Fin n)) :
    0 ≤ fmax S.powerset v :=
  (hv.2 S).trans (Val_vh_ge v S)

theorem Val_vh_subadd (v : Finset (Fin n) → ℝ) (hxos : CompDesignBFM.IsXOS v) :
    IsSubadditive (fun S => fmax S.powerset v) := by
  intro S T
  obtain ⟨I, hI⟩ := hxos
  apply Val_fmax_le ⟨∅, Finset.empty_mem_powerset _⟩
  intro T' hT'
  rw [Finset.mem_powerset] at hT'
  obtain ⟨a, ha, hav⟩ := (hI T').1
  have h1 : ∑ i ∈ T' ∩ S, a i ≤ v (T' ∩ S) := (hI (T' ∩ S)).2 ⟨a, ha, rfl⟩
  have h2 : ∑ i ∈ T' \ S, a i ≤ v (T' \ S) := (hI (T' \ S)).2 ⟨a, ha, rfl⟩
  have h3 : v (T' ∩ S) ≤ fmax S.powerset v :=
    Val_le_fmax (Finset.mem_powerset.mpr Finset.inter_subset_right)
  have h4 : v (T' \ S) ≤ fmax T.powerset v := by
    apply Val_le_fmax
    rw [Finset.mem_powerset]
    intro e he
    rw [Finset.mem_sdiff] at he
    rcases Finset.mem_union.mp (hT' he.1) with h | h
    · exact absurd h he.2
    · exact h
  have h5 := Finset.sum_inter_add_sum_sdiff T' S a
  simp only at hav ⊢
  linarith

theorem Val_vMinusOne_le {k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k)
    {f g : Finset (Fin n) → ℝ} (h : ∀ S, f S ≤ g S) (O : Finset (Fin n)) :
    vMinusOne owner f O ≤ vMinusOne owner g O := by
  unfold vMinusOne
  apply Val_le_fmin ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  intro i _
  exact (Val_fmin_le (f := fun i => f (O \ G owner i)) (Finset.mem_univ i)).trans (h _)

end vh

section lp
variable {n k : ℕ} (owner : Fin n → Fin k)

theorem Val_feas_le_one {B : ℝ} {c : Profile n k} {A : Finset (Fin n)}
    {x : Finset (Fin n) → ℝ} (hx : IsBFLPFeasible owner B c A x) (S : Finset (Fin n)) :
    x S ≤ 1 :=
  (Finset.single_le_sum (fun T _ => hx.1 T) (Finset.mem_univ S)).trans hx.2.2.2

theorem Val_lp_bdd (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (B : ℝ) (c : Profile n k)
    (A : Finset (Fin n)) :
    BddAbove ((fun x : Finset (Fin n) → ℝ => ∑ S, v S * x S) ''
      {x | IsBFLPFeasible owner B c A x}) := by
  refine ⟨∑ S, v S, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  apply Finset.sum_le_sum
  intro S _
  exact mul_le_of_le_one_right (hv.2 S) (Val_feas_le_one owner hx S)

theorem Val_le_lpStar (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (B : ℝ) (c : Profile n k)
    (A T : Finset (Fin n)) (hTA : T ⊆ A) (hTc : totalCost owner c T ≤ B) :
    v T ≤ lpStar owner v B c A := by
  apply le_csSup (Val_lp_bdd owner v hv B c A)
  refine ⟨fun S => if S = T then 1 else 0, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro S; dsimp only; split_ifs <;> norm_num
    · intro S hS
      dsimp only
      rw [if_neg]
      rintro rfl
      exact hS hTA
    · simp [hTc]
    · simp
  · simp

theorem Val_lpStar_attained (v : Finset (Fin n) → ℝ) (B : ℝ) (hB : 0 ≤ B) (c : Profile n k)
    (A : Finset (Fin n)) :
    ∃ x, IsBFLPFeasible owner B c A x ∧ ∑ S, v S * x S = lpStar owner v B c A := by
  set K := {x : Finset (Fin n) → ℝ | IsBFLPFeasible owner B c A x} with hK
  have hclosed : IsClosed K := by
    have e : K = ((⋂ S, {x : Finset (Fin n) → ℝ | 0 ≤ x S}) ∩
        (⋂ S, {x : Finset (Fin n) → ℝ | ¬ S ⊆ A → x S = 0})) ∩
        ({x : Finset (Fin n) → ℝ | ∑ S, totalCost owner c S * x S ≤ B} ∩
          {x : Finset (Fin n) → ℝ | ∑ S, x S ≤ 1}) := by
      ext x
      simp only [hK, IsBFLPFeasible, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      tauto
    rw [e]
    refine ((isClosed_iInter fun S => isClosed_le continuous_const (continuous_apply S)).inter
      (isClosed_iInter fun S => ?_)).inter
      ((isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const))
    by_cases hS : S ⊆ A
    · simp [hS]
    · simp only [hS, not_false_eq_true, forall_const]
      exact isClosed_eq (continuous_apply S) continuous_const
  have hsub : K ⊆ Set.Icc 0 1 := by
    intro x hx
    exact ⟨fun S => hx.1 S, fun S => Val_feas_le_one owner hx S⟩
  have hcpt : IsCompact K := isCompact_Icc.of_isClosed_subset hclosed hsub
  have hne : K.Nonempty := ⟨0, by simp [hK, IsBFLPFeasible, hB]⟩
  obtain ⟨x0, hx0, hmax⟩ := hcpt.exists_isMaxOn hne
    (f := fun x : Finset (Fin n) → ℝ => ∑ S, v S * x S) (by fun_prop)
  refine ⟨x0, hx0, ?_⟩
  unfold lpStar
  symm
  apply IsGreatest.csSup_eq
  exact ⟨⟨x0, hx0, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmax hx⟩

end lp

theorem value_47 {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (hv : IsValuation v)
    (hxos : CompDesignBFM.IsXOS v) (B : ℝ) (hB : 0 < B)
    (xsel : Split k → Profile n k → Finset (Fin n) → ℝ) (hxsel : IsBFInExpSel owner C v B (1 / 2) xsel)
    (c : Profile n k) (hc : InClass C c) :
    optBench owner v B c / 64 ≤ ∑ T, bfInExpProb owner v B xsel c T * v T := by
  classical
  have hcf : ∀ i, IsCostFn owner i (c i) := fun i => hC i _ (hc i)
  have hcost0 : totalCost owner c ∅ = 0 := by
    unfold totalCost; simp [(hcf _).2.1]

  set W : Split k → ℝ := fun ω =>
    if 0 < lpV1 owner v B c ω then ∑ S, xsel ω c S * v S else 0 with hWdef
  have hexp : ∑ T, bfInExpProb owner v B xsel c T * v T = (1 / 2 ^ k) * ∑ ω : Split k, W ω := by
    unfold bfInExpProb
    simp_rw [mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro ω _
    simp only [hWdef]
    split_ifs with h
    · simp [add_mul, Finset.sum_add_distrib, hv.1]
    · simp [hv.1]
  have hWnn : ∀ ω, 0 ≤ W ω := by
    intro ω
    simp only [hWdef]
    split_ifs with h
    · exact Finset.sum_nonneg (fun S _ => mul_nonneg ((hxsel ω c hc h).1.1 S) (hv.2 S))
    · exact le_rfl
  have hk2 : (0 : ℝ) < 2 ^ k := by positivity
  set OPT := optBench owner v B c with hOPT
  by_cases hOPT0 : OPT ≤ 0
  · rw [hexp]
    have : 0 ≤ 1 / 2 ^ k * ∑ ω : Split k, W ω :=
      mul_nonneg (by positivity) (Finset.sum_nonneg (fun ω _ => hWnn ω))
    linarith
  push Not at hOPT0

  set vh : Finset (Fin n) → ℝ := fun S => fmax S.powerset v with hvh
  obtain ⟨O, hOmem, hOv⟩ := Val_exists_fmax (f := vMinusOne owner v)
    (F := univ.filter (fun S => totalCost owner c S ≤ B)) ⟨∅, by simp [hcost0, hB.le]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hOmem
  have hOPTle : OPT ≤ vMinusOne owner vh O := by
    rw [hOPT]; unfold optBench; rw [← hOv]
    exact Val_vMinusOne_le hk owner (fun S => Val_vh_ge v S) O

  have hvhLP : ∀ A : Finset (Fin n), vh (O ∩ A) ≤ lpStar owner v B c A := by
    intro A
    obtain ⟨T, hT, hTv⟩ := Val_exists_fmax (f := v) (F := (O ∩ A).powerset)
      ⟨∅, Finset.empty_mem_powerset _⟩
    rw [Finset.mem_powerset] at hT
    simp only [hvh]
    rw [← hTv]
    exact Val_le_lpStar owner v hv B c A T (hT.trans Finset.inter_subset_right)
      ((Val_totalCost_mono owner hcf (hT.trans Finset.inter_subset_left)).trans hOmem)

  set Γ : Split k → Prop := fun ω => vMinusOne owner vh O / 4 ≤ vh (O ∩ U2 owner ω) ∧
    vMinusOne owner vh O / 4 ≤ vh (O ∩ U1 owner ω) with hΓ
  set E : Split k → Prop := fun ω => Γ ω ∧
    lpStar owner v B c (U1 owner ω) ≤ lpStar owner v B c (U2 owner ω) with hE
  have hc1 : 2 ^ k ≤ 2 * (univ.filter Γ).card :=
    Val_lemma42a_mono owner hk vh (Val_vh_empty v hv) (Val_vh_nonneg v hv) (Val_vh_subadd v hxos)
      (Val_vh_mono v) O
  have hc2 : (univ.filter Γ).card ≤ 2 * (univ.filter E).card := by
    apply Val_card_le_two_mul_of_invol (fun ω i => !ω i) (by intro ω; funext i; simp)
    intro ω hΓω
    rcases le_total (lpStar owner v B c (U1 owner ω)) (lpStar owner v B c (U2 owner ω)) with h | h
    · left; exact ⟨hΓω, h⟩
    · right
      refine ⟨?_, ?_⟩
      · show _ ∧ _
        rw [Val_U1_compl, Val_U2_compl]; exact ⟨hΓω.2, hΓω.1⟩
      · show lpStar owner v B c (U1 owner (fun i => !ω i)) ≤
          lpStar owner v B c (U2 owner (fun i => !ω i))
        rw [Val_U1_compl, Val_U2_compl]; exact h
  have hcount : (2 ^ k : ℝ) ≤ 4 * ((univ.filter E).card : ℝ) := by
    have : 2 ^ k ≤ 4 * (univ.filter E).card := by omega
    exact_mod_cast this

  have hgood : ∀ ω, E ω → OPT / 16 ≤ W ω := by
    intro ω hEω
    obtain ⟨hΓω, hL⟩ := hEω
    set V1 := lpV1 owner v B c ω with hV1def
    have hV1eq : V1 = lpStar owner v B c (U1 owner ω) := rfl
    have hV1lb : OPT / 4 ≤ V1 := by
      have := hvhLP (U1 owner ω)
      have := hΓω.2
      rw [hV1eq]; linarith
    have hV1pos : 0 < V1 := by linarith
    set L := lpStar owner v B c (U2 owner ω) with hLdef
    have hV1L : V1 ≤ L := by rw [hV1eq]; exact hL
    have hLpos : 0 < L := lt_of_lt_of_le hV1pos hV1L
    obtain ⟨x2, hx2, hx2v⟩ := Val_lpStar_attained owner v B hB.le c (U2 owner ω)
    rw [← hLdef] at hx2v
    have hopt := hxsel ω c hc hV1pos
    rw [← hV1def] at hopt
    set κ := 1 / 2 * V1 / B with hκ
    set r := 1 / 2 * V1 / L with hr
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := by rw [hr, div_le_one hLpos]; linarith
    have hκ0 : 0 ≤ κ := by positivity
    set x' : Finset (Fin n) → ℝ := fun S => r * x2 S with hx'
    have hsumv : ∑ S, v S * x' S = r * ∑ S, v S * x2 S := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S _; simp only [hx']; ring
    have hfeas : IsCDLPFeasible v (U2 owner ω) (1 / 2 * V1) x' := by
      refine ⟨fun S => mul_nonneg hr0 (hx2.1 S), fun S hS => by simp [hx', hx2.2.1 S hS], ?_, ?_⟩
      · rw [hsumv, hx2v, hr]; field_simp; rfl
      · have : ∑ S, x' S = r * ∑ S, x2 S := by rw [Finset.mul_sum]
        rw [this]
        calc r * ∑ S, x2 S ≤ r * 1 := mul_le_mul_of_nonneg_left hx2.2.2.2 hr0
          _ ≤ 1 := by linarith
    have hobj' : cdlpObj owner v c κ x' = r * ∑ S, v S * x2 S -
        r * κ * ∑ S, totalCost owner c S * x2 S := by
      unfold cdlpObj
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro S _; simp only [hx']; ring
    have hcostx2 : r * κ * ∑ S, totalCost owner c S * x2 S ≤ r * κ * B :=
      mul_le_mul_of_nonneg_left hx2.2.2.1 (mul_nonneg hr0 hκ0)
    have hrL : r * L = V1 / 2 := by rw [hr]; field_simp
    have hrkB : r * κ * B = V1 * V1 / (4 * L) := by rw [hr, hκ]; field_simp; ring
    have hsq : V1 * V1 / (4 * L) ≤ V1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hobjx' : V1 / 4 ≤ cdlpObj owner v c κ x' := by
      rw [hobj', hx2v]; linarith
    have hobjsel := hopt.2 x' hfeas
    have hselobj : cdlpObj owner v c κ (xsel ω c) ≤ ∑ S, xsel ω c S * v S := by
      unfold cdlpObj
      apply Finset.sum_le_sum; intro S _
      have h1 := (hopt.1).1 S
      have h2 := Val_totalCost_nonneg owner hcf S
      nlinarith [mul_nonneg (mul_nonneg hκ0 h2) h1]
    have hW : W ω = ∑ S, xsel ω c S * v S := by
      simp only [hWdef]; rw [if_pos hV1pos]
    rw [hW]
    linarith

  have hsum : ((univ.filter E).card : ℝ) * (OPT / 16) ≤ ∑ ω : Split k, W ω := by
    calc ((univ.filter E).card : ℝ) * (OPT / 16) = ∑ ω ∈ univ.filter E, OPT / 16 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ univ.filter E, W ω := by
          apply Finset.sum_le_sum; intro ω hω
          exact hgood ω (Finset.mem_filter.mp hω).2
      _ ≤ ∑ ω : Split k, W ω :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun ω _ _ => hWnn ω)
  rw [hexp]
  have h1 : (2 ^ k : ℝ) * (OPT / 64) ≤ ∑ ω : Split k, W ω := by
    have : (2 ^ k : ℝ) * (OPT / 64) ≤ ((univ.filter E).card : ℝ) * (OPT / 16) := by
      nlinarith
    linarith
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hk2]
  linarith

section costs
variable {n k : ℕ} (owner : Fin n → Fin k)

theorem costfn_nonneg {i : Fin k} {c : CostFn n} (hc : IsCostFn owner i c) (S : Finset (Fin n)) :
    0 ≤ c S := by
  have := hc.2.2 ∅ S (Finset.empty_subset S)
  rw [hc.2.1] at this
  exact this

theorem totalCost_nonneg {c : Profile n k} (hc : ∀ i, IsCostFn owner i (c i)) (S : Finset (Fin n)) :
    0 ≤ totalCost owner c S :=
  Finset.sum_nonneg (fun i _ => costfn_nonneg owner (hc i) _)

theorem totalCost_mono {c : Profile n k} (hc : ∀ i, IsCostFn owner i (c i)) {S T : Finset (Fin n)}
    (h : S ⊆ T) : totalCost owner c S ≤ totalCost owner c T :=
  Finset.sum_le_sum (fun i _ => (hc i).2.2 _ _ (Finset.inter_subset_inter_right h))

theorem G_disj {i j : Fin k} (h : i ≠ j) : Disjoint (G owner i) (G owner j) := by
  rw [Finset.disjoint_left]
  intro e hi hj
  simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact h (hi.symm.trans hj)

theorem inter_G_of_subset {i j : Fin k} (hij : j ≠ i) {S : Finset (Fin n)} (hS : S ⊆ G owner i) :
    S ∩ G owner j = ∅ := by
  rw [← Finset.disjoint_iff_inter_eq_empty]
  exact Finset.disjoint_of_subset_left hS (G_disj owner (Ne.symm hij))

theorem totalCost_of_subset_G {c : Profile n k} (hc : ∀ i, IsCostFn owner i (c i)) {i : Fin k}
    {S : Finset (Fin n)} (hS : S ⊆ G owner i) : totalCost owner c S = c i S := by
  unfold totalCost
  rw [Finset.sum_eq_single i]
  · rw [Finset.inter_eq_left.mpr hS]
  · intro j _ hj
    rw [inter_G_of_subset owner hj hS, (hc j).2.1]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem totalCost_sdiff_G {c : Profile n k} (hc : ∀ i, IsCostFn owner i (c i)) (i : Fin k)
    (S : Finset (Fin n)) :
    totalCost owner c S = totalCost owner c (S \ G owner i) + c i (S ∩ G owner i) := by
  unfold totalCost
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h1 : (S \ G owner i) ∩ G owner i = ∅ := by
    ext e; simp
  rw [h1, (hc i).2.1, zero_add, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  congr 1
  ext e
  simp only [Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, ?_⟩, h2⟩
    intro h3
    exact Finset.disjoint_left.mp (G_disj owner hji) h2 h3
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩

theorem totalCost_update_of_disj {c : Profile n k} (hc : ∀ i, IsCostFn owner i (c i)) {i : Fin k}
    {ci' : CostFn n} (hci' : IsCostFn owner i ci') {T : Finset (Fin n)} (hT : T ∩ G owner i = ∅) :
    totalCost owner (Function.update c i ci') T = totalCost owner c T := by
  unfold totalCost
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    rw [hT, hci'.2.1, (hc j).2.1]
  · simp only [Function.update_of_ne hj]

end costs

theorem U2_inter_G_of_false {n k : ℕ} (owner : Fin n → Fin k) (ω : Split k) {i : Fin k}
    (hi : ω i = false) : U2 owner ω ∩ G owner i = ∅ := by
  ext e
  simp only [U2, G, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_and]
  intro h1 h2
  rw [h2, hi] at h1
  exact Bool.false_ne_true h1

theorem U1_inter_G_of_true {n k : ℕ} (owner : Fin n → Fin k) (ω : Split k) {i : Fin k}
    (hi : ω i = true) : U1 owner ω ∩ G owner i = ∅ := by
  ext e
  simp only [U1, G, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_and]
  intro h1 h2
  rw [h2, hi] at h1
  exact absurd h1 (by decide)

end MchG_T47

namespace MchG_T47
open MultidimBFM

section cdlp
variable {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ)

theorem feas_le_one {A : Finset (Fin n)} {Val : ℝ} {y : Finset (Fin n) → ℝ}
    (hy : IsCDLPFeasible v A Val y) (S : Finset (Fin n)) : y S ≤ 1 :=
  (Finset.single_le_sum (fun T _ => hy.1 T) (Finset.mem_univ S)).trans hy.2.2.2

theorem cdlp_bdd (c : Profile n k) (A : Finset (Fin n)) (κ Val : ℝ) :
    BddAbove ((fun y => cdlpObj owner v c κ y) '' {y | IsCDLPFeasible v A Val y}) := by
  refine ⟨∑ S, |v S - κ * totalCost owner c S|, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  unfold cdlpObj
  apply Finset.sum_le_sum
  intro S _
  have h0 := hy.1 S
  have h1 := feas_le_one v hy S
  calc (v S - κ * totalCost owner c S) * y S ≤ |v S - κ * totalCost owner c S| * y S :=
        mul_le_mul_of_nonneg_right (le_abs_self _) h0
    _ ≤ |v S - κ * totalCost owner c S| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = _ := mul_one _

theorem le_cdlpVal (c : Profile n k) {A : Finset (Fin n)} {κ Val : ℝ} {y : Finset (Fin n) → ℝ}
    (hy : IsCDLPFeasible v A Val y) : cdlpObj owner v c κ y ≤ cdlpVal owner v c A κ Val :=
  le_csSup (cdlp_bdd owner v c A κ Val) ⟨y, hy, rfl⟩

theorem cdlpVal_le_of_opt (c : Profile n k) {A A' : Finset (Fin n)} (hA : A' ⊆ A) {κ Val : ℝ}
    (hVal : 0 ≤ Val) {x : Finset (Fin n) → ℝ} (hx : IsCDLPOptimal owner v c A κ Val x) :
    cdlpVal owner v c A' κ Val ≤ cdlpObj owner v c κ x := by
  apply csSup_le
  · refine ⟨_, ⟨fun _ => 0, ?_, rfl⟩⟩
    refine ⟨fun _ => le_rfl, fun _ _ => rfl, ?_, ?_⟩ <;> simp [hVal]
  · rintro _ ⟨y, hy, rfl⟩
    apply hx.2
    refine ⟨hy.1, fun S hS => hy.2.1 S (fun h => hS (h.trans hA)), hy.2.2.1, hy.2.2.2⟩

end cdlp

section mech
variable {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
  (xsel : Split k → Profile n k → Finset (Fin n) → ℝ)

noncomputable def kap (c : Profile n k) (ω : Split k) : ℝ := 1 / 2 * lpV1 owner v B c ω / B

noncomputable def cap (c : Profile n k) (ω : Split k) : ℝ := 1 / 2 * lpV1 owner v B c ω

noncomputable def surplus (ω : Split k) (c : Profile n k) (i : Fin k) : ℝ :=
  if 0 < lpV1 owner v B c ω then
    (cdlpObj owner v c (kap owner v B c ω) (xsel ω c) -
      cdlpVal owner v c (U2 owner ω \ G owner i) (kap owner v B c ω) (cap owner v B c ω)) /
      kap owner v B c ω
  else 0

noncomputable def Qs (c : Profile n k) (i : Fin k) : ℝ :=
  (1 / 2 ^ k) * ∑ ω : Split k, surplus owner v B xsel ω c i

noncomputable def Pw (c : Profile n k) (i : Fin k) : ℝ :=
  ∑ T, bfInExpProb owner v B xsel c T * (if T ∩ G owner i = ∅ then 0 else 1)

noncomputable def pay47 (c : Profile n k) (T : Finset (Fin n)) (i : Fin k) : ℝ :=
  c i (T ∩ G owner i) + (if T ∩ G owner i = ∅ then 0 else
    (if 0 < Pw owner v B xsel c i then Qs owner v B xsel c i / Pw owner v B xsel c i else 0))

theorem prob_eq (c : Profile n k) (T : Finset (Fin n)) :
    bfInExpProb owner v B xsel c T =
      (1 / 2 ^ k) * ∑ ω : Split k, bfInExpCondProb owner v B xsel ω c T := rfl

theorem condsum (ω : Split k) (c : Profile n k) (f : Finset (Fin n) → ℝ) (hf : f ∅ = 0) :
    ∑ T, bfInExpCondProb owner v B xsel ω c T * f T =
      if 0 < lpV1 owner v B c ω then ∑ S, xsel ω c S * f S else 0 := by
  unfold bfInExpCondProb
  split_ifs with h
  · simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, hf, mul_zero, add_zero]
  · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hf]

variable {C : Fin k → Set (CostFn n)}

theorem xsel_support (hxsel : IsBFInExpSel owner C v B (1 / 2) xsel) {ω : Split k}
    {c : Profile n k} (hc : InClass C c) (hpos : 0 < lpV1 owner v B c ω) {S : Finset (Fin n)}
    (hS : xsel ω c S ≠ 0) : S ⊆ U2 owner ω := by
  by_contra h
  exact hS ((hxsel ω c hc hpos).1.2.1 S h)

theorem surplus_nonneg (hB : 0 < B) (hxsel : IsBFInExpSel owner C v B (1 / 2) xsel) (ω : Split k)
    (c : Profile n k) (hc : InClass C c) (i : Fin k) : 0 ≤ surplus owner v B xsel ω c i := by
  unfold surplus
  split_ifs with h
  · apply div_nonneg
    · have := cdlpVal_le_of_opt owner v c (A := U2 owner ω) (A' := U2 owner ω \ G owner i)
        Finset.sdiff_subset (by linarith) (hxsel ω c hc h)
      try simp only [kap, cap] at this ⊢
      linarith
    · unfold kap; positivity
  · exact le_rfl

theorem surplus_zero (hB : 0 < B) (hxsel : IsBFInExpSel owner C v B (1 / 2) xsel) (ω : Split k)
    (c : Profile n k) (hc : InClass C c) (i : Fin k)
    (h0 : ∀ S, S ∩ G owner i ≠ ∅ → xsel ω c S = 0) : surplus owner v B xsel ω c i = 0 := by
  unfold surplus
  split_ifs with h
  · have hopt := hxsel ω c hc h
    have h1 := cdlpVal_le_of_opt owner v c (A := U2 owner ω) (A' := U2 owner ω \ G owner i)
        Finset.sdiff_subset (by linarith) hopt
    have hfeas : IsCDLPFeasible v (U2 owner ω \ G owner i) (cap owner v B c ω) (xsel ω c) := by
      refine ⟨hopt.1.1, ?_, hopt.1.2.2.1, hopt.1.2.2.2⟩
      intro S hS
      by_contra hx
      apply hS
      intro e he
      rw [Finset.mem_sdiff]
      refine ⟨xsel_support owner v B xsel hxsel hc h hx he, fun hg => ?_⟩
      have : S ∩ G owner i ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨e, Finset.mem_inter.mpr ⟨he, hg⟩⟩
      exact hx (h0 S this)
    have h2 := le_cdlpVal owner v c (κ := kap owner v B c ω) hfeas
    try simp only [kap, cap] at h1 h2 ⊢
    rw [show cdlpObj owner v c (1 / 2 * lpV1 owner v B c ω / B) (xsel ω c) -
        cdlpVal owner v c (U2 owner ω \ G owner i) (1 / 2 * lpV1 owner v B c ω / B)
          (1 / 2 * lpV1 owner v B c ω) = 0 by linarith]
    simp
  · rfl

theorem condP_nonneg (hxsel : IsBFInExpSel owner C v B (1 / 2) xsel) (ω : Split k)
    (c : Profile n k) (hc : InClass C c) (T : Finset (Fin n)) :
    0 ≤ bfInExpCondProb owner v B xsel ω c T := by
  unfold bfInExpCondProb
  split_ifs with h h2 h2
  · have hf := (hxsel ω c hc h).1
    linarith [hf.1 T, hf.2.2.2]
  · linarith [(hxsel ω c hc h).1.1 T]
  · norm_num
  · norm_num

theorem condP_sum (hxsel : IsBFInExpSel owner C v B (1 / 2) xsel) (ω : Split k)
    (c : Profile n k) : ∑ T, bfInExpCondProb owner v B xsel ω c T = 1 := by
  unfold bfInExpCondProb
  split_ifs with h
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
  · rw [Finset.sum_ite_eq']; simp

theorem Pw_nonneg (hxsel : IsBFInExpSel owner C v B (1 / 2) xsel) (c : Profile n k)
    (hc : InClass C c) (i : Fin k) : 0 ≤ Pw owner v B xsel c i := by
  unfold Pw
  apply Finset.sum_nonneg
  intro T _
  apply mul_nonneg
  · rw [prob_eq]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg (fun ω _ => condP_nonneg owner v B xsel hxsel ω c hc T))
  · split_ifs <;> norm_num

theorem Qs_of_Pw (hB : 0 < B) (hxsel : IsBFInExpSel owner C v B (1 / 2) xsel) (c : Profile n k)
    (hc : InClass C c) (i : Fin k) :
    (if 0 < Pw owner v B xsel c i then Qs owner v B xsel c i else 0) = Qs owner v B xsel c i := by
  split_ifs with h
  · rfl
  · have hP : Pw owner v B xsel c i = 0 :=
      le_antisymm (not_lt.mp h) (Pw_nonneg owner v B xsel hxsel c hc i)

    have hrw : Pw owner v B xsel c i = (1 / 2 ^ k) * ∑ ω : Split k,
        (if 0 < lpV1 owner v B c ω then
          ∑ S, xsel ω c S * (if S ∩ G owner i = ∅ then 0 else 1) else 0) := by
      unfold Pw
      simp only [prob_eq, Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro ω _
      exact condsum owner v B xsel ω c _ (by simp)
    rw [hrw] at hP
    have hk2 : (0 : ℝ) < 1 / 2 ^ k := by positivity
    have hsum0 : ∑ ω : Split k, (if 0 < lpV1 owner v B c ω then
          ∑ S, xsel ω c S * (if S ∩ G owner i = ∅ then 0 else 1) else 0) = 0 := by
      rcases mul_eq_zero.mp hP with h1 | h1
      · exact absurd h1 hk2.ne'
      · exact h1
    have hterm_nn : ∀ ω : Split k, 0 ≤ (if 0 < lpV1 owner v B c ω then
          ∑ S, xsel ω c S * (if S ∩ G owner i = ∅ then 0 else 1) else 0) := by
      intro ω
      split_ifs with h2
      · exact Finset.sum_nonneg (fun S _ => mul_nonneg ((hxsel ω c hc h2).1.1 S)
          (by split_ifs <;> norm_num))
      · exact le_rfl
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => hterm_nn ω)).mp hsum0
    unfold Qs
    have : ∀ ω : Split k, surplus owner v B xsel ω c i = 0 := by
      intro ω
      by_cases h2 : 0 < lpV1 owner v B c ω
      · apply surplus_zero owner v B xsel hB hxsel ω c hc i
        intro S hS
        have hω := hall ω (Finset.mem_univ _)
        rw [if_pos h2] at hω
        have hS0 := (Finset.sum_eq_zero_iff_of_nonneg (fun S _ => mul_nonneg
          ((hxsel ω c hc h2).1.1 S) (by split_ifs <;> norm_num))).mp hω S (Finset.mem_univ _)
        rw [if_neg hS, mul_one] at hS0
        exact hS0
      · unfold surplus; rw [if_neg h2]
    simp [this]

end mech

end MchG_T47

namespace MchG_T47
open MultidimBFM

theorem card_split (k : ℕ) : Fintype.card (Split k) = 2 ^ k := by
  simp [Split]

section mech2
variable {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
  (xsel : Split k → Profile n k → Finset (Fin n) → ℝ) {C : Fin k → Set (CostFn n)}

theorem sum_prob_mul (d : Profile n k) (f : Finset (Fin n) → ℝ) :
    ∑ S, bfInExpProb owner v B xsel d S * f S =
      (1 / 2 ^ k) * ∑ ω : Split k, ∑ S, bfInExpCondProb owner v B xsel ω d S * f S := by
  calc ∑ S, bfInExpProb owner v B xsel d S * f S
      = ∑ S, ∑ ω : Split k, (1 / 2 ^ k) * (bfInExpCondProb owner v B xsel ω d S * f S) := by
        apply Finset.sum_congr rfl; intro S _
        rw [prob_eq, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro ω _; ring
    _ = ∑ ω : Split k, ∑ S, (1 / 2 ^ k) * (bfInExpCondProb owner v B xsel ω d S * f S) :=
        Finset.sum_comm
    _ = (1 / 2 ^ k) * ∑ ω : Split k, ∑ S, bfInExpCondProb owner v B xsel ω d S * f S := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; rw [Finset.mul_sum]

theorem expUtil_eq (hB : 0 < B) (hxsel : IsBFInExpSel owner C v B (1 / 2) xsel)
    (d : Profile n k) (hd : InClass C d) (i : Fin k) (ci : CostFn n) :
    (LotteryMech.mk (bfInExpProb owner v B xsel) (pay47 owner v B xsel)).expUtility owner i ci d =
      (1 / 2 ^ k) * ∑ ω : Split k,
        (∑ T, bfInExpCondProb owner v B xsel ω d T * (d i (T ∩ G owner i) - ci (T ∩ G owner i)) +
          surplus owner v B xsel ω d i) := by
  unfold LotteryMech.expUtility pay47
  simp only
  set R := (if 0 < Pw owner v B xsel d i then Qs owner v B xsel d i / Pw owner v B xsel d i
    else 0) with hR
  have h1 : ∀ S, bfInExpProb owner v B xsel d S *
      (d i (S ∩ G owner i) + (if S ∩ G owner i = ∅ then 0 else R) - ci (S ∩ G owner i)) =
      bfInExpProb owner v B xsel d S * (d i (S ∩ G owner i) - ci (S ∩ G owner i)) +
      bfInExpProb owner v B xsel d S * (if S ∩ G owner i = ∅ then 0 else 1) * R := by
    intro S; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun S _ => h1 S), Finset.sum_add_distrib, ← Finset.sum_mul]
  have h2 : (∑ S, bfInExpProb owner v B xsel d S * (if S ∩ G owner i = ∅ then 0 else 1)) * R =
      Qs owner v B xsel d i := by
    show Pw owner v B xsel d i * R = _
    rw [← Qs_of_Pw owner v B xsel hB hxsel d hd i, hR]
    split_ifs with h
    · field_simp
    · simp
  rw [h2, sum_prob_mul]
  unfold Qs
  rw [← mul_add, ← Finset.sum_add_distrib]

theorem totalCost_update_full {c : Profile n k} (hc : ∀ j, IsCostFn owner j (c j)) {i : Fin k}
    {ci' : CostFn n} (hci' : IsCostFn owner i ci') (S : Finset (Fin n)) :
    totalCost owner (Function.update c i ci') S =
      totalCost owner c S - c i (S ∩ G owner i) + ci' (S ∩ G owner i) := by
  have hd : ∀ j, IsCostFn owner j (Function.update c i ci' j) := by
    intro j; by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; exact hci'
    · simp only [Function.update_of_ne hj]; exact hc j
  rw [totalCost_sdiff_G owner hd i S, totalCost_sdiff_G owner hc i S,
    totalCost_update_of_disj owner hc hci' (by ext e; simp), Function.update_self]
  ring

theorem lpV1_update {c : Profile n k} (hc : ∀ j, IsCostFn owner j (c j)) {ω : Split k} {i : Fin k}
    (hi : ω i = true) {ci' : CostFn n} (hci' : IsCostFn owner i ci') :
    lpV1 owner v B (Function.update c i ci') ω = lpV1 owner v B c ω := by
  unfold lpV1 lpStar
  have hsets : {x | IsBFLPFeasible owner B (Function.update c i ci') (U1 owner ω) x} =
      {x | IsBFLPFeasible owner B c (U1 owner ω) x} := by
    ext x
    simp only [Set.mem_setOf_eq]
    unfold IsBFLPFeasible
    have key : (∀ S, ¬ S ⊆ U1 owner ω → x S = 0) →
        ∑ S, totalCost owner (Function.update c i ci') S * x S = ∑ S, totalCost owner c S * x S := by
      intro hsupp
      apply Finset.sum_congr rfl
      intro S _
      by_cases hS : S ⊆ U1 owner ω
      · rw [totalCost_update_of_disj owner hc hci' (Finset.subset_empty.mp
          ((Finset.inter_subset_inter_right hS).trans (U1_inter_G_of_true owner ω hi).le))]
      · rw [hsupp S hS]; simp
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, by rw [← key h2]; exact h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, by rw [key h2]; exact h3, h4⟩
  rw [hsets]

theorem cdlpVal_update {c : Profile n k} (hc : ∀ j, IsCostFn owner j (c j)) {i : Fin k}
    {ci' : CostFn n} (hci' : IsCostFn owner i ci') (A : Finset (Fin n)) (κ Val : ℝ) :
    cdlpVal owner v (Function.update c i ci') (A \ G owner i) κ Val =
      cdlpVal owner v c (A \ G owner i) κ Val := by
  unfold cdlpVal
  congr 1
  apply Set.image_congr
  intro y hy
  unfold cdlpObj
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : S ⊆ A \ G owner i
  · rw [totalCost_update_of_disj owner hc hci']
    ext e
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro he hg
    exact (Finset.mem_sdiff.mp (hS he)).2 hg
  · rw [hy.2.1 S hS]; simp

theorem surplus_false (hB : 0 < B) (hxsel : IsBFInExpSel owner C v B (1 / 2) xsel) {ω : Split k}
    {e : Profile n k} (he : InClass C e) {i : Fin k} (hi : ω i = false) :
    surplus owner v B xsel ω e i = 0 := by
  by_cases h : 0 < lpV1 owner v B e ω
  · apply surplus_zero owner v B xsel hB hxsel ω e he i
    intro S hS
    by_contra hx
    apply hS
    apply Finset.subset_empty.mp
    calc S ∩ G owner i ⊆ U2 owner ω ∩ G owner i :=
          Finset.inter_subset_inter_right (xsel_support owner v B xsel hxsel he h hx)
      _ = ∅ := U2_inter_G_of_false owner ω hi
  · unfold surplus; rw [if_neg h]

theorem split_truth (hC : IsCostClass owner C) (hB : 0 < B)
    (hxsel : IsBFInExpSel owner C v B (1 / 2) xsel) (c : Profile n k) (hc : InClass C c)
    (i : Fin k) (ci' : CostFn n) (hci' : ci' ∈ C i) (ω : Split k) :
    (∑ T, bfInExpCondProb owner v B xsel ω (Function.update c i ci') T *
        (Function.update c i ci' i (T ∩ G owner i) - c i (T ∩ G owner i)) +
      surplus owner v B xsel ω (Function.update c i ci') i) ≤
    (∑ T, bfInExpCondProb owner v B xsel ω c T * (c i (T ∩ G owner i) - c i (T ∩ G owner i)) +
      surplus owner v B xsel ω c i) := by
  have hcf : ∀ j, IsCostFn owner j (c j) := fun j => hC j _ (hc j)
  have hcf' : IsCostFn owner i ci' := hC i ci' hci'
  have hd : InClass C (Function.update c i ci') := by
    intro j; by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact hci'
    · rw [Function.update_of_ne hj]; exact hc j
  simp only [Function.update_self, sub_self, mul_zero, Finset.sum_const_zero, zero_add]
  rw [condsum owner v B xsel ω _ _ (by simp [hcf'.2.1, (hcf i).2.1])]
  cases hωi : ω i
  · rw [surplus_false owner v B xsel hB hxsel hd hωi, surplus_false owner v B xsel hB hxsel hc hωi]
    split_ifs with h
    · rw [add_zero]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro S _
      by_cases hx : xsel ω (Function.update c i ci') S = 0
      · rw [hx, zero_mul]
      · have hS := xsel_support owner v B xsel hxsel hd h hx
        have : S ∩ G owner i = ∅ := Finset.subset_empty.mp
          ((Finset.inter_subset_inter_right hS).trans (U2_inter_G_of_false owner ω hωi).le)
        rw [this, hcf'.2.1, (hcf i).2.1]; ring
    · simp
  · have hV := lpV1_update owner v B hcf hωi hcf'
    by_cases hpos : 0 < lpV1 owner v B c ω
    · have hposd : 0 < lpV1 owner v B (Function.update c i ci') ω := by rw [hV]; exact hpos
      rw [if_pos hposd]
      unfold surplus
      rw [if_pos hposd, if_pos hpos]
      simp only [kap, cap, hV]
      rw [cdlpVal_update owner v hcf hcf']
      set κ := 1 / 2 * lpV1 owner v B c ω / B with hκdef
      have hκ : 0 < κ := by rw [hκdef]; positivity
      have hopt := hxsel ω c hc hpos
      have hfeas := (hxsel ω (Function.update c i ci') hd hposd).1
      rw [hV] at hfeas
      have hle := hopt.2 _ hfeas
      have key : cdlpObj owner v (Function.update c i ci') κ (xsel ω (Function.update c i ci')) =
          cdlpObj owner v c κ (xsel ω (Function.update c i ci')) -
            κ * ∑ S, xsel ω (Function.update c i ci') S * (ci' (S ∩ G owner i) - c i (S ∩ G owner i)) := by
        unfold cdlpObj
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro S _
        rw [totalCost_update_full owner hcf hcf']
        ring
      rw [key]
      set X := ∑ S, xsel ω (Function.update c i ci') S * (ci' (S ∩ G owner i) - c i (S ∩ G owner i))
      set W := cdlpVal owner v c (U2 owner ω \ G owner i) κ (1 / 2 * lpV1 owner v B c ω)
      rw [show X + (cdlpObj owner v c κ (xsel ω (Function.update c i ci')) - κ * X - W) / κ =
          (cdlpObj owner v c κ (xsel ω (Function.update c i ci')) - W) / κ by field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith) hκ.le
    · have hposd : ¬ 0 < lpV1 owner v B (Function.update c i ci') ω := by rw [hV]; exact hpos
      rw [if_neg hposd]
      unfold surplus
      rw [if_neg hposd, if_neg hpos]
      simp

theorem expPay_le (hC : IsCostClass owner C) (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v)
    (hB : 0 < B) (hxsel : IsBFInExpSel owner C v B (1 / 2) xsel) (c : Profile n k)
    (hc : InClass C c) :
    (LotteryMech.mk (bfInExpProb owner v B xsel) (pay47 owner v B xsel)).expPayment c ≤ B := by
  have hcf : ∀ j, IsCostFn owner j (c j) := fun j => hC j _ (hc j)
  have e1 : (LotteryMech.mk (bfInExpProb owner v B xsel) (pay47 owner v B xsel)).expPayment c =
      ∑ i, (LotteryMech.mk (bfInExpProb owner v B xsel) (pay47 owner v B xsel)).expUtility owner i
        (fun _ => 0) c := by
    unfold LotteryMech.expPayment LotteryMech.expUtility
    simp only [sub_zero, Finset.mul_sum]
    exact Finset.sum_comm
  rw [e1]
  simp only [expUtil_eq owner v B xsel hB hxsel c hc, sub_zero]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hper : ∀ ω : Split k, ∑ i, (∑ T, bfInExpCondProb owner v B xsel ω c T * c i (T ∩ G owner i) +
      surplus owner v B xsel ω c i) ≤ B := by
    intro ω
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have hts : ∑ T, ∑ i, bfInExpCondProb owner v B xsel ω c T * c i (T ∩ G owner i) =
        ∑ T, bfInExpCondProb owner v B xsel ω c T * totalCost owner c T := by
      apply Finset.sum_congr rfl; intro T _; rw [← Finset.mul_sum]; rfl
    rw [hts, condsum owner v B xsel ω c _ (by unfold totalCost; simp [(hcf _).2.1])]
    by_cases hpos : 0 < lpV1 owner v B c ω
    · rw [if_pos hpos]
      unfold surplus
      simp only [if_pos hpos]
      have hb := budget_split owner v hv hxos c hcf (U2 owner ω) (kap owner v B c ω)
        (cap owner v B c ω) (by unfold kap; positivity) (by unfold cap; positivity) (xsel ω c)
        (hxsel ω c hc hpos)
      have hVk : cap owner v B c ω / kap owner v B c ω = B := by
        unfold cap kap; field_simp
      rw [hVk] at hb
      have : ∑ S, xsel ω c S * totalCost owner c S = ∑ S, totalCost owner c S * xsel ω c S := by
        apply Finset.sum_congr rfl; intro S _; ring
      rw [this]
      exact hb
    · rw [if_neg hpos]
      unfold surplus
      simp only [if_neg hpos, Finset.sum_const_zero, add_zero]
      exact hB.le
  calc (1 / 2 ^ k) * ∑ ω : Split k, ∑ i,
        (∑ T, bfInExpCondProb owner v B xsel ω c T * c i (T ∩ G owner i) + surplus owner v B xsel ω c i)
      ≤ (1 / 2 ^ k) * ∑ ω : Split k, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ω _ => hper ω)) (by positivity)
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, card_split, nsmul_eq_mul]; push_cast; field_simp

theorem conj1_47 :
    ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℝ), 0 < B →
      ∀ (xsel : Split k → Profile n k → Finset (Fin n) → ℝ), IsBFInExpSel owner C v B (1 / 2) xsel →
      ∃ pay : Profile n k → Finset (Fin n) → Fin k → ℝ,
        (LotteryMech.mk (bfInExpProb owner v B xsel) pay).IsBFInExpectation owner C B ∧
        ∀ c, InClass C c →
          optBench owner v B c / 64 ≤
            (LotteryMech.mk (bfInExpProb owner v B xsel) pay).expValue v c := by
  intro n k hk owner C hC v hv hxos B hB xsel hxsel
  refine ⟨pay47 owner v B xsel, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro c hc
    refine ⟨fun T => ?_, ?_⟩
    · show 0 ≤ bfInExpProb owner v B xsel c T
      rw [prob_eq]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg (fun ω _ => condP_nonneg owner v B xsel hxsel ω c hc T))
    · show ∑ T, bfInExpProb owner v B xsel c T = 1
      have := sum_prob_mul owner v B xsel c (fun _ => 1)
      simp only [mul_one] at this
      rw [this]
      simp only [condP_sum owner v B xsel hxsel, Finset.sum_const, Finset.card_univ, card_split,
        nsmul_eq_mul, mul_one]
      push_cast; field_simp
  · intro c hc i ci' hci'
    have hd : InClass C (Function.update c i ci') := by
      intro j; by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact hci'
      · rw [Function.update_of_ne hj]; exact hc j
    rw [expUtil_eq owner v B xsel hB hxsel _ hd, expUtil_eq owner v B xsel hB hxsel _ hc]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ω _ =>
      split_truth owner v B xsel hC hB hxsel c hc i ci' hci' ω)) (by positivity)
  · intro c hc
    exact expPay_le owner v B xsel hC hv hxos hB hxsel c hc
  · intro c hc S _ i
    show c i (S ∩ G owner i) ≤ pay47 owner v B xsel c S i
    unfold pay47
    have hQ : 0 ≤ Qs owner v B xsel c i := mul_nonneg (by positivity)
      (Finset.sum_nonneg (fun ω _ => surplus_nonneg owner v B xsel hB hxsel ω c hc i))
    have : 0 ≤ (if S ∩ G owner i = ∅ then 0 else
        (if 0 < Pw owner v B xsel c i then Qs owner v B xsel c i / Pw owner v B xsel c i else 0)) := by
      split_ifs with h1 h2
      · exact le_rfl
      · exact div_nonneg hQ h2.le
      · exact le_rfl
    linarith
  · intro c hc S _ i hS
    show pay47 owner v B xsel c S i = 0
    unfold pay47
    rw [if_pos hS, hS, (hC i _ (hc i)).2.1, add_zero]
  · intro c hc
    exact value_47 hk owner C hC v hv hxos B hB xsel hxsel c hc

end mech2

end MchG_T47

namespace P47
open SantaClausNSW.MaxMin MultidimBFM Finset

section MchG
variable {n k : ℕ}

theorem MchG_cdlp_attained (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (c : Profile n k)
    (A : Finset (Fin n)) (κ Val : ℝ) (hVal : 0 ≤ Val) :
    ∃ x, IsCDLPOptimal owner v c A κ Val x := by
  set K := {x : Finset (Fin n) → ℝ | IsCDLPFeasible v A Val x} with hK
  have hclosed : IsClosed K := by
    have e : K = ((⋂ S, {x : Finset (Fin n) → ℝ | 0 ≤ x S}) ∩
        (⋂ S, {x : Finset (Fin n) → ℝ | ¬ S ⊆ A → x S = 0})) ∩
        ({x : Finset (Fin n) → ℝ | ∑ S, v S * x S ≤ Val} ∩
          {x : Finset (Fin n) → ℝ | ∑ S, x S ≤ 1}) := by
      ext x
      simp only [hK, IsCDLPFeasible, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      tauto
    rw [e]
    refine ((isClosed_iInter fun S => isClosed_le continuous_const (continuous_apply S)).inter
      (isClosed_iInter fun S => ?_)).inter
      ((isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const))
    by_cases hS : S ⊆ A
    · simp [hS]
    · simp only [hS, not_false_eq_true, forall_const]
      exact isClosed_eq (continuous_apply S) continuous_const
  have hsub : K ⊆ Set.Icc 0 1 := by
    intro x hx
    exact ⟨fun S => hx.1 S, fun S => MchG_T47.feas_le_one v hx S⟩
  have hcpt : IsCompact K := isCompact_Icc.of_isClosed_subset hclosed hsub
  have hne : K.Nonempty := ⟨0, by simp [hK, IsCDLPFeasible, hVal]⟩
  obtain ⟨x0, hx0, hmax⟩ := hcpt.exists_isMaxOn hne
    (f := fun x : Finset (Fin n) → ℝ => cdlpObj owner v c κ x) (by unfold cdlpObj; fun_prop)
  exact ⟨x0, hx0, fun y hy => hmax hy⟩

theorem MchG_cdlpVal_eq (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (c : Profile n k)
    {A : Finset (Fin n)} {κ Val : ℝ} {x : Finset (Fin n) → ℝ}
    (hx : IsCDLPOptimal owner v c A κ Val x) :
    MchG_T47.cdlpVal owner v c A κ Val = cdlpObj owner v c κ x := by
  unfold MchG_T47.cdlpVal
  apply IsGreatest.csSup_eq
  exact ⟨⟨x, hx.1, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hx.2 y hy⟩

theorem MchG_leader_owner (owner : Fin n → Fin k) (e : Fin n) :
    owner (leader owner e) = owner e := by
  have := Finset.min'_mem (univ.filter (fun f => owner f = owner e)) ⟨e, by simp⟩
  exact (Finset.mem_filter.mp this).2

theorem MchG_leader_congr (owner : Fin n → Fin k) {e e' : Fin n} (h : owner e = owner e') :
    leader owner e = leader owner e' := by
  unfold leader
  congr 1
  ext f
  simp [h]

theorem MchG_leader_idem (owner : Fin n → Fin k) (e : Fin n) :
    leader owner (leader owner e) = leader owner e :=
  MchG_leader_congr owner (MchG_leader_owner owner e)

theorem MchG_splitOf_owner (owner : Fin n → Fin k) (r : Fin n → Bool) (e : Fin n) :
    splitOf owner r (owner e) = r (leader owner e) := by
  unfold splitOf
  rw [dif_pos ⟨e, rfl⟩]
  exact congrArg r (MchG_leader_congr owner
    (Classical.choose_spec (⟨e, rfl⟩ : ∃ e', owner e' = owner e)))

open Classical in
noncomputable def MchG_psi (owner : Fin n → Fin k) (x : (Fin n → Bool) × Split k) :
    (Fin n → Bool) × Split k :=
  (fun e => if leader owner e = e then x.2 (owner e) else x.1 e,
   fun i => if h : ∃ e, owner e = i then x.1 (leader owner h.choose) else x.2 i)

theorem MchG_psi_invol (owner : Fin n → Fin k) : Function.Involutive (MchG_psi owner) := by
  rintro ⟨r, ω⟩
  refine Prod.ext ?_ ?_
  · funext e
    show (if leader owner e = e then (MchG_psi owner (r, ω)).2 (owner e)
      else (MchG_psi owner (r, ω)).1 e) = r e
    by_cases he : leader owner e = e
    · rw [if_pos he]
      show (if h : ∃ e', owner e' = owner e then r (leader owner h.choose) else ω (owner e)) = r e
      rw [dif_pos ⟨e, rfl⟩]
      rw [MchG_leader_congr owner (Classical.choose_spec (⟨e, rfl⟩ : ∃ e', owner e' = owner e)), he]
    · rw [if_neg he]
      show (if leader owner e = e then ω (owner e) else r e) = r e
      rw [if_neg he]
  · funext i
    show (if h : ∃ e, owner e = i then (MchG_psi owner (r, ω)).1 (leader owner h.choose)
      else (MchG_psi owner (r, ω)).2 i) = ω i
    by_cases hi : ∃ e, owner e = i
    · rw [dif_pos hi]
      show (if leader owner (leader owner hi.choose) = leader owner hi.choose then
        ω (owner (leader owner hi.choose)) else r (leader owner hi.choose)) = ω i
      rw [if_pos (MchG_leader_idem owner _), MchG_leader_owner owner, Classical.choose_spec hi]
    · rw [dif_neg hi]
      show (if h : ∃ e, owner e = i then r (leader owner h.choose) else ω i) = ω i
      rw [dif_neg hi]

theorem MchG_psi_split (owner : Fin n → Fin k) (x : (Fin n → Bool) × Split k) (e : Fin n) :
    splitOf owner (MchG_psi owner x).1 (owner e) = x.2 (owner e) := by
  rw [MchG_splitOf_owner]
  show (if leader owner (leader owner e) = leader owner e then x.2 (owner (leader owner e))
    else x.1 (leader owner e)) = x.2 (owner e)
  rw [if_pos (MchG_leader_idem owner e), MchG_leader_owner owner]

section Inv
variable (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) {ω ω' : Split k}
  (hω : ∀ e, ω (owner e) = ω' (owner e))
include hω

theorem MchG_U1 : U1 owner ω = U1 owner ω' := by
  unfold U1; ext e; simp [hω e]

theorem MchG_U2 : U2 owner ω = U2 owner ω' := by
  unfold U2; ext e; simp [hω e]

theorem MchG_V1r : V1r O owner B ω = V1r O owner B ω' := by
  unfold V1r; rw [MchG_U1 owner hω]

theorem MchG_kapr : kapr O owner B ω = kapr O owner B ω' := by
  unfold kapr; rw [MchG_V1r O owner B hω]

theorem MchG_valr : valr O owner B ω = valr O owner B ω' := by
  unfold valr; rw [MchG_V1r O owner B hω]

theorem MchG_mainr : mainr O owner B ω = mainr O owner B ω' := by
  unfold mainr; rw [MchG_U2 owner hω, MchG_valr O owner B hω, MchG_kapr O owner B hω]

theorem MchG_Rr (i : Fin k) : Rr O owner B ω i = Rr O owner B ω' i := by
  unfold Rr; rw [MchG_U2 owner hω, MchG_valr O owner B hω, MchG_kapr O owner B hω]

theorem MchG_Tr (t : ℤ) : Tr O owner B ω t = Tr O owner B ω' t := by
  unfold Tr; rw [MchG_V1r O owner B hω, MchG_mainr O owner B hω]

theorem MchG_Pr (i : Fin k) : Pr O owner B ω i = Pr O owner B ω' i := by
  unfold Pr; rw [MchG_mainr O owner B hω]

theorem MchG_sr (i : Fin k) : sr O owner B ω i = sr O owner B ω' i := by
  unfold sr; rw [MchG_mainr O owner B hω, MchG_Rr O owner B hω, MchG_kapr O owner B hω]

theorem MchG_payr (t : ℤ) : payr O owner B ω t = payr O owner B ω' t := by
  funext i
  unfold payr
  rw [MchG_V1r O owner B hω, MchG_Tr O owner B hω, MchG_Pr O owner B hω, MchG_sr O owner B hω]
  by_cases he : ∃ e, owner e = i
  · obtain ⟨e, rfl⟩ := he
    rw [hω e]
  · simp [he]

theorem MchG_distr : distr O owner B ω = distr O owner B ω' := by
  unfold distr; rw [MchG_V1r O owner B hω, MchG_mainr O owner B hω]

theorem MchG_outr (t : ℤ) : outr O owner B ω t = outr O owner B ω' t := by
  unfold outr; rw [MchG_Tr O owner B hω, MchG_payr O owner B hω]

end Inv

noncomputable def MchG_Gf (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (l : List ℚ)
    (ω : Split k) : ℝ :=
  ∑ t : Fin (distr O owner B ω).length,
    (((distr O owner B ω).get t : ℚ) : ℝ) * (if outr O owner B ω (t : ℤ) = l then 1 else 0)

theorem MchG_Gf_inv (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (l : List ℚ) {ω ω' : Split k}
    (hω : ∀ e, ω (owner e) = ω' (owner e)) : MchG_Gf O owner B l ω = MchG_Gf O owner B l ω' := by
  unfold MchG_Gf
  have h1 : outr O owner B ω = outr O owner B ω' := funext (fun t => MchG_outr O owner B hω t)
  rw [h1, MchG_distr O owner B hω]

theorem MchG_avg (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (l : List ℚ) :
    ∑ r : Fin n → Bool, (1 / 2 ^ n : ℝ) * MchG_Gf O owner B l (splitOf owner r) =
      (1 / 2 ^ k : ℝ) * ∑ ω : Split k, MchG_Gf O owner B l ω := by
  have key : ∑ x : (Fin n → Bool) × Split k, MchG_Gf O owner B l (splitOf owner x.1) =
      ∑ x : (Fin n → Bool) × Split k, MchG_Gf O owner B l x.2 := by
    rw [← Equiv.sum_comp (Function.Involutive.toPerm _ (MchG_psi_invol owner))]
    apply Finset.sum_congr rfl
    intro x _
    exact MchG_Gf_inv O owner B l (MchG_psi_split owner x)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at key
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  have hcn : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
  have hck : (Fintype.card (Split k) : ℝ) = 2 ^ k := by
    rw [MchG_T47.card_split]; push_cast; ring
  rw [hcn, hck] at key
  rw [← Finset.mul_sum] at key
  rw [← Finset.mul_sum]
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  field_simp
  linarith

end MchG

end P47

namespace P47
open SantaClausNSW.MaxMin MultidimBFM Finset

section MchG2
variable {n k : ℕ}

theorem MchG_mix_sum (r : SRes n) : ∑ S, mixSol r S = 1 := by
  unfold mixSol
  rw [Finset.sum_add_distrib]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem MchG_mix_sum_mul (r : SRes n) (g : Finset (Fin n) → ℝ) :
    ∑ S, mixSol r S * g S = (r.th : ℝ) * g r.D1 + (1 - (r.th : ℝ)) * g r.D2 := by
  unfold mixSol
  simp only [add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem MchG_xs_eq (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B : ℚ) (orc : Profile n k → Oracle) (c : Profile n k)
    (hcC : InClass C c) (σ : ℕ) (hrat : IsRatInstance σ v c) (ω : Split k) :
    xselM owner C v B orc ω c = mixSol (mainr (orc c) owner B ω) := by
  simp only [xselM]
  rw [if_pos ⟨⟨σ, hrat⟩, hcC⟩]

theorem MchG_V1r_cast (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (B : ℚ) (hB : 0 < B)
    (orc : Profile n k → Oracle) (horc : IsDemandOracleFamily owner C v orc) (c : Profile n k)
    (hcC : InClass C c) (σ : ℕ) (hrat : IsRatInstance σ v c) (ω : Split k) :
    ((V1r (orc c) owner B ω : ℚ) : ℝ) = lpV1 owner v (B : ℝ) c ω :=
  solveL_BF owner v hv c (fun i => hC i _ (hcC i)) σ hrat (orc c) (horc.2 c hcC ⟨σ, hrat⟩)
    (U1 owner ω) B hB

theorem MchG_kapr_cast (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (B : ℚ) (hB : 0 < B)
    (orc : Profile n k → Oracle) (horc : IsDemandOracleFamily owner C v orc) (c : Profile n k)
    (hcC : InClass C c) (σ : ℕ) (hrat : IsRatInstance σ v c) (ω : Split k) :
    ((kapr (orc c) owner B ω : ℚ) : ℝ) = 1 / 2 * lpV1 owner v (B : ℝ) c ω / B := by
  unfold kapr
  push_cast
  rw [MchG_V1r_cast owner C hC v hv B hB orc horc c hcC σ hrat ω]
  ring

theorem MchG_valr_cast (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (B : ℚ) (hB : 0 < B)
    (orc : Profile n k → Oracle) (horc : IsDemandOracleFamily owner C v orc) (c : Profile n k)
    (hcC : InClass C c) (σ : ℕ) (hrat : IsRatInstance σ v c) (ω : Split k) :
    ((valr (orc c) owner B ω : ℚ) : ℝ) = 1 / 2 * lpV1 owner v (B : ℝ) c ω := by
  unfold valr
  push_cast
  rw [MchG_V1r_cast owner C hC v hv B hB orc horc c hcC σ hrat ω]
  ring

theorem MchG_main_CD (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (B : ℚ) (hB : 0 < B)
    (orc : Profile n k → Oracle) (horc : IsDemandOracleFamily owner C v orc) (c : Profile n k)
    (hcC : InClass C c) (σ : ℕ) (hrat : IsRatInstance σ v c) (ω : Split k)
    (hV : 0 < V1r (orc c) owner B ω) (A : Finset (Fin n)) :
    IsCDLPOptimal owner v c A (kapr (orc c) owner B ω : ℝ) (valr (orc c) owner B ω : ℝ)
      (mixSol (solveL (orc c) owner true A (valr (orc c) owner B ω) (kapr (orc c) owner B ω))) ∧
    (((solveL (orc c) owner true A (valr (orc c) owner B ω) (kapr (orc c) owner B ω)).val : ℚ)
      : ℝ) = cdlpObj owner v c (kapr (orc c) owner B ω : ℝ)
        (mixSol (solveL (orc c) owner true A (valr (orc c) owner B ω) (kapr (orc c) owner B ω))) ∧
    0 ≤ (solveL (orc c) owner true A (valr (orc c) owner B ω) (kapr (orc c) owner B ω)).th ∧
    (solveL (orc c) owner true A (valr (orc c) owner B ω) (kapr (orc c) owner B ω)).th ≤ 1 ∧
    (solveL (orc c) owner true A (valr (orc c) owner B ω) (kapr (orc c) owner B ω)).D1 ⊆ A ∧
    (solveL (orc c) owner true A (valr (orc c) owner B ω) (kapr (orc c) owner B ω)).D2 ⊆ A :=
  solveL_CD owner v hv c (fun i => hC i _ (hcC i)) σ hrat (orc c) (horc.2 c hcC ⟨σ, hrat⟩) A
    (kapr (orc c) owner B ω) (valr (orc c) owner B ω)
    (div_pos hV (mul_pos two_pos hB)) (div_pos hV two_pos)

theorem mech_sel (hk : 0 < k) (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (hv : IsValuation v)
    (hxos : CompDesignBFM.IsXOS v) (B : ℚ) (hB : 0 < B) (orc : Profile n k → Oracle)
    (horc : IsDemandOracleFamily owner C v orc) :
    IsBFInExpSel owner C v (B : ℝ) (1 / 2) (xselM owner C v B orc) := by
  intro ω c hcC hpos
  by_cases hr : ∃ σ, IsRatInstance σ v c
  · obtain ⟨σ, hrat⟩ := hr
    rw [MchG_xs_eq owner C v B orc c hcC σ hrat ω]
    have hV : 0 < V1r (orc c) owner B ω := by
      have : (0 : ℝ) < (V1r (orc c) owner B ω : ℝ) := by
        rw [MchG_V1r_cast owner C hC v hv B hB orc horc c hcC σ hrat ω]; exact hpos
      exact_mod_cast this
    have h := (MchG_main_CD owner C hC v hv B hB orc horc c hcC σ hrat ω hV (U2 owner ω)).1
    rw [MchG_kapr_cast owner C hC v hv B hB orc horc c hcC σ hrat ω,
      MchG_valr_cast owner C hC v hv B hB orc horc c hcC σ hrat ω] at h
    exact h
  · have hex := MchG_cdlp_attained owner v c (U2 owner ω) (1 / 2 * lpV1 owner v (B : ℝ) c ω / B)
      (1 / 2 * lpV1 owner v (B : ℝ) c ω) (by positivity)
    simp only [xselM]
    rw [if_neg (fun h => hr h.1), dif_pos hex]
    exact Classical.choose_spec hex

noncomputable def MchG_Pc (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (xs : Split k → Profile n k → Finset (Fin n) → ℝ) (ω : Split k) (c : Profile n k)
    (i : Fin k) : ℝ :=
  ∑ T', bfInExpCondProb owner v B xs ω c T' * (if T' ∩ G owner i = ∅ then 0 else 1)

theorem MchG_payM_eq (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B : ℚ) (orc : Profile n k → Oracle) (ω : Split k)
    (c : Profile n k) (T : Finset (Fin n)) (i : Fin k) :
    payM owner C v B orc ω c T i = c i (T ∩ G owner i) + (if T ∩ G owner i = ∅ then 0 else
      (if 0 < MchG_Pc owner v (B : ℝ) (xselM owner C v B orc) ω c i then
        MchG_T47.surplus owner v (B : ℝ) (xselM owner C v B orc) ω c i /
          MchG_Pc owner v (B : ℝ) (xselM owner C v B orc) ω c i else 0)) := rfl

theorem MchG_util (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B : ℚ) (hB : 0 < B) (orc : Profile n k → Oracle)
    (hxs : IsBFInExpSel owner C v (B : ℝ) (1 / 2) (xselM owner C v B orc))
    (d : Profile n k) (hd : InClass C d) (i : Fin k) (ci : CostFn n) (ω : Split k) :
    ∑ S, bfInExpCondProb owner v (B : ℝ) (xselM owner C v B orc) ω d S *
        (payM owner C v B orc ω d S i - ci (S ∩ G owner i)) =
      ∑ T, bfInExpCondProb owner v (B : ℝ) (xselM owner C v B orc) ω d T *
          (d i (T ∩ G owner i) - ci (T ∩ G owner i)) +
        MchG_T47.surplus owner v (B : ℝ) (xselM owner C v B orc) ω d i := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h1 : ∀ S, bfInExpCondProb owner v (B : ℝ) (xselM owner C v B orc) ω d S *
      (payM owner C v B orc ω d S i - ci (S ∩ G owner i)) =
      bfInExpCondProb owner v (B : ℝ) (xselM owner C v B orc) ω d S *
        (d i (S ∩ G owner i) - ci (S ∩ G owner i)) +
      bfInExpCondProb owner v (B : ℝ) (xselM owner C v B orc) ω d S *
        (if S ∩ G owner i = ∅ then 0 else 1) *
        (if 0 < MchG_Pc owner v (B : ℝ) (xselM owner C v B orc) ω d i then
          MchG_T47.surplus owner v (B : ℝ) (xselM owner C v B orc) ω d i /
            MchG_Pc owner v (B : ℝ) (xselM owner C v B orc) ω d i else 0) := by
    intro S
    rw [MchG_payM_eq]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun S _ => h1 S), Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 1
  show MchG_Pc owner v (B : ℝ) (xselM owner C v B orc) ω d i *
    (if 0 < MchG_Pc owner v (B : ℝ) (xselM owner C v B orc) ω d i then
          MchG_T47.surplus owner v (B : ℝ) (xselM owner C v B orc) ω d i /
            MchG_Pc owner v (B : ℝ) (xselM owner C v B orc) ω d i else 0) =
    MchG_T47.surplus owner v (B : ℝ) (xselM owner C v B orc) ω d i
  have hPnn : 0 ≤ MchG_Pc owner v (B : ℝ) (xselM owner C v B orc) ω d i :=
    Finset.sum_nonneg (fun T _ => mul_nonneg
      (MchG_T47.condP_nonneg owner v (B : ℝ) _ hxs ω d hd T) (by split_ifs <;> norm_num))
  by_cases hP : 0 < MchG_Pc owner v (B : ℝ) (xselM owner C v B orc) ω d i
  · rw [if_pos hP]; field_simp
  · rw [if_neg hP, mul_zero]
    have hP0 : MchG_Pc owner v (B : ℝ) (xselM owner C v B orc) ω d i = 0 :=
      le_antisymm (not_lt.mp hP) hPnn
    symm
    by_cases hlp : 0 < lpV1 owner v (B : ℝ) d ω
    · apply MchG_T47.surplus_zero owner v (B : ℝ) _ hB' hxs ω d hd i
      intro S hS
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun T _ => mul_nonneg
        (MchG_T47.condP_nonneg owner v (B : ℝ) _ hxs ω d hd T)
        (by split_ifs <;> norm_num))).mp hP0 S (Finset.mem_univ _)
      rw [if_neg hS, mul_one] at hall
      have hSne : S ≠ ∅ := by
        rintro rfl; exact hS (by simp)
      unfold bfInExpCondProb at hall
      rw [if_pos hlp, if_neg hSne, add_zero] at hall
      exact hall
    · unfold MchG_T47.surplus; rw [if_neg hlp]

theorem mech_BF (hk : 0 < k) (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (hv : IsValuation v)
    (hxos : CompDesignBFM.IsXOS v) (B : ℚ) (hB : 0 < B) (orc : Profile n k → Oracle)
    (horc : IsDemandOracleFamily owner C v orc) :
    (SplitLotteryMech.mk (bfInExpCondProb owner v (B : ℝ) (xselM owner C v B orc))
      (payM owner C v B orc)).IsBFInExpectation owner C (B : ℝ) := by
  have hxs := mech_sel hk owner C hC v hv hxos B hB orc horc
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc ω
    exact ⟨fun T => MchG_T47.condP_nonneg owner v (B : ℝ) _ hxs ω c hc T,
      MchG_T47.condP_sum owner v (B : ℝ) _ hxs ω c⟩
  · intro c hc i ci' hci'
    have hd : InClass C (Function.update c i ci') := by
      intro j; by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact hci'
      · rw [Function.update_of_ne hj]; exact hc j
    unfold SplitLotteryMech.expUtility
    dsimp only
    rw [Finset.sum_congr rfl (fun ω _ => MchG_util owner C v B hB orc hxs
        (Function.update c i ci') hd i (c i) ω),
      Finset.sum_congr rfl (fun ω _ => MchG_util owner C v B hB orc hxs c hc i (c i) ω)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ω _ =>
      MchG_T47.split_truth owner v (B : ℝ) _ hC hB' hxs c hc i ci' hci' ω)) (by positivity)
  · intro c hc
    have hcf : ∀ j, IsCostFn owner j (c j) := fun j => hC j _ (hc j)
    unfold SplitLotteryMech.expPayment
    dsimp only
    have hper : ∀ ω : Split k, ∑ S, bfInExpCondProb owner v (B : ℝ) (xselM owner C v B orc) ω c S *
        ∑ i, payM owner C v B orc ω c S i ≤ B := by
      intro ω
      have e1 : ∑ S, bfInExpCondProb owner v (B : ℝ) (xselM owner C v B orc) ω c S *
          ∑ i, payM owner C v B orc ω c S i =
          ∑ i, ∑ S, bfInExpCondProb owner v (B : ℝ) (xselM owner C v B orc) ω c S *
            (payM owner C v B orc ω c S i - (fun _ => (0 : ℝ)) (S ∩ G owner i)) := by
        simp only [sub_zero, Finset.mul_sum]; exact Finset.sum_comm
      rw [e1, Finset.sum_congr rfl (fun i _ => MchG_util owner C v B hB orc hxs c hc i
        (fun _ => (0 : ℝ)) ω)]
      simp only [sub_zero]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      have hts : ∑ T, ∑ i, bfInExpCondProb owner v (B : ℝ) (xselM owner C v B orc) ω c T *
          c i (T ∩ G owner i) =
          ∑ T, bfInExpCondProb owner v (B : ℝ) (xselM owner C v B orc) ω c T *
            totalCost owner c T := by
        apply Finset.sum_congr rfl; intro T _; rw [← Finset.mul_sum]; rfl
      rw [hts, MchG_T47.condsum owner v (B : ℝ) _ ω c _
        (by unfold totalCost; simp [(hcf _).2.1])]
      by_cases hpos : 0 < lpV1 owner v (B : ℝ) c ω
      · rw [if_pos hpos]
        unfold MchG_T47.surplus
        simp only [if_pos hpos]
        have hb := MchG_T47.budget_split owner v hv hxos c hcf (U2 owner ω)
          (MchG_T47.kap owner v (B : ℝ) c ω) (MchG_T47.cap owner v (B : ℝ) c ω)
          (by unfold MchG_T47.kap; positivity) (by unfold MchG_T47.cap; positivity)
          (xselM owner C v B orc ω c) (hxs ω c hc hpos)
        have hVk : MchG_T47.cap owner v (B : ℝ) c ω / MchG_T47.kap owner v (B : ℝ) c ω = B := by
          unfold MchG_T47.cap MchG_T47.kap; field_simp
        rw [hVk] at hb
        have : ∑ S, xselM owner C v B orc ω c S * totalCost owner c S =
            ∑ S, totalCost owner c S * xselM owner C v B orc ω c S := by
          apply Finset.sum_congr rfl; intro S _; ring
        rw [this]
        exact hb
      · rw [if_neg hpos]
        unfold MchG_T47.surplus
        simp only [if_neg hpos, Finset.sum_const_zero, add_zero]
        exact hB'.le
    calc (1 / 2 ^ k) * ∑ ω : Split k, ∑ S,
          bfInExpCondProb owner v (B : ℝ) (xselM owner C v B orc) ω c S *
            ∑ i, payM owner C v B orc ω c S i
        ≤ (1 / 2 ^ k) * ∑ ω : Split k, (B : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ω _ => hper ω)) (by positivity)
      _ = B := by
          rw [Finset.sum_const, Finset.card_univ, MchG_T47.card_split, nsmul_eq_mul]
          push_cast; field_simp
  · intro c hc ω S _ i
    dsimp only
    rw [MchG_payM_eq]
    have hs := MchG_T47.surplus_nonneg owner v (B : ℝ) _ hB' hxs ω c hc i
    have : 0 ≤ (if S ∩ G owner i = ∅ then 0 else
        (if 0 < MchG_Pc owner v (B : ℝ) (xselM owner C v B orc) ω c i then
          MchG_T47.surplus owner v (B : ℝ) (xselM owner C v B orc) ω c i /
            MchG_Pc owner v (B : ℝ) (xselM owner C v B orc) ω c i else 0)) := by
      split_ifs with h1 h2
      · exact le_rfl
      · exact div_nonneg hs h2.le
      · exact le_rfl
    linarith
  · intro c hc ω S _ i hS
    dsimp only
    rw [MchG_payM_eq, if_pos hS, hS, (hC i _ (hc i)).2.1, add_zero]

theorem mech_value (hk : 0 < k) (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (hv : IsValuation v)
    (hxos : CompDesignBFM.IsXOS v) (B : ℚ) (hB : 0 < B) (orc : Profile n k → Oracle)
    (horc : IsDemandOracleFamily owner C v orc) :
    ∀ c, InClass C c → optBench owner v (B : ℝ) c / 64 ≤
      (SplitLotteryMech.mk (bfInExpCondProb owner v (B : ℝ) (xselM owner C v B orc))
        (payM owner C v B orc)).expValue v c := by
  intro c hc
  have hxs := mech_sel hk owner C hC v hv hxos B hB orc horc
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  unfold SplitLotteryMech.expValue
  dsimp only
  rw [← MchG_T47.sum_prob_mul owner v (B : ℝ) (xselM owner C v B orc) c v]
  exact MchG_T47.value_47 hk owner C hC v hv hxos (B : ℝ) hB' _ hxs c hc

theorem distr_valid (hk : 0 < k) (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (hv : IsValuation v)
    (B : ℚ) (hB : 0 < B) (orc : Profile n k → Oracle)
    (horc : IsDemandOracleFamily owner C v orc) (c : Profile n k) (hcC : InClass C c) (σ : ℕ)
    (hrat : IsRatInstance σ v c) (ω : Split k) :
    (∀ q ∈ distr (orc c) owner B ω, 0 ≤ q) ∧ (distr (orc c) owner B ω).sum = 1 := by
  unfold distr
  split_ifs with hV
  · have h := MchG_main_CD owner C hC v hv B hB orc horc c hcC σ hrat ω hV (U2 owner ω)
    have h0 := h.2.2.1
    have h1 := h.2.2.2.1
    refine ⟨?_, ?_⟩
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact h0
      · unfold mainr; linarith
    · simp
  · refine ⟨?_, ?_⟩
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [hq]; norm_num
    · simp

end MchG2

end P47

namespace P47
open SantaClausNSW.MaxMin MultidimBFM Finset

section MchG3
variable {n k : ℕ}

theorem MchG_cond_eq (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B : ℚ) (orc : Profile n k → Oracle) (c : Profile n k)
    (hcC : InClass C c) (σ : ℕ) (hrat : IsRatInstance σ v c) (ω : Split k)
    (hlp : 0 < lpV1 owner v (B : ℝ) c ω) (T : Finset (Fin n)) :
    bfInExpCondProb owner v (B : ℝ) (xselM owner C v B orc) ω c T =
      mixSol (mainr (orc c) owner B ω) T := by
  unfold bfInExpCondProb
  rw [if_pos hlp, MchG_xs_eq owner C v B orc c hcC σ hrat ω, MchG_mix_sum]
  simp

theorem MchG_hit_cast (owner : Fin n → Fin k) (D : Finset (Fin n)) (i : Fin k) :
    ((hitQ D owner i : ℚ) : ℝ) = if D ∩ G owner i = ∅ then 0 else 1 := by
  unfold hitQ
  by_cases h : D ∩ G owner i = ∅
  · simp [h]
  · rw [if_pos (Finset.nonempty_iff_ne_empty.mpr h), if_neg h]; simp

theorem MchG_Pr_cast (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B : ℚ) (orc : Profile n k → Oracle) (c : Profile n k)
    (hcC : InClass C c) (σ : ℕ) (hrat : IsRatInstance σ v c) (ω : Split k)
    (hlp : 0 < lpV1 owner v (B : ℝ) c ω) (i : Fin k) :
    ((Pr (orc c) owner B ω i : ℚ) : ℝ) =
      MchG_Pc owner v (B : ℝ) (xselM owner C v B orc) ω c i := by
  unfold MchG_Pc
  rw [Finset.sum_congr rfl (fun T _ => by rw [MchG_cond_eq owner C v B orc c hcC σ hrat ω hlp T]),
    MchG_mix_sum_mul]
  unfold Pr
  push_cast
  rw [MchG_hit_cast, MchG_hit_cast]

theorem MchG_sr_cast (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (B : ℚ) (hB : 0 < B)
    (orc : Profile n k → Oracle) (horc : IsDemandOracleFamily owner C v orc) (c : Profile n k)
    (hcC : InClass C c) (σ : ℕ) (hrat : IsRatInstance σ v c) (ω : Split k)
    (hV : 0 < V1r (orc c) owner B ω) (i : Fin k) :
    ((sr (orc c) owner B ω i : ℚ) : ℝ) =
      MchG_T47.surplus owner v (B : ℝ) (xselM owner C v B orc) ω c i := by
  have hlp : 0 < lpV1 owner v (B : ℝ) c ω := by
    rw [← MchG_V1r_cast owner C hC v hv B hB orc horc c hcC σ hrat ω]; exact_mod_cast hV
  have hM := MchG_main_CD owner C hC v hv B hB orc horc c hcC σ hrat ω hV (U2 owner ω)
  have hMi := MchG_main_CD owner C hC v hv B hB orc horc c hcC σ hrat ω hV
    (U2 owner ω \ G owner i)
  unfold MchG_T47.surplus
  rw [if_pos hlp]
  unfold MchG_T47.kap MchG_T47.cap
  rw [← MchG_kapr_cast owner C hC v hv B hB orc horc c hcC σ hrat ω,
    ← MchG_valr_cast owner C hC v hv B hB orc horc c hcC σ hrat ω,
    MchG_xs_eq owner C v B orc c hcC σ hrat ω, MchG_cdlpVal_eq owner v c hMi.1]
  unfold sr Rr
  push_cast
  rw [hMi.2.1]
  unfold mainr
  rw [hM.2.1]

theorem MchG_IOL (T : Finset (Fin n)) (p : Fin k → ℝ) (q : Fin k → ℚ) (l : List ℚ)
    (hq : ∀ i, ((q i : ℚ) : ℝ) = p i) :
    IsOutcomeList T p l ↔ encSet T ++ List.ofFn q = l := by
  constructor
  · rintro ⟨q', hl, hq'⟩
    have : q' = q := funext fun i => by exact_mod_cast (hq' i).trans (hq i).symm
    rw [hl, this]
  · intro h; exact ⟨q, h.symm, hq⟩

theorem MchG_payr_cast (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (B : ℚ) (hB : 0 < B)
    (orc : Profile n k → Oracle) (horc : IsDemandOracleFamily owner C v orc) (c : Profile n k)
    (hcC : InClass C c) (σ : ℕ) (hrat : IsRatInstance σ v c) (ω : Split k) (t : ℤ) (i : Fin k) :
    ((payr (orc c) owner B ω t i : ℚ) : ℝ) =
      payM owner C v B orc ω c (Tr (orc c) owner B ω t) i := by
  have hcf : ∀ j, IsCostFn owner j (c j) := fun j => hC j _ (hcC j)
  have hO := horc.2 c hcC ⟨σ, hrat⟩
  by_cases hV : 0 < V1r (orc c) owner B ω
  swap
  · have hT : Tr (orc c) owner B ω t = ∅ := by unfold Tr; rw [if_neg hV]
    have hp : payr (orc c) owner B ω t i = 0 := by
      unfold payr; rw [if_neg (fun h => hV h.1)]
    rw [hp, hT, MchG_payM_eq]
    simp [(hcf i).2.1]
  have hlp : 0 < lpV1 owner v (B : ℝ) c ω := by
    rw [← MchG_V1r_cast owner C hC v hv B hB orc horc c hcC σ hrat ω]; exact_mod_cast hV
  have hM := MchG_main_CD owner C hC v hv B hB orc horc c hcC σ hrat ω hV (U2 owner ω)
  have hTsub : Tr (orc c) owner B ω t ⊆ U2 owner ω := by
    unfold Tr; rw [if_pos hV]
    split_ifs
    · exact hM.2.2.2.2.1
    · exact hM.2.2.2.2.2
  by_cases hcond : ω i = true ∧ ∃ e, owner e = i
  · obtain ⟨hωi, he⟩ := hcond
    have hp : payr (orc c) owner B ω t i =
        costQ (orc c) (i : ℕ) (Tr (orc c) owner B ω t ∩ G owner i) +
        (if (Tr (orc c) owner B ω t ∩ G owner i).Nonempty ∧ 0 < Pr (orc c) owner B ω i then
          sr (orc c) owner B ω i / Pr (orc c) owner B ω i else 0) := by
      unfold payr; rw [if_pos ⟨hV, hωi, he⟩]
    obtain ⟨r0, hr0, hr0c⟩ := hO.2.2 i (Tr (orc c) owner B ω t ∩ G owner i)
    have hcost : ((costQ (orc c) (i : ℕ) (Tr (orc c) owner B ω t ∩ G owner i) : ℚ) : ℝ) =
        c i (Tr (orc c) owner B ω t ∩ G owner i) := by
      unfold costQ; rw [hr0]; simpa using hr0c
    rw [hp, MchG_payM_eq]
    push_cast
    rw [hcost]
    congr 1
    have hPc := MchG_Pr_cast owner C v B orc c hcC σ hrat ω hlp i
    by_cases hTG : Tr (orc c) owner B ω t ∩ G owner i = ∅
    · rw [if_pos hTG, if_neg (by rw [hTG]; simp)]
      simp
    · rw [if_neg hTG]
      by_cases hP : 0 < Pr (orc c) owner B ω i
      · rw [if_pos ⟨Finset.nonempty_iff_ne_empty.mpr hTG, hP⟩]
        have hP' : 0 < MchG_Pc owner v (B : ℝ) (xselM owner C v B orc) ω c i := by
          rw [← hPc]; exact_mod_cast hP
        rw [if_pos hP']
        push_cast
        rw [hPc, MchG_sr_cast owner C hC v hv B hB orc horc c hcC σ hrat ω hV i]
      · rw [if_neg (fun h => hP h.2)]
        have hP' : ¬ 0 < MchG_Pc owner v (B : ℝ) (xselM owner C v B orc) ω c i := by
          rw [← hPc]; exact_mod_cast hP
        rw [if_neg hP']
        simp
  · have hTG : Tr (orc c) owner B ω t ∩ G owner i = ∅ := by
      by_cases he : ∃ e, owner e = i
      · have hωi : ω i = false := by
          cases h : ω i
          · rfl
          · exact absurd ⟨h, he⟩ hcond
        exact Finset.subset_empty.mp ((Finset.inter_subset_inter_right hTsub).trans
          (MchG_T47.U2_inter_G_of_false owner ω hωi).le)
      · ext e
        simp only [G, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        intro _ h; exact he ⟨e, h⟩
    have hp : payr (orc c) owner B ω t i = 0 := by
      unfold payr; rw [if_neg (fun h => hcond h.2)]
    rw [hp, MchG_payM_eq, if_pos hTG, hTG, (hcf i).2.1]
    simp

theorem MchG_sum2 (L : List ℚ) (a b : ℚ) (hL : L = [a, b]) (f : ℤ → ℝ) :
    ∑ t : Fin L.length, ((L.get t : ℚ) : ℝ) * f ((t : ℕ) : ℤ) = a * f 0 + b * f 1 := by
  subst hL; simp [Fin.sum_univ_two]

theorem MchG_sum1 (L : List ℚ) (a : ℚ) (hL : L = [a]) (f : ℤ → ℝ) :
    ∑ t : Fin L.length, ((L.get t : ℚ) : ℝ) * f ((t : ℕ) : ℤ) = a * f 0 := by
  subst hL; simp

open Classical in
theorem MchG_GF (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (B : ℚ) (hB : 0 < B)
    (orc : Profile n k → Oracle) (horc : IsDemandOracleFamily owner C v orc) (c : Profile n k)
    (hcC : InClass C c) (σ : ℕ) (hrat : IsRatInstance σ v c) (l : List ℚ) (ω : Split k) :
    MchG_Gf (orc c) owner B l ω =
      ∑ T, bfInExpCondProb owner v (B : ℝ) (xselM owner C v B orc) ω c T *
        (if IsOutcomeList T (payM owner C v B orc ω c T) l then 1 else 0) := by
  have hcf : ∀ j, IsCostFn owner j (c j) := fun j => hC j _ (hcC j)
  have hiff : ∀ t, (outr (orc c) owner B ω t = l ↔
      IsOutcomeList (Tr (orc c) owner B ω t) (payM owner C v B orc ω c (Tr (orc c) owner B ω t)) l) :=
    fun t => by
      unfold outr
      exact (MchG_IOL _ _ _ _ (MchG_payr_cast owner C hC v hv B hB orc horc c hcC σ hrat ω t)).symm
  by_cases hV : 0 < V1r (orc c) owner B ω
  · have hlp : 0 < lpV1 owner v (B : ℝ) c ω := by
      rw [← MchG_V1r_cast owner C hC v hv B hB orc horc c hcC σ hrat ω]; exact_mod_cast hV
    have hd : distr (orc c) owner B ω =
        [(mainr (orc c) owner B ω).th, 1 - (mainr (orc c) owner B ω).th] := by
      unfold distr; rw [if_pos hV]
    have h2 := MchG_sum2 _ _ _ hd (fun z => if outr (orc c) owner B ω z = l then (1 : ℝ) else 0)
    unfold MchG_Gf
    rw [h2]
    rw [Finset.sum_congr rfl (fun T _ => by rw [MchG_cond_eq owner C v B orc c hcC σ hrat ω hlp T]),
      MchG_mix_sum_mul]
    have hT0 : Tr (orc c) owner B ω 0 = (mainr (orc c) owner B ω).D1 := by
      unfold Tr; rw [if_pos hV, if_pos rfl]
    have hT1 : Tr (orc c) owner B ω 1 = (mainr (orc c) owner B ω).D2 := by
      unfold Tr; rw [if_pos hV, if_neg one_ne_zero]
    have i0 := hiff 0
    have i1 := hiff 1
    rw [hT0] at i0
    rw [hT1] at i1
    push_cast
    simp only [i0, i1]
  · have hlp : ¬ 0 < lpV1 owner v (B : ℝ) c ω := by
      rw [← MchG_V1r_cast owner C hC v hv B hB orc horc c hcC σ hrat ω]; exact_mod_cast hV
    have hd : distr (orc c) owner B ω = [1] := by
      unfold distr; rw [if_neg hV]
    have h1 := MchG_sum1 _ _ hd (fun z => if outr (orc c) owner B ω z = l then (1 : ℝ) else 0)
    unfold MchG_Gf
    rw [h1]
    unfold bfInExpCondProb
    simp only [if_neg hlp, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    have hT0 : Tr (orc c) owner B ω 0 = ∅ := by unfold Tr; rw [if_neg hV]
    have i0 := hiff 0
    rw [hT0] at i0
    push_cast
    simp only [i0, one_mul]

theorem law_eq (hk : 0 < k) (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (hv : IsValuation v)
    (hxos : CompDesignBFM.IsXOS v) (B : ℚ) (hB : 0 < B) (orc : Profile n k → Oracle)
    (horc : IsDemandOracleFamily owner C v orc) (c : Profile n k) (hcC : InClass C c) (σ : ℕ)
    (hrat : IsRatInstance σ v c) (l : List ℚ) :
    ∑ r : Fin n → Bool, (1 / 2 ^ n : ℝ) *
      ∑ t : Fin (distr (orc c) owner B (splitOf owner r)).length,
        (((distr (orc c) owner B (splitOf owner r)).get t : ℚ) : ℝ) *
          (if outr (orc c) owner B (splitOf owner r) (t : ℤ) = l then 1 else 0) =
    outcomeLaw (fun x : Split k × Finset (Fin n) =>
        (1 / 2 ^ k) * bfInExpCondProb owner v (B : ℝ) (xselM owner C v B orc) x.1 c x.2)
      (fun x => x.2) (fun x => payM owner C v B orc x.1 c x.2) l := by
  have e1 := MchG_avg (orc c) owner B l
  unfold MchG_Gf at e1
  rw [e1]
  unfold outcomeLaw
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  have := MchG_GF owner C hC v hv B hB orc horc c hcC σ hrat l ω
  unfold MchG_Gf at this
  rw [this, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  ring

end MchG3

end P47


def MBFM47_C4_marker : ℕ := 0


