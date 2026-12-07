-- Prove2me | solution 1 for VolunteerNotify.Supplement.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:11:57.679698+00:00
-- url     : https://prove2.me/submissions/f73c1d8e-9bd9-4f51-b9ec-d999edf08740

import Mathlib
import Definitions.hex_21.hex_0f.Def_VolunteerNotify_lpValue
import Definitions.hex_4f.hex_a5.Def_VolunteerNotify_f
import Definitions.hex_b8.hex_bb.Def_VolunteerNotify_Process
import Definitions.hex_6e.hex_a4.Def_VolunteerNotify_Supplement_sdnProb

open MeasureTheory

open VolunteerNotify
open VolunteerNotify.Supplement

/-- Lemma 8, Manshadi–Rodilitz, arXiv:2002.08474v7, p.48: under the index-based priority scheme
(Definition 4) and the SDN policy, for any `x ∈ P`, the contribution of volunteer `v ∈ [V]`, the
expected number of tasks she completes, is at least `(1/(2 − q)) f_v(x)`.

**Formalization Note.** The SDN policy is built from the same `x` (`w = sdnProb I x`), as in the
proof, where `x*` plays both roles; with the policy built from a fixed `x*` and `x` arbitrary the
inequality is false in general (the same reading as the published Lemma 3). -/
theorem solution {V S T : ℕ} (I : Instance V S T) (x : Decision V S T) (hx : x ∈ feasibleSet I)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Process I (sdnProb I x) μ) (v : Fin V) :
    1 / (2 - mdhr I.g) * fv I x v ≤ contribution P v := by
      classical
      let X : Ω → (Prim V S T → ℕ) := fun ω i => P.prim i ω
      have hXm : Measurable X := measurable_pi_lambda _ P.measurable_prim
      have hmeasF : ∀ F : (Prim V S T → ℕ) → Prop, MeasurableSet {ω | F (X ω)} := fun F =>
        hXm (Set.to_countable _).measurableSet
      have hind : ∀ (K : Finset (Prim V S T)) (F G : (Prim V S T → ℕ) → Prop),
          (∀ a a', (∀ i, i ∉ K → a i = a' i) → (F a ↔ F a')) →
          (∀ a a', (∀ i, i ∈ K → a i = a' i) → (G a ↔ G a')) →
          μ.real {ω | F (X ω) ∧ G (X ω)} = μ.real {ω | F (X ω)} * μ.real {ω | G (X ω)} := by
        intro K F G hF hG
        have hI := P.indep.indepFun_finset Kᶜ K disjoint_compl_left P.measurable_prim
        let ext : ∀ J : Finset (Prim V S T), (J → ℕ) → (Prim V S T → ℕ) :=
          fun J y i => if h : i ∈ J then y ⟨i, h⟩ else 0
        have h1 : {ω | F (X ω)} = (fun ω (i : (Kᶜ : Finset _)) => P.prim i ω) ⁻¹' {y | F (ext Kᶜ y)} := by
          ext ω
          simp only [Set.mem_setOf_eq, Set.mem_preimage]
          apply hF
          intro i hi
          have : i ∈ Kᶜ := Finset.mem_compl.mpr hi
          simp [ext, this, X]
        have h2 : {ω | G (X ω)} = (fun ω (i : K) => P.prim i ω) ⁻¹' {y | G (ext K y)} := by
          ext ω
          simp only [Set.mem_setOf_eq, Set.mem_preimage]
          apply hG
          intro i hi
          simp [ext, hi, X]
        rw [Set.setOf_and, h1, h2, measureReal_def, measureReal_def, measureReal_def,
          hI.measure_inter_preimage_eq_mul _ _ (Set.to_countable _).measurableSet
            (Set.to_countable _).measurableSet, ENNReal.toReal_mul]
      have hint : ∀ (F : (Prim V S T → ℕ) → Prop) [DecidablePred F],
          ∫ ω, (if F (X ω) then (1:ℝ) else 0) ∂μ = μ.real {ω | F (X ω)} := by
        intro F _
        rw [← integral_indicator_one (hmeasF F)]
        congr 1
        ext ω
        simp [Set.indicator_apply]
      have hintg : ∀ (F : (Prim V S T → ℕ) → Prop) [DecidablePred F],
          Integrable (fun ω => if F (X ω) then (1:ℝ) else 0) μ := by
        intro F _
        have heq : (fun ω => if F (X ω) then (1:ℝ) else 0) = Set.indicator {ω | F (X ω)} 1 := by
          funext ω
          simp [Set.indicator_apply]
        rw [heq]
        exact (integrable_const (1:ℝ) (μ := μ)).indicator (hmeasF F)
      have hcompl : ∀ F : (Prim V S T → ℕ) → Prop,
          μ.real {ω | ¬ F (X ω)} = 1 - μ.real {ω | F (X ω)} := by
        intro F
        have := measureReal_compl (μ := μ) (hmeasF F)
        simpa [Set.compl_setOf] using this
      have hlaw : ∀ (i : Prim V S T) (n : ℕ), μ.real {ω | X ω i = n} = primMass I (sdnProb I x) i n :=
        fun i n => P.law i n
      set q := mdhr I.g with hq_def
      have hG_le : ∀ n, cdf I.g n ≤ 1 := fun n =>
        sum_le_hasSum _ (fun i _ => I.g_nonneg i) I.g_hasSum
      have hcdf_succ : ∀ n, cdf I.g (n+1) = cdf I.g n + I.g (n+1) := fun n => Finset.sum_range_succ _ _
      have hhaz_nonneg : ∀ k, 0 ≤ hazard I.g k := by
        intro k
        unfold hazard
        split_ifs
        · norm_num
        · exact div_nonneg (I.g_nonneg _) (by linarith [hG_le (k-1)])
      have hbdd : BddBelow (Set.range fun τ : ℕ => hazard I.g (τ+1)) :=
        ⟨0, by rintro _ ⟨τ, rfl⟩; exact hhaz_nonneg _⟩
      have hq_le : ∀ k, q ≤ hazard I.g (k+1) := fun k => ciInf_le hbdd k
      have hq1 : q ≤ 1 := by
        refine (hq_le 0).trans ?_
        unfold hazard
        split_ifs with h
        · rfl
        · apply div_le_one_of_le₀
          · have := hG_le 1
            rw [hcdf_succ 0] at this
            simp only [zero_add, Nat.sub_self] at this ⊢
            linarith
          · linarith [hG_le (0 + 1 - 1)]
      have htail : ∀ k, 1 - cdf I.g (k+1) ≤ (1 - q) * (1 - cdf I.g k) := by
        intro k
        have hh := hq_le k
        rw [hcdf_succ]
        unfold hazard at hh
        simp only [Nat.add_sub_cancel] at hh
        have hD := hG_le k
        have hg := I.g_nonneg (k+1)
        split_ifs at hh with h
        · rw [h]; nlinarith
        · have hDpos : 0 < 1 - cdf I.g k := lt_of_le_of_ne (by linarith) (Ne.symm h)
          rw [le_div_iff₀ hDpos] at hh
          nlinarith
      have hx0 : ∀ u s t, 0 ≤ x u s t := fun u s t => ((hx u).1 s t).1
      have hx1 : ∀ u s t, x u s t ≤ 1 := fun u s t => ((hx u).1 s t).2
      have hsum : ∀ (u : Fin V) (t : Fin T), ∑ t' ∈ Finset.Iio t, ∑ s,
          I.lam s t' * x u s t' * (1 - cdf I.g ((t:ℕ) - (t':ℕ))) ≤ 1 - q := by
        intro u t
        rcases Nat.eq_zero_or_pos t.val with h0 | hpos
        · have : Finset.Iio t = ∅ := by
            ext t'
            simp [Fin.lt_def, h0]
          rw [this]
          simp only [Finset.sum_empty]
          linarith
        · have hmT : t.val - 1 < T := by omega
          let t₁ : Fin T := ⟨t.val - 1, hmT⟩
          have hIio : Finset.Iio t = Finset.Iic t₁ := by
            ext t'
            simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, t₁]
            omega
          calc _ ≤ ∑ t' ∈ Finset.Iic t₁, ∑ s, (1 - q) * (I.lam s t' * x u s t' *
                  (1 - cdf I.g ((t₁:ℕ) - (t':ℕ)))) := by
                rw [hIio]
                apply Finset.sum_le_sum
                intro t' ht'
                apply Finset.sum_le_sum
                intro s _
                have hle : (t':ℕ) ≤ t.val - 1 := by
                  simpa [Fin.le_def, t₁] using ht'
                have e1 : (t:ℕ) - t' = (t.val - 1 - t') + 1 := by omega
                have e2 : ((t₁:ℕ) - (t':ℕ)) = t.val - 1 - t' := rfl
                rw [e1, e2]
                have h1 := htail (t.val - 1 - t')
                have h2 : 0 ≤ I.lam s t' * x u s t' := mul_nonneg (I.lam_nonneg _ _) (hx0 _ _ _)
                calc I.lam s t' * x u s t' * (1 - cdf I.g (t.val - 1 - t' + 1))
                    ≤ I.lam s t' * x u s t' * ((1 - q) * (1 - cdf I.g (t.val - 1 - t'))) :=
                      mul_le_mul_of_nonneg_left h1 h2
                  _ = _ := by ring
            _ = (1 - q) * ∑ t' ∈ Finset.Iic t₁, ∑ s, I.lam s t' * x u s t' *
                  (1 - cdf I.g ((t₁:ℕ) - (t':ℕ))) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro t' _
                rw [Finset.mul_sum]
            _ ≤ (1 - q) * 1 := mul_le_mul_of_nonneg_left ((hx u).2 t₁) (by linarith)
            _ = 1 - q := mul_one _
      have h2q : 0 < 2 - q := by linarith
      have hβeq : ∀ u t, sdnBeta I x u t = 1 - (∑ t' ∈ Finset.Iio t, ∑ s,
          I.lam s t' * x u s t' * (1 - cdf I.g ((t:ℕ) - (t':ℕ)))) / (2 - q) := by
        intro u t
        unfold sdnBeta
        rw [Finset.sum_div]
        congr 1
        apply Finset.sum_congr rfl
        intro t' _
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro s _
        ring
      have hβ : ∀ u t, 1 / (2 - q) ≤ sdnBeta I x u t := by
        intro u t
        rw [hβeq]
        have h1 := div_le_div_of_nonneg_right (hsum u t) h2q.le
        have h2 : (1 - q) / (2 - q) = 1 - 1 / (2 - q) := by field_simp; ring
        linarith
      have hβpos : ∀ u t, 0 < sdnBeta I x u t := fun u t =>
        lt_of_lt_of_le (by positivity) (hβ u t)
      have hDge : ∀ u t, 1 ≤ (2 - q) * sdnBeta I x u t := by
        intro u t
        have := mul_le_mul_of_nonneg_left (hβ u t) h2q.le
        rwa [mul_one_div_cancel h2q.ne'] at this
      have hw_le : ∀ u s t, sdnProb I x u s t ≤ x u s t := fun u s t =>
        div_le_self (hx0 u s t) (hDge u t)
      have hw_nonneg : ∀ u s t, 0 ≤ sdnProb I x u s t := fun u s t =>
        div_nonneg (hx0 u s t) (by linarith [hDge u t])
      have hβw : ∀ u s t, sdnBeta I x u t * sdnProb I x u s t = x u s t / (2 - q) := by
        intro u s t
        have := (hβpos u t).ne'
        unfold sdnProb
        rw [← hq_def]
        field_simp

      have hmono : ∀ a : Prim V S T → ℕ, Monotone (nextActive a v) := by
        intro a
        apply monotone_nat_of_le_succ
        intro n
        by_cases h1 : n < T
        · by_cases h2 : nextActive a v n ≤ n ∧ IsNotified a v ⟨n, h1⟩
          · have e : nextActive a v (n+1) = n + a (.gap v ⟨n, h1⟩) := by
              rw [nextActive, dif_pos h1, if_pos h2]
            rw [e]; omega
          · have e : nextActive a v (n+1) = nextActive a v n := by
              rw [nextActive, dif_pos h1, if_neg h2]
            rw [e]
        · have e : nextActive a v (n+1) = nextActive a v n := by
            rw [nextActive, dif_neg h1]
          rw [e]
      have hstep : ∀ (a : Prim V S T → ℕ) (t : Fin T), IsActive a v t → IsNotified a v t →
          nextActive a v (t+1) = t + a (.gap v t) := by
        intro a t h1 h2
        have h2' : nextActive a v t ≤ t ∧ IsNotified a v ⟨t, t.isLt⟩ := ⟨h1, h2⟩
        rw [nextActive, dif_pos t.isLt, if_pos h2']
      have hexists : ∀ (a : Prim V S T → ℕ) (n : ℕ), n < nextActive a v n →
          ∃ t0 : Fin T, (t0:ℕ) < n ∧ IsActive a v t0 ∧ IsNotified a v t0 ∧
            nextActive a v n = t0 + a (.gap v t0) := by
        intro a n
        induction n with
        | zero => intro h; simp [nextActive] at h
        | succ n ih =>
          intro h
          by_cases h1 : n < T
          · by_cases h2 : nextActive a v n ≤ n ∧ IsNotified a v ⟨n, h1⟩
            · have e : nextActive a v (n+1) = n + a (.gap v ⟨n, h1⟩) := by
                rw [nextActive, dif_pos h1, if_pos h2]
              exact ⟨⟨n, h1⟩, by simp, h2.1, h2.2, e⟩
            · have e : nextActive a v (n+1) = nextActive a v n := by
                rw [nextActive, dif_pos h1, if_neg h2]
              obtain ⟨t0, h3, h4, h5, h6⟩ := ih (by omega)
              exact ⟨t0, by omega, h4, h5, by rw [e, h6]⟩
          · have e : nextActive a v (n+1) = nextActive a v n := by
              rw [nextActive, dif_neg h1]
            obtain ⟨t0, h3, h4, h5, h6⟩ := ih (by omega)
            exact ⟨t0, by omega, h4, h5, by rw [e, h6]⟩
      have hident : ∀ (a : Prim V S T → ℕ) (t : Fin T),
          (if IsActive a v t then (1:ℝ) else 0) + ∑ t' ∈ Finset.Iio t,
            (if IsActive a v t' ∧ IsNotified a v t' ∧ (t:ℕ) - t' < a (.gap v t') then (1:ℝ) else 0)
            = 1 := by
        intro a t
        by_cases hA : IsActive a v t
        · rw [if_pos hA, Finset.sum_eq_zero]
          · ring
          intro t' ht'
          rw [if_neg]
          rintro ⟨h1, h2, h3⟩
          have ht'' : (t':ℕ) < t := (Finset.mem_Iio.mp ht' : t' < t)
          have e := hstep a t' h1 h2
          have hm := hmono a (show (t':ℕ)+1 ≤ t by omega)
          unfold IsActive at hA
          omega
        · obtain ⟨t0, h3, h4, h5, h6⟩ := hexists a t (by unfold IsActive at hA; omega)
          rw [if_neg hA, zero_add, Finset.sum_eq_single t0]
          · rw [if_pos ⟨h4, h5, by unfold IsActive at hA; omega⟩]
          · intro t1 ht1 hne
            rw [if_neg]
            rintro ⟨h1', h2', h3'⟩
            have ht1' : (t1:ℕ) < t := (Finset.mem_Iio.mp ht1 : t1 < t)
            have hne' : (t1:ℕ) ≠ t0 := fun h => hne (Fin.ext h)
            unfold IsActive at hA h4 h1'
            rcases lt_or_gt_of_ne hne' with hlt | hlt
            · have e := hstep a t1 h1' h2'
              have hm := hmono a (show (t1:ℕ)+1 ≤ t0 by omega)
              omega
            · have e := hstep a t0 h4 h5
              have hm := hmono a (show (t0:ℕ)+1 ≤ t1 by omega)
              omega
          · intro h
            exact absurd (Finset.mem_Iio.mpr (show t0 < t from h3)) h
      have hdep : ∀ (a a' : Prim V S T → ℕ) (n : ℕ), (∀ t' : Fin T, (t':ℕ) < n →
          a (.arrival t') = a' (.arrival t') ∧ (∀ s, a (.notify v s t') = a' (.notify v s t')) ∧
            a (.gap v t') = a' (.gap v t')) → nextActive a v n = nextActive a' v n := by
        intro a a' n
        induction n with
        | zero => intro _; simp [nextActive]
        | succ n ih =>
          intro H
          have ih' := ih (fun t' ht' => H t' (by omega))
          by_cases h1 : n < T
          · obtain ⟨e1, e2, e3⟩ := H ⟨n, h1⟩ (by simp)
            have hN : IsNotified a v ⟨n, h1⟩ ↔ IsNotified a' v ⟨n, h1⟩ := by
              unfold IsNotified arrivalOf
              rw [e1]
              simp only [e2]
            rw [nextActive, nextActive, dif_pos h1, dif_pos h1, ih', e3]; simp only [hN]
          · rw [nextActive, nextActive, dif_neg h1, dif_neg h1, ih']
      have hdepAct : ∀ (a a' : Prim V S T → ℕ) (t : Fin T), (∀ t' : Fin T, t' < t →
          a (.arrival t') = a' (.arrival t') ∧ (∀ s, a (.notify v s t') = a' (.notify v s t')) ∧
            a (.gap v t') = a' (.gap v t')) → (IsActive a v t ↔ IsActive a' v t) := by
        intro a a' t H
        unfold IsActive
        rw [hdep a a' t (fun t' ht' => H t' ht')]
      have harr : ∀ (a : Prim V S T → ℕ) (t : Fin T) (s : Fin S),
          arrivalOf a t = some s ↔ a (.arrival t) = s.val + 1 := by
        intro a t s
        unfold arrivalOf
        rcases h : a (.arrival t) with _ | n
        · simp
        · simp only [Nat.add_right_cancel_iff]
          split_ifs with hn
          · simp [Fin.ext_iff, eq_comm]
          · simp only [false_iff]
            intro h'; have := s.isLt; omega
      have hNpt : ∀ (a : Prim V S T → ℕ) (t' : Fin T), (if IsNotified a v t' then (1:ℝ) else 0) =
          ∑ s : Fin S, (if a (.arrival t') = s.val + 1 ∧ a (.notify v s t') = 1 then (1:ℝ) else 0) := by
        intro a t'
        by_cases hN : IsNotified a v t'
        · obtain ⟨s0, h1, h2⟩ := hN
          rw [if_pos ⟨s0, h1, h2⟩, Finset.sum_eq_single s0]
          · rw [if_pos ⟨(harr a t' s0).1 h1, h2⟩]
          · intro s _ hne
            rw [if_neg]
            rintro ⟨h3, _⟩
            apply hne
            rw [(harr a t' s0).1 h1] at h3
            exact Fin.ext (by omega)
          · simp
        · rw [if_neg hN]
          symm
          apply Finset.sum_eq_zero
          intro s _
          rw [if_neg]
          rintro ⟨h3, h4⟩
          exact hN ⟨s, (harr a t' s).2 h3, h4⟩
      have hNprob : ∀ t' : Fin T, μ.real {ω | IsNotified (X ω) v t'} =
          ∑ s, I.lam s t' * sdnProb I x v s t' := by
        intro t'
        rw [← hint (fun a => IsNotified a v t')]
        simp_rw [hNpt]
        rw [integral_finset_sum _ (fun s _ =>
          hintg (fun a => a (.arrival t') = s.val + 1 ∧ a (.notify v s t') = 1))]
        apply Finset.sum_congr rfl
        intro s _
        rw [hint (fun a => a (.arrival t') = s.val + 1 ∧ a (.notify v s t') = 1)]
        have h := hind {Prim.notify v s t'} (fun a => a (.arrival t') = s.val + 1)
          (fun a => a (.notify v s t') = 1) ?_ ?_
        · beta_reduce at h
          rw [h, hlaw, hlaw]
          simp [primMass, coinMass]
        · intro a a' h
          rw [h (.arrival t') (by simp)]
        · intro a a' h
          rw [h (.notify v s t') (by simp)]
      have hZ : ∀ (t' : Fin T) (k : ℕ), μ.real {ω | k < X ω (.gap v t')} = 1 - cdf I.g k := by
        intro t' k
        have hpt : ∀ a : Prim V S T → ℕ, (if k < a (.gap v t') then (1:ℝ) else 0) =
            1 - ∑ j ∈ Finset.range (k+1), (if a (.gap v t') = j then (1:ℝ) else 0) := by
          intro a
          simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_range]
          by_cases h : k < a (.gap v t')
          · rw [if_pos h, if_neg (by omega)]; ring
          · rw [if_neg h, if_pos (by omega)]; ring
        rw [← hint (fun a => k < a (.gap v t'))]
        simp_rw [hpt]
        rw [integral_sub (integrable_const 1)
          (integrable_finset_sum _ (fun j _ => hintg (fun a => a (.gap v t') = j))), integral_const,
          integral_finset_sum _ (fun j _ => hintg (fun a => a (.gap v t') = j))]
        simp only [probReal_univ, smul_eq_mul, one_mul]
        congr 1
        unfold cdf
        apply Finset.sum_congr rfl
        intro j _
        rw [hint (fun a => a (.gap v t') = j), hlaw]
        rfl
      have hActK : ∀ (K : Finset (Prim V S T)) (t : Fin T), (∀ t' < t, Prim.arrival t' ∉ K ∧
          (∀ s, Prim.notify v s t' ∉ K) ∧ Prim.gap v t' ∉ K) →
          ∀ a a' : Prim V S T → ℕ, (∀ i, i ∉ K → a i = a' i) → (IsActive a v t ↔ IsActive a' v t) := by
        intro K t hK a a' h
        apply hdepAct
        intro t' ht'
        obtain ⟨k1, k2, k3⟩ := hK t' ht'
        exact ⟨h _ k1, fun s => h _ (k2 s), h _ k3⟩
      have hE : ∀ (t' : Fin T) (k : ℕ), μ.real {ω | IsActive (X ω) v t' ∧ IsNotified (X ω) v t' ∧
          k < X ω (.gap v t')} = μ.real {ω | IsActive (X ω) v t'} *
            ((∑ s, I.lam s t' * sdnProb I x v s t') * (1 - cdf I.g k)) := by
        intro t' k
        let K1 : Finset (Prim V S T) := Finset.univ.filter
          (fun i => i = .arrival t' ∨ (∃ s, i = .notify v s t') ∨ i = .gap v t')
        have h1 := hind K1 (fun a => IsActive a v t')
          (fun a => IsNotified a v t' ∧ k < a (.gap v t')) ?_ ?_
        · beta_reduce at h1
          rw [h1]
          congr 1
          have h2 := hind {Prim.gap v t'} (fun a => IsNotified a v t')
            (fun a => k < a (.gap v t')) ?_ ?_
          · beta_reduce at h2
            rw [h2, hNprob, hZ]
          · intro a a' h
            unfold IsNotified arrivalOf
            rw [h (.arrival t') (by simp)]
            have e : ∀ s, a (.notify v s t') = a' (.notify v s t') := fun s => h _ (by simp)
            simp only [e]
          · intro a a' h
            rw [h (.gap v t') (by simp)]
        · apply hActK
          intro t'' ht''
          have hne : t'' ≠ t' := ne_of_lt ht''
          refine ⟨by simp [K1, hne], fun s => by simp [K1, hne], by simp [K1, hne]⟩
        · intro a a' h
          unfold IsNotified arrivalOf
          rw [h (.arrival t') (by simp [K1]), h (.gap v t') (by simp [K1])]
          have e : ∀ s, a (.notify v s t') = a' (.notify v s t') := fun s => h _ (by simp [K1])
          simp only [e]
      have hβr : ∀ (n : ℕ) (t : Fin T), (t:ℕ) = n →
          μ.real {ω | IsActive (X ω) v t} = sdnBeta I x v t := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
        intro t htn
        have hsum1 := congrArg (fun f => ∫ ω, f ω ∂μ) (funext fun ω => hident (X ω) t)
        simp only at hsum1
        rw [integral_add (hintg (fun a => IsActive a v t)) (integrable_finset_sum _ fun t' _ =>
            hintg (fun a => IsActive a v t' ∧ IsNotified a v t' ∧ (t:ℕ) - t' < a (.gap v t'))),
          integral_finset_sum _ (fun t' _ =>
            hintg (fun a => IsActive a v t' ∧ IsNotified a v t' ∧ (t:ℕ) - t' < a (.gap v t'))),
          hint (fun a => IsActive a v t), integral_const] at hsum1
        simp only [probReal_univ, smul_eq_mul, mul_one] at hsum1
        have hterm : ∀ t' ∈ Finset.Iio t, ∫ ω, (if IsActive (X ω) v t' ∧ IsNotified (X ω) v t' ∧
            (t:ℕ) - t' < X ω (.gap v t') then (1:ℝ) else 0) ∂μ =
            ∑ s, I.lam s t' * (x v s t' / (2 - q)) * (1 - cdf I.g ((t:ℕ) - t')) := by
          intro t' ht'
          have ht'' : (t':ℕ) < t := (Finset.mem_Iio.mp ht' : t' < t)
          rw [hint (fun a => IsActive a v t' ∧ IsNotified a v t' ∧ (t:ℕ) - t' < a (.gap v t')), hE,
            ih t' (by omega) t' rfl, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          rw [← hβw v s t']
          ring
        rw [Finset.sum_congr rfl hterm] at hsum1
        unfold sdnBeta
        rw [← hq_def]
        linarith
      have hβr' : ∀ t, μ.real {ω | IsActive (X ω) v t} = sdnBeta I x v t := fun t => hβr t t rfl
      have hp0 : ∀ u s, 0 ≤ I.p u s := fun u s => (I.p_mem u s).1
      have hp1 : ∀ u s, I.p u s ≤ 1 := fun u s => (I.p_mem u s).2
      have hbase : ∀ (t : Fin T) (s : Fin S), μ.real {ω | ((IsActive (X ω) v t ∧
          X ω (.arrival t) = s.val + 1) ∧ X ω (.notify v s t) = 1) ∧ X ω (.respond v s t) = 1} =
          sdnBeta I x v t * I.lam s t * sdnProb I x v s t * I.p v s := by
        intro t s
        have h1 := hind {Prim.respond v s t} (fun a => (IsActive a v t ∧
          a (.arrival t) = s.val + 1) ∧ a (.notify v s t) = 1) (fun a => a (.respond v s t) = 1) ?_ ?_
        · beta_reduce at h1
          rw [h1]
          have h2 := hind {Prim.notify v s t} (fun a => IsActive a v t ∧
            a (.arrival t) = s.val + 1) (fun a => a (.notify v s t) = 1) ?_ ?_
          · beta_reduce at h2
            rw [h2]
            have h3 := hind {Prim.arrival t} (fun a => IsActive a v t)
              (fun a => a (.arrival t) = s.val + 1) ?_ ?_
            · beta_reduce at h3
              rw [h3, hβr', hlaw, hlaw, hlaw]
              simp [primMass, coinMass]
            · apply hActK
              intro t'' ht''
              have hne : t'' ≠ t := ne_of_lt ht''
              simp [hne]
            · intro a a' h
              rw [h (.arrival t) (by simp)]
          · intro a a' h
            rw [hActK {Prim.notify v s t} t (fun t'' ht'' => by simp [ne_of_lt ht'']) a a' h,
              h (.arrival t) (by simp)]
          · intro a a' h
            rw [h (.notify v s t) (by simp)]
        · intro a a' h
          rw [hActK {Prim.respond v s t} t (fun t'' ht'' => by simp [ne_of_lt ht'']) a a' h,
            h (.arrival t) (by simp), h (.notify v s t) (by simp)]
        · intro a a' h
          rw [h (.respond v s t) (by simp)]
      have hC : ∀ (t : Fin T) (s : Fin S) (U : Finset (Fin V)), v ∉ U →
          μ.real {ω | (((IsActive (X ω) v t ∧ X ω (.arrival t) = s.val + 1) ∧
            X ω (.notify v s t) = 1) ∧ X ω (.respond v s t) = 1) ∧
            ∀ u ∈ U, ¬ (X ω (.notify u s t) = 1 ∧ X ω (.respond u s t) = 1)} =
          sdnBeta I x v t * I.lam s t * sdnProb I x v s t * I.p v s *
            ∏ u ∈ U, (1 - sdnProb I x u s t * I.p u s) := by
        intro t s U
        induction U using Finset.induction_on with
        | empty =>
          intro _
          rw [← hbase t s]
          simp
        | insert u U hu ih =>
          intro hv
          have huv : u ≠ v := fun h => hv (by simp [h])
          have hvU : v ∉ U := fun h => hv (Finset.mem_insert_of_mem h)
          have hset : {ω | (((IsActive (X ω) v t ∧ X ω (.arrival t) = s.val + 1) ∧
              X ω (.notify v s t) = 1) ∧ X ω (.respond v s t) = 1) ∧
              ∀ u' ∈ insert u U, ¬ (X ω (.notify u' s t) = 1 ∧ X ω (.respond u' s t) = 1)} =
              {ω | ((((IsActive (X ω) v t ∧ X ω (.arrival t) = s.val + 1) ∧
              X ω (.notify v s t) = 1) ∧ X ω (.respond v s t) = 1) ∧
              ∀ u' ∈ U, ¬ (X ω (.notify u' s t) = 1 ∧ X ω (.respond u' s t) = 1)) ∧
              ¬ (X ω (.notify u s t) = 1 ∧ X ω (.respond u s t) = 1)} := by
            ext ω
            simp only [Finset.forall_mem_insert, Set.mem_setOf_eq]
            tauto
          rw [hset]
          have h1 := hind {Prim.notify u s t, Prim.respond u s t}
            (fun a => (((IsActive a v t ∧ a (.arrival t) = s.val + 1) ∧
              a (.notify v s t) = 1) ∧ a (.respond v s t) = 1) ∧
              ∀ u' ∈ U, ¬ (a (.notify u' s t) = 1 ∧ a (.respond u' s t) = 1))
            (fun a => ¬ (a (.notify u s t) = 1 ∧ a (.respond u s t) = 1)) ?_ ?_
          · beta_reduce at h1
            rw [h1, ih hvU, hcompl (fun a => a (.notify u s t) = 1 ∧ a (.respond u s t) = 1)]
            have h2 := hind {Prim.respond u s t} (fun a => a (.notify u s t) = 1)
              (fun a => a (.respond u s t) = 1) ?_ ?_
            · beta_reduce at h2
              rw [h2, hlaw, hlaw, Finset.prod_insert hu]
              simp only [primMass, coinMass]
              ring
            · intro a a' h
              rw [h (.notify u s t) (by simp)]
            · intro a a' h
              rw [h (.respond u s t) (by simp)]
          · intro a a' h
            have e1 : ∀ u' ∈ U, a (.notify u' s t) = a' (.notify u' s t) ∧
                a (.respond u' s t) = a' (.respond u' s t) := by
              intro u' hu'
              have : u' ≠ u := fun h' => hu (h' ▸ hu')
              exact ⟨h _ (by simp [this]), h _ (by simp [this])⟩
            rw [hActK {Prim.notify u s t, Prim.respond u s t} t (fun t'' ht'' => by simp [ne_of_lt ht'']) a a' h,
              h (.arrival t) (by simp), h (.notify v s t) (by simp [huv.symm]),
              h (.respond v s t) (by simp [huv.symm])]
            apply and_congr Iff.rfl
            apply forall₂_congr
            intro u' hu'
            rw [(e1 u' hu').1, (e1 u' hu').2]
          · intro a a' h
            rw [h (.notify u s t) (by simp), h (.respond u s t) (by simp)]

      have hptC : ∀ (a : Prim V S T → ℕ) (t : Fin T),
          (∑ s : Fin S, (if (((IsActive a v t ∧ a (.arrival t) = s.val + 1) ∧ a (.notify v s t) = 1) ∧ a (.respond v s t) = 1) ∧ ∀ u ∈ Finset.Iio v, ¬ (a (.notify u s t) = 1 ∧ a (.respond u s t) = 1) then (1:ℝ) else 0)) ≤
          (if v ∈ respondents a t ∧ ∀ u < v, u ∉ respondents a t then (1:ℝ) else 0) := by
        intro a t
        by_cases hex : ∃ s : Fin S, (((IsActive a v t ∧ a (.arrival t) = s.val + 1) ∧ a (.notify v s t) = 1) ∧ a (.respond v s t) = 1) ∧ ∀ u ∈ Finset.Iio v, ¬ (a (.notify u s t) = 1 ∧ a (.respond u s t) = 1)
        · obtain ⟨s0, ⟨⟨⟨hA, hs0⟩, hN⟩, hR⟩, hU⟩ := hex
          rw [Finset.sum_eq_single s0]
          · rw [if_pos ⟨⟨⟨⟨hA, hs0⟩, hN⟩, hR⟩, hU⟩, if_pos]
            constructor
            · simp only [respondents, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hA, s0, (harr a t s0).2 hs0, hN, hR⟩
            · intro u hu hmem
              simp only [respondents, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              obtain ⟨_, s1, h1, h2, h3⟩ := hmem
              have : s1 = s0 := by
                rw [harr] at h1
                exact Fin.ext (by omega)
              subst this
              exact hU u (Finset.mem_Iio.mpr hu) ⟨h2, h3⟩
          · intro s _ hne
            rw [if_neg]
            rintro ⟨⟨⟨⟨_, hs⟩, _⟩, _⟩, _⟩
            exact hne (Fin.ext (by omega))
          · simp
        · rw [Finset.sum_eq_zero]
          · split_ifs <;> norm_num
          · intro s _
            rw [if_neg]
            exact fun h => hex ⟨s, h⟩
      have hcomp_int : Integrable (fun ω => completedBy (X ω) v) μ := by
        unfold completedBy
        exact integrable_finset_sum _ (fun t _ =>
          hintg (fun a => v ∈ respondents a t ∧ ∀ u < v, u ∉ respondents a t))
      calc 1 / (2 - mdhr I.g) * fv I x v = ∑ t, ∑ s, 1 / (2 - q) * (I.lam s t *
            (∏ u ∈ Finset.Iio v, (1 - I.p u s * x u s t)) * I.p v s * x v s t) := by
            unfold fv
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t _
            rw [Finset.mul_sum]
        _ ≤ ∑ t, ∑ s, μ.real {ω | (((IsActive (X ω) v t ∧ X ω (.arrival t) = s.val + 1) ∧ X ω (.notify v s t) = 1) ∧ X ω (.respond v s t) = 1) ∧ ∀ u ∈ Finset.Iio v, ¬ (X ω (.notify u s t) = 1 ∧ X ω (.respond u s t) = 1)} := by
            apply Finset.sum_le_sum
            intro t _
            apply Finset.sum_le_sum
            intro s _
            rw [hC t s _ (by simp)]
            have e : sdnBeta I x v t * I.lam s t * sdnProb I x v s t * I.p v s *
                ∏ u ∈ Finset.Iio v, (1 - sdnProb I x u s t * I.p u s) =
                (I.lam s t * (x v s t / (2 - q)) * I.p v s) *
                ∏ u ∈ Finset.Iio v, (1 - sdnProb I x u s t * I.p u s) := by
              rw [← hβw]
              ring
            rw [e]
            have hprod : ∏ u ∈ Finset.Iio v, (1 - I.p u s * x u s t) ≤
                ∏ u ∈ Finset.Iio v, (1 - sdnProb I x u s t * I.p u s) :=
              Finset.prod_le_prod (fun u _ => by nlinarith [hp1 u s, hx1 u s t, hp0 u s, hx0 u s t])
                (fun u _ => by nlinarith [hw_le u s t, hp0 u s])
            have hc : 0 ≤ I.lam s t * (x v s t / (2 - q)) * I.p v s :=
              mul_nonneg (mul_nonneg (I.lam_nonneg s t) (div_nonneg (hx0 v s t) h2q.le)) (hp0 v s)
            calc 1 / (2 - q) * (I.lam s t * (∏ u ∈ Finset.Iio v, (1 - I.p u s * x u s t)) *
                  I.p v s * x v s t)
                = (I.lam s t * (x v s t / (2 - q)) * I.p v s) *
                  ∏ u ∈ Finset.Iio v, (1 - I.p u s * x u s t) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hprod hc
        _ = ∫ ω, ∑ t, ∑ s, (if (((IsActive (X ω) v t ∧ X ω (.arrival t) = s.val + 1) ∧ X ω (.notify v s t) = 1) ∧ X ω (.respond v s t) = 1) ∧ ∀ u ∈ Finset.Iio v, ¬ (X ω (.notify u s t) = 1 ∧ X ω (.respond u s t) = 1) then (1:ℝ) else 0) ∂μ := by
            rw [integral_finset_sum _ (fun t _ => integrable_finset_sum _ (fun s _ => hintg (fun a => (((IsActive a v t ∧ a (.arrival t) = s.val + 1) ∧ a (.notify v s t) = 1) ∧ a (.respond v s t) = 1) ∧ ∀ u ∈ Finset.Iio v, ¬ (a (.notify u s t) = 1 ∧ a (.respond u s t) = 1))))]
            apply Finset.sum_congr rfl
            intro t _
            rw [integral_finset_sum _ (fun s _ => hintg (fun a => (((IsActive a v t ∧ a (.arrival t) = s.val + 1) ∧ a (.notify v s t) = 1) ∧ a (.respond v s t) = 1) ∧ ∀ u ∈ Finset.Iio v, ¬ (a (.notify u s t) = 1 ∧ a (.respond u s t) = 1)))]
            apply Finset.sum_congr rfl
            intro s _
            rw [hint (fun a => (((IsActive a v t ∧ a (.arrival t) = s.val + 1) ∧ a (.notify v s t) = 1) ∧ a (.respond v s t) = 1) ∧ ∀ u ∈ Finset.Iio v, ¬ (a (.notify u s t) = 1 ∧ a (.respond u s t) = 1))]
        _ ≤ ∫ ω, completedBy (X ω) v ∂μ := by
            apply integral_mono (integrable_finset_sum _ (fun t _ => integrable_finset_sum _
              (fun s _ => hintg (fun a => (((IsActive a v t ∧ a (.arrival t) = s.val + 1) ∧ a (.notify v s t) = 1) ∧ a (.respond v s t) = 1) ∧ ∀ u ∈ Finset.Iio v, ¬ (a (.notify u s t) = 1 ∧ a (.respond u s t) = 1))))) hcomp_int
            intro ω
            unfold completedBy
            apply Finset.sum_le_sum
            intro t _
            exact hptC (X ω) t
        _ = contribution P v := rfl
