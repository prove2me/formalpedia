-- Prove2me | solution 1 for Sennott1989.AvgCost.theorem_i
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-02T11:07:00.631057+00:00
-- url     : https://prove2.me/submissions/776602a7-ebed-427c-b0f9-fe501f118f12

import Mathlib
import Definitions.hex_15.hex_4d.Def_Sennott1989_AvgCost_Assumptions
import Theorems.hex_f2.hex_16.Thm_SennottDP_SEN_thm_7_2_3_sen_acoi
import Theorems.hex_fb.hex_32.Thm_SennottDP_Discounted_value_function_min_solution_doe

open scoped ENNReal NNReal
open Filter Topology

namespace Sennott1989ThmIAux

open SennottDP.Discounted Sennott1989.AvgCost

variable {Act : Type} (M : MDC ℕ Act)

lemma discValue_eq (α : ℝ≥0) (i : ℕ) :
    SennottDP.SEN.discValue M (α : ℝ) i = valueFn M α i := by
  unfold SennottDP.SEN.discValue SennottDP.SEN.discCost valueFn discountedCost
  simp only [ENNReal.ofReal_coe_nnreal]

lemma discValue_eq' (α : ℝ) (hα : 0 ≤ α) (i : ℕ) :
    SennottDP.SEN.discValue M α i = valueFn M α.toNNReal i := by
  rw [← discValue_eq, Real.coe_toNNReal _ hα]

lemma hRel_eq (h1 : Assumption1 M) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (i : ℕ) :
    SennottDP.SEN.hRel M 0 α i = ((relValue M α.toNNReal i : ℝ) : EReal) := by
  have h0 : 0 < α.toNNReal := Real.toNNReal_pos.2 hα.1
  have h1' : α.toNNReal < 1 := Real.toNNReal_lt_one.2 hα.2
  unfold SennottDP.SEN.hRel relValue
  rw [discValue_eq' M α hα.1.le, discValue_eq' M α hα.1.le,
    ← EReal.coe_ennreal_toReal (h1 _ h0 h1' i).ne, ← EReal.coe_ennreal_toReal (h1 _ h0 h1' 0).ne]
  rfl

lemma sen1 (h1 : Assumption1 M) (Mb : ℕ → ℝ) (h3 : Assumption3 M Mb) :
    SennottDP.SEN.SEN1 M 0 := by
  obtain ⟨_, hrel, hact⟩ := h3
  obtain ⟨a, ha, hS⟩ := hact 0
  set S := ∑' j, M.P 0 a j * ENNReal.ofReal (Mb j) with hSdef
  refine ⟨(M.C 0 a) + S.toNNReal, fun α hα => ?_⟩
  set β := α.toNNReal
  have h0 : 0 < β := Real.toNNReal_pos.2 hα.1
  have h1' : β < 1 := Real.toNNReal_lt_one.2 hα.2
  rw [discValue_eq' M α hα.1.le]
  set V := valueFn M β
  have hV0 : V 0 ≠ ⊤ := (h1 _ h0 h1' 0).ne
  have hVj : ∀ j, V j ≤ V 0 + ENNReal.ofReal (Mb j) := by
    intro j
    have hj : V j ≠ ⊤ := (h1 _ h0 h1' j).ne
    have := hrel β h0 h1' j
    unfold relValue at this
    calc V j = ENNReal.ofReal (V j).toReal := (ENNReal.ofReal_toReal hj).symm
      _ ≤ ENNReal.ofReal ((V 0).toReal + Mb j) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (V 0).toReal + ENNReal.ofReal (Mb j) := ENNReal.ofReal_add_le
      _ = V 0 + ENNReal.ofReal (Mb j) := by rw [ENNReal.ofReal_toReal hV0]
  have hdoe := (SennottDP.Discounted.value_function_min_solution_doe M β h0 h1').1 0
  have hle : V 0 ≤ (M.C 0 a : ℝ≥0∞) + (β : ℝ≥0∞) * (V 0 + S) := by
    calc V 0 = bellman M β V 0 := hdoe
      _ ≤ bellmanQ M β V 0 a := Finset.inf'_le _ ha
      _ ≤ (M.C 0 a : ℝ≥0∞) + (β : ℝ≥0∞) * (V 0 + S) := by
        unfold bellmanQ
        gcongr
        calc ∑' j, M.P 0 a j * V j ≤ ∑' j, M.P 0 a j * (V 0 + ENNReal.ofReal (Mb j)) :=
              ENNReal.tsum_le_tsum fun j => by gcongr; exact hVj j
          _ = V 0 + S := by
            simp_rw [mul_add]
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, M.P_sum 0 a ha, one_mul]
  have hβle : (β : ℝ≥0∞) ≤ 1 := by exact_mod_cast h1'.le
  have hsplit : V 0 = (1 - (β : ℝ≥0∞)) * V 0 + (β : ℝ≥0∞) * V 0 := by
    rw [← add_mul, tsub_add_cancel_of_le hβle, one_mul]
  have hβV : (β : ℝ≥0∞) * V 0 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hV0
  have hofr : ENNReal.ofReal (1 - α) = 1 - (β : ℝ≥0∞) := by
    rw [ENNReal.ofReal_sub _ hα.1.le, ENNReal.ofReal_one]; rfl
  rw [hofr]
  have key : (1 - (β : ℝ≥0∞)) * V 0 + (β : ℝ≥0∞) * V 0 ≤
      ((M.C 0 a : ℝ≥0∞) + S) + (β : ℝ≥0∞) * V 0 := by
    rw [← hsplit]
    calc V 0 ≤ (M.C 0 a : ℝ≥0∞) + (β : ℝ≥0∞) * (V 0 + S) := hle
      _ = (M.C 0 a : ℝ≥0∞) + (β : ℝ≥0∞) * S + (β : ℝ≥0∞) * V 0 := by ring
      _ ≤ ((M.C 0 a : ℝ≥0∞) + S) + (β : ℝ≥0∞) * V 0 := by
        gcongr
        calc (β : ℝ≥0∞) * S ≤ 1 * S := by gcongr
          _ = S := one_mul S
  calc (1 - (β : ℝ≥0∞)) * V 0 ≤ (M.C 0 a : ℝ≥0∞) + S := (ENNReal.add_le_add_iff_right hβV).1 key
    _ = ((M.C 0 a + S.toNNReal : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_add, ENNReal.coe_toNNReal hS.ne]

lemma exists_realizesDOE (α : ℝ) :
    ∃ e : SennottDP.SEN.StationaryPolicy M, SennottDP.SEN.RealizesDOE M α e := by
  have := fun i => Finset.exists_min_image (M.A i) (SennottDP.SEN.doeQ M α i) (M.A_nonempty i)
  choose a ha hmin using this
  exact ⟨⟨a, ha⟩, fun i => le_antisymm (Finset.le_inf' _ _ (hmin i)) (Finset.inf'_le _ (ha i))⟩

lemma exists_realizesACOI (h : ℕ → ℝ) :
    ∃ e : SennottDP.SEN.StationaryPolicy M, SennottDP.SEN.RealizesACOI M h e := by
  have := fun i => Finset.exists_min_image (M.A i)
    (fun a => ((M.C i a : ℝ) : EReal) + SennottDP.SEN.wsum (M.P i a) h) (M.A_nonempty i)
  choose a ha hmin using this
  refine ⟨⟨a, ha⟩, fun i => ?_⟩
  unfold SennottDP.SEN.acoiMin
  exact le_antisymm (Finset.le_inf' _ _ (hmin i)) (Finset.inf'_le _ (ha i))

lemma doeQ_eq (α : ℝ≥0) : SennottDP.SEN.doeQ M (α : ℝ) = bellmanQ M α (valueFn M α) := by
  funext i a
  unfold SennottDP.SEN.doeQ bellmanQ
  simp only [ENNReal.ofReal_coe_nnreal, discValue_eq]

lemma realizesDOE_of (f : StationaryPolicy M) (α : ℝ≥0) (h : Realizes M f α (valueFn M α)) :
    SennottDP.SEN.RealizesDOE M (α : ℝ) ⟨f.1, f.2⟩ := by
  intro i
  rw [doeQ_eq]
  exact h i

lemma fam_exists (αs : ℕ → ℝ≥0) (hα0 : ∀ n, 0 < αs n) (hα1 : ∀ n, αs n < 1)
    (hlim : Tendsto αs atTop (𝓝 1)) (fs : ℕ → StationaryPolicy M)
    (hfs : ∀ n, Realizes M (fs n) (αs n) (valueFn M (αs n)))
    (f : StationaryPolicy M) (hf : IsLimitPoint M fs f) :
    ∃ fam : ℝ → SennottDP.SEN.StationaryPolicy M,
      (∀ α ∈ Set.Ioo (0 : ℝ) 1, SennottDP.SEN.RealizesDOE M α (fam α)) ∧
      SennottDP.SEN.IsLimitPoint M fam ⟨f.1, f.2⟩ := by
  classical
  obtain ⟨r, hr, hrf⟩ := hf
  choose dflt hdflt using exists_realizesDOE M
  let fam : ℝ → SennottDP.SEN.StationaryPolicy M := fun α =>
    if h : ∃ k, ((αs (r k) : ℝ)) = α then ⟨(fs (r (Nat.find h))).1, (fs (r (Nat.find h))).2⟩
    else dflt α
  refine ⟨fam, fun α _ => ?_, ?_⟩
  · by_cases h : ∃ k, ((αs (r k) : ℝ)) = α
    · have hs := Nat.find_spec h
      have hfa : fam α = ⟨(fs (r (Nat.find h))).1, (fs (r (Nat.find h))).2⟩ := dif_pos h
      rw [hfa]
      have := realizesDOE_of M _ _ (hfs (r (Nat.find h)))
      rw [hs] at this
      exact this
    · have hfa : fam α = dflt α := dif_neg h
      rw [hfa]
      exact hdflt α
  · let m : ℕ → ℕ := fun k => Nat.find (⟨k, rfl⟩ : ∃ k', ((αs (r k') : ℝ)) = αs (r k))
    have hm : Tendsto m atTop atTop := by
      rw [tendsto_atTop]
      intro K
      set c : ℝ≥0 := (Finset.range K).sup (fun j => αs (r j))
      have hc : c < 1 := by
        rw [Finset.sup_lt_iff zero_lt_one]
        exact fun j _ => hα1 _
      have hev := (hlim.comp hr.tendsto_atTop).eventually (Ioi_mem_nhds hc)
      filter_upwards [hev] with k hk
      by_contra hlt
      push Not at hlt
      have hs : ((αs (r (m k)) : ℝ)) = αs (r k) := Nat.find_spec (⟨k, rfl⟩ :
        ∃ k', ((αs (r k') : ℝ)) = αs (r k))
      have hs' : αs (r (m k)) = αs (r k) := NNReal.coe_injective hs
      have : αs (r (m k)) ≤ c := Finset.le_sup (f := fun j => αs (r j)) (Finset.mem_range.2 hlt)
      simp only [Function.comp] at hk
      exact absurd (hs' ▸ this) (not_le.2 hk)
    refine ⟨fun k => (αs (r k) : ℝ), id, fun n => ⟨NNReal.coe_pos.2 (hα0 _),
      NNReal.coe_lt_one.2 (hα1 _)⟩, ?_, strictMono_id, fun i => ?_⟩
    · have := (NNReal.tendsto_coe.2 hlim).comp hr.tendsto_atTop
      rw [NNReal.coe_one] at this
      exact this
    · filter_upwards [hm.eventually (hrf i)] with k hk
      have hk' : ∃ k', ((αs (r k') : ℝ)) = αs (r k) := ⟨k, rfl⟩
      have hfa : fam (αs (r k) : ℝ) = ⟨(fs (r (m k))).1, (fs (r (m k))).2⟩ := dif_pos hk'
      show (fam (αs (r k) : ℝ)).1 i = f.1 i
      rw [hfa]
      exact hk

lemma abel (J : ℝ≥0) (i : ℕ)
    (h : Tendsto (fun α : ℝ => ENNReal.ofReal (1 - α) * SennottDP.SEN.discValue M α i) (𝓝[<] 1)
      (𝓝 (J : ℝ≥0∞))) :
    Tendsto (fun α : ℝ≥0 => ((1 - α : ℝ≥0) : ℝ≥0∞) * valueFn M α i) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal (J : ℝ))) := by
  have hc : Tendsto (fun α : ℝ≥0 => (α : ℝ)) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (NNReal.continuous_coe.tendsto (1 : ℝ≥0)).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ≥0)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with α hα
      exact NNReal.coe_lt_one.2 hα
  rw [ENNReal.ofReal_coe_nnreal]
  refine (h.comp hc).congr fun α => ?_
  simp only [Function.comp, discValue_eq]
  congr 1

end Sennott1989ThmIAux

open Sennott1989ThmIAux SennottDP.Discounted Sennott1989.AvgCost in
theorem solution {Act : Type} (M : MDC ℕ Act) (N : ℝ) (Mb : ℕ → ℝ)
    (h1 : Assumption1 M) (h2 : Assumption2 M N) (h3 : Assumption3 M Mb)
    (αs : ℕ → ℝ≥0) (hα0 : ∀ n, 0 < αs n) (hα1 : ∀ n, αs n < 1) (hlim : Tendsto αs atTop (𝓝 1))
    (fs : ℕ → StationaryPolicy M)
    (hfs : ∀ n, Realizes M (fs n) (αs n) (valueFn M (αs n)))
    (f : StationaryPolicy M) (hf : IsLimitPoint M fs f) :
    ∃ (g : ℝ) (h : ℕ → ℝ), IsAbelLimit M g ∧ (∀ i, -N ≤ h i ∧ h i ≤ Mb i) ∧ ACOI M g h f ∧
      IsACOptimal M f g ∧ ∀ e : StationaryPolicy M, RealizesACOI M h e → IsACOptimal M e g := by
  classical
  have hSEN : SennottDP.SEN.SENAssumptions M 0 Mb N := by
    refine ⟨sen1 M h1 Mb h3, ⟨h3.1, fun α hα i => ?_⟩, ⟨h2.1, fun α hα i => ?_⟩⟩
    · rw [hRel_eq M h1 α hα i]
      exact_mod_cast h3.2.1 _ (Real.toNNReal_pos.2 hα.1) (Real.toNNReal_lt_one.2 hα.2) i
    · rw [hRel_eq M h1 α hα i]
      exact_mod_cast h2.2 _ (Real.toNNReal_pos.2 hα.1) (Real.toNNReal_lt_one.2 hα.2) i
  obtain ⟨J, hJi, _, hJii, hJiii, _⟩ := SennottDP.SEN.thm_7_2_3_sen_acoi M 0 Mb N hSEN
  obtain ⟨fam, hfamDOE, hfamLP⟩ := fam_exists M αs hα0 hα1 hlim fs hfs f hf
  obtain ⟨hfopt, ⟨h, hassoc⟩, hhf⟩ := hJiii fam hfamDOE ⟨f.1, f.2⟩ hfamLP
  have hlimfn : SennottDP.SEN.IsLimitFunction M 0 h := by
    obtain ⟨hfin, βs, hβ, hβlim, hβh, _⟩ := hassoc
    exact ⟨hfin, βs, id, hβ, hβlim, strictMono_id, hβh⟩
  obtain ⟨hbounds, _, he⟩ := hJii h hlimfn
  obtain ⟨e, he_real⟩ := exists_realizesACOI M h
  obtain ⟨heopt, heJ, _⟩ := he e he_real
  have hval : ∀ i, SennottDP.SEN.avgValue M i = J := fun i => (heopt i).symm.trans (heJ i)
  have hopt : ∀ e' : SennottDP.SEN.StationaryPolicy M,
      SennottDP.SEN.IsAverageOptimal M e'.toPolicy →
      IsACOptimal M (⟨e'.1, e'.2⟩ : StationaryPolicy M) (J : ℝ) := by
    intro e' he'
    refine ⟨J.coe_nonneg, fun i => ⟨?_, fun θ => ?_⟩⟩
    · rw [ENNReal.ofReal_coe_nnreal, ← hval i]
      exact he' i
    · have := he' i
      change SennottDP.SEN.avgCost M e'.toPolicy i ≤ _
      rw [this]
      exact iInf_le _ θ
  refine ⟨(J : ℝ), h, fun i => abel M J i (hJi i), hbounds, fun i => ⟨(hhf h hassoc).1 i,
    Finset.inf'_le _ (f.2 i)⟩, hopt ⟨f.1, f.2⟩ hfopt, fun e' he' => ?_⟩
  exact hopt ⟨e'.1, e'.2⟩ (he ⟨e'.1, e'.2⟩ he').1
