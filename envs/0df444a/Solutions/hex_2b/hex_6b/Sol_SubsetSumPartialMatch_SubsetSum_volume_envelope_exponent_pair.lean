-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.volume_envelope_exponent_pair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:36:27.304841+00:00
-- url     : https://prove2.me/submissions/13deac1c-de59-4341-8f7b-0d3882f450c6

import Theorems.hex_97.hex_02.Thm_SubsetSumPartialMatch_SubsetSum_all_query_circuit
import Theorems.hex_98.hex_68.Thm_SubsetSumPartialMatch_SubsetSum_volume_gives_exponent_pair

open SubsetSumPartialMatch.SubsetSum

namespace CIRC39

lemma xlog2_cont : Continuous xlog2 := by
  have : xlog2 = fun x => (x * Real.log x) / Real.log 2 := by
    funext x; unfold xlog2 Real.logb; ring
  rw [this]; exact Real.continuous_mul_log.div_const _

lemma hgen_cont2 (f g : ℝ × ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous fun p => hgen (f p) (g p) := by
  unfold hgen
  exact ((xlog2_cont.comp hf).sub (xlog2_cont.comp hg)).sub (xlog2_cont.comp (hf.sub hg))

lemma xlog2_le_mul (v u : ℝ) (hv : 0 ≤ v) (hvu : v ≤ u) : xlog2 v ≤ v * Real.logb 2 u := by
  unfold xlog2
  rcases hv.eq_or_lt with h | h
  · subst h; simp
  · exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) h hvu) h.le

lemma hgen_nonneg (u v : ℝ) (hv : 0 ≤ v) (hvu : v ≤ u) : 0 ≤ hgen u v := by
  unfold hgen
  have h1 := xlog2_le_mul v u hv hvu
  have h2 := xlog2_le_mul (u - v) u (by linarith) (by linarith)
  have : xlog2 u = u * Real.logb 2 u := rfl
  nlinarith

lemma colorDomain_compact (a : ℝ) : IsCompact (colorDomain a) := by
  apply (isCompact_Icc (a := ((a, a) : ℝ × ℝ)) (b := (2 * a, 4 * a))).of_isClosed_subset
  · unfold colorDomain
    have h1 : IsClosed {p : ℝ × ℝ | a ≤ p.1} := isClosed_le continuous_const continuous_fst
    have h2 : IsClosed {p : ℝ × ℝ | p.1 ≤ 2 * a} := isClosed_le continuous_fst continuous_const
    have h3 : IsClosed {p : ℝ × ℝ | p.1 ≤ p.2} := isClosed_le continuous_fst continuous_snd
    have h4 : IsClosed {p : ℝ × ℝ | p.2 ≤ 2 * p.1} :=
      isClosed_le continuous_snd (continuous_const.mul continuous_fst)
    have := ((h1.inter h2).inter h3).inter h4
    convert this using 1
    ext p; simp [and_assoc]
  · intro p hp
    simp only [colorDomain, Set.mem_ofPred_eq] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    refine ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩

lemma obj_cont (a b t : ℝ) :
    Continuous fun p : ℝ × ℝ => t * VL a b p.1 p.2 + (1 - t) * VR a b p.1 p.2 := by
  unfold VL VR
  have c1 := hgen_cont2 (fun _ => 1 - b) (fun p : ℝ × ℝ => p.1) continuous_const continuous_fst
  have c2 := hgen_cont2 (fun p : ℝ × ℝ => 2 * p.1) (fun p : ℝ × ℝ => p.2)
    (continuous_const.mul continuous_fst) continuous_snd
  have c3 := hgen_cont2 (fun _ => a) (fun p : ℝ × ℝ => p.1 - a) continuous_const
    (continuous_fst.sub continuous_const)
  have c4 := hgen_cont2 (fun p : ℝ × ℝ => p.1) (fun p : ℝ × ℝ => p.2 - p.1) continuous_fst
    (continuous_snd.sub continuous_fst)
  exact (continuous_const.mul (((continuous_const.add c1).add c2).sub
    (continuous_const.mul continuous_fst))).add (continuous_const.mul
    ((((continuous_const.add (continuous_const)).add c3).add c4)))

lemma obj_le_env (a b t : ℝ) (p : ℝ × ℝ) (hp : p ∈ colorDomain a) :
    t * VL a b p.1 p.2 + (1 - t) * VR a b p.1 p.2 ≤ volumeEnvelope a b t := by
  unfold volumeEnvelope
  apply le_csSup
  · exact (colorDomain_compact a).bddAbove_image (obj_cont a b t).continuousOn
  · exact ⟨p, hp, rfl⟩

lemma env_nonneg {a b : ℝ} (ha : 0 < a) (hab : 4 * a ≤ 1 - b) (hb : 1 - b ≤ 1 / 2)
    (hκ : 4 * a < kappa a b) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ volumeEnvelope a b t := by
  have hp : ((a, a) : ℝ × ℝ) ∈ colorDomain a := by
    simp only [colorDomain, Set.mem_ofPred_eq]; refine ⟨le_rfl, by linarith, le_rfl, by linarith⟩
  refine le_trans ?_ (obj_le_env a b t _ hp)
  have hL : 0 ≤ VL a b a a := by
    unfold VL
    have := hgen_nonneg (1 - b) a ha.le (by linarith)
    have := hgen_nonneg (2 * a) a ha.le (by linarith)
    linarith
  have hR : 0 ≤ VR a b a a := by
    unfold VR
    have := hgen_nonneg a (a - a) (by simp) (by linarith)
    have := hgen_nonneg a (a - a) (by simp) (by linarith)
    linarith
  obtain ⟨h0, h1⟩ := ht
  simp only
  have := mul_nonneg h0 hL
  have := mul_nonneg (sub_nonneg.2 h1) hR
  linarith

lemma degL_le_card {I J : Type} [Fintype I] (D : LinCircuit I J) :
    D.degL ≤ Fintype.card D.Mid := by
  unfold LinCircuit.degL
  exact Finset.sup_le fun x _ => Finset.card_le_univ _

lemma degR_le_card {I J : Type} [Fintype J] (D : LinCircuit I J) :
    D.degR ≤ Fintype.card D.Mid := by
  unfold LinCircuit.degR
  exact Finset.sup_le fun x _ => Finset.card_le_univ _

lemma part_card_le {I J Z : Type} (C : ColoredCircuit I J Z) (ζ : Z) :
    Fintype.card (C.part ζ).Mid ≤ Fintype.card C.Mid :=
  Fintype.card_le_of_injective (fun e : (C.part ζ).Mid => (e.1 : C.Mid)) (fun _ _ h => Subtype.ext h)

/-- Degrees of a color class are at most the number of middle gates. -/
lemma part_degL_le {I J Z : Type} [Fintype I] (C : ColoredCircuit I J Z) (ζ : Z) :
    (C.part ζ).degL ≤ Fintype.card C.Mid := (degL_le_card _).trans (part_card_le C ζ)

lemma part_degR_le {I J Z : Type} [Fintype J] (C : ColoredCircuit I J Z) (ζ : Z) :
    (C.part ζ).degR ≤ Fintype.card C.Mid := (degR_le_card _).trans (part_card_le C ζ)

lemma term_le (dL dR : ℕ) (A B t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hA : (dL : ℝ) ≤ (2 : ℝ) ^ A)
    (hB : (dR : ℝ) ≤ (2 : ℝ) ^ B) :
    (dL : ℝ) ^ t * (dR : ℝ) ^ (1 - t) ≤ (2 : ℝ) ^ (t * A + (1 - t) * B) := by
  obtain ⟨h0, h1⟩ := ht
  have e1 : (dL : ℝ) ^ t ≤ (2 : ℝ) ^ (t * A) := by
    calc (dL : ℝ) ^ t ≤ ((2 : ℝ) ^ A) ^ t := Real.rpow_le_rpow (by positivity) hA h0
      _ = (2 : ℝ) ^ (t * A) := by rw [← Real.rpow_mul (by norm_num), mul_comm]
  have e2 : (dR : ℝ) ^ (1 - t) ≤ (2 : ℝ) ^ ((1 - t) * B) := by
    calc (dR : ℝ) ^ (1 - t) ≤ ((2 : ℝ) ^ B) ^ (1 - t) :=
          Real.rpow_le_rpow (by positivity) hB (by linarith)
      _ = (2 : ℝ) ^ ((1 - t) * B) := by rw [← Real.rpow_mul (by norm_num), mul_comm]
  rw [Real.rpow_add (by norm_num)]
  exact mul_le_mul e1 e2 (by positivity) (by positivity)

lemma tendsto_log_succ_div :
    Filter.Tendsto (fun k : ℕ => Real.logb 2 ((k : ℝ) + 1) / k) Filter.atTop (nhds 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (Filter.tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
  have h2 := h.div_const (Real.log 2)
  rw [zero_div] at h2
  refine h2.congr' ?_
  filter_upwards with k
  simp only [Function.comp, pow_one, Real.logb]
  ring

end CIRC39

open CIRC39 in
theorem solution {a b : ℝ} (ha : 0 < a) (hab : 4 * a ≤ 1 - b)
    (hb : 1 - b ≤ 1 / 2) (hκ : 4 * a < kappa a b) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ volumeEnvelope a b t) ∧
    ∀ l r : ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        min (volumeEnvelope a b t) (min t ((1 - t) / 2)) ≤ t * l + (1 - t) * r) →
      (l, r) ∈ K (1 / 2) := by
  have hV := fun t ht => env_nonneg ha hab hb hκ t ht
  refine ⟨hV, fun l r hlr => ?_⟩
  obtain ⟨err₀, N, herr₀, hC⟩ := all_query_circuit ha hab hb hκ
  let err : ℕ → ℝ := fun k => if k < N then 1 else err₀ k + 2 * (Real.logb 2 ((k : ℝ) + 1) / k)
  have herr : Filter.Tendsto err Filter.atTop (nhds 0) := by
    have : Filter.Tendsto (fun k : ℕ => err₀ k + 2 * (Real.logb 2 ((k : ℝ) + 1) / k))
        Filter.atTop (nhds 0) := by
      simpa using herr₀.add (tendsto_log_succ_div.const_mul 2)
    refine this.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    simp only [err, if_neg (not_lt.2 hk)]
  refine volume_gives_exponent_pair (Z := ℝ × ℝ) (volumeEnvelope a b) hV err herr ?_ l r hlr
  intro k hk2 hke
  by_cases hkN : k < N
  · -- the trivial circuit `(I, P)` with one color
    let C : ColoredCircuit (BinStr k) (PMCol k (1 / 2)) (ℝ × ℝ) :=
      { Mid := BinStr k, midFintype := inferInstance, L := 1, R := pm k (1 / 2),
        color := fun _ => (0, 0) }
    refine ⟨C, Matrix.one_mul _, fun t ht => ?_⟩
    have hcard : (Fintype.card C.Mid : ℝ) = (2 : ℝ) ^ (k : ℝ) := by
      show (Fintype.card (BinStr k) : ℝ) = _
      simp [Real.rpow_natCast]
    have hsub : C.colors ⊆ {((0 : ℝ), (0 : ℝ))} := by
      intro ζ hζ
      simp only [ColoredCircuit.colors, Finset.mem_image] at hζ
      obtain ⟨e, _, rfl⟩ := hζ
      simp [C]
    unfold ColoredCircuit.volume
    calc ∑ ζ ∈ C.colors, ((C.part ζ).degL : ℝ) ^ t * ((C.part ζ).degR : ℝ) ^ (1 - t)
        ≤ ∑ ζ ∈ ({((0 : ℝ), (0 : ℝ))} : Finset (ℝ × ℝ)),
            ((C.part ζ).degL : ℝ) ^ t * ((C.part ζ).degR : ℝ) ^ (1 - t) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (2 : ℝ) ^ (t * k + (1 - t) * k) := by
          rw [Finset.sum_singleton]
          apply term_le _ _ _ _ t ht
          · rw [← hcard]; exact_mod_cast part_degL_le C _
          · rw [← hcard]; exact_mod_cast part_degR_le C _
      _ ≤ (2 : ℝ) ^ ((volumeEnvelope a b t + err k) * k) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          simp only [err, if_pos hkN]
          have := hV t ht
          nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · push Not at hkN
    obtain ⟨C, hCm, hcard, hcol⟩ := hC k hkN hke
    refine ⟨C, hCm, fun t ht => ?_⟩
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hterm : ∀ ζ ∈ C.colors, ((C.part ζ).degL : ℝ) ^ t * ((C.part ζ).degR : ℝ) ^ (1 - t) ≤
        (2 : ℝ) ^ ((volumeEnvelope a b t + err₀ k) * k) := by
      intro ζ hζ
      obtain ⟨hdom, hL, hR⟩ := hcol ζ hζ
      refine (term_le _ _ _ _ t ht hL hR).trans ?_
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have := obj_le_env a b t ζ hdom
      nlinarith
    unfold ColoredCircuit.volume
    calc ∑ ζ ∈ C.colors, ((C.part ζ).degL : ℝ) ^ t * ((C.part ζ).degR : ℝ) ^ (1 - t)
        ≤ ∑ ζ ∈ C.colors, (2 : ℝ) ^ ((volumeEnvelope a b t + err₀ k) * k) :=
          Finset.sum_le_sum hterm
      _ = (C.colors.card : ℝ) * (2 : ℝ) ^ ((volumeEnvelope a b t + err₀ k) * k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) ^ 2 * (2 : ℝ) ^ ((volumeEnvelope a b t + err₀ k) * k) := by
          gcongr; exact_mod_cast hcard
      _ = (2 : ℝ) ^ ((volumeEnvelope a b t + err k) * k) := by
          have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have e1 : ((k : ℝ) + 1) ^ 2 = (2 : ℝ) ^ (2 * (Real.logb 2 ((k : ℝ) + 1) / k) * k) := by
            have h2 : 2 * (Real.logb 2 ((k : ℝ) + 1) / k) * k = Real.logb 2 ((k : ℝ) + 1) * 2 := by
              field_simp
            rw [h2, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hk1]
            norm_cast
          rw [e1, ← Real.rpow_add (by norm_num)]
          congr 1
          simp only [err, if_neg (not_lt.2 hkN)]
          ring
