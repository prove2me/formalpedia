-- Prove2me | solution 1 for Mata2024.Bridges.levyPositiveBarrierBoundFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:11:06.587678+00:00
-- url     : https://prove2.me/submissions/17c263b2-6899-44e3-9515-f183d5b7e55a

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Theorems.hex_8d.hex_1f.Thm_Noba2021_Bridges_reflectionApproximationLower
import Theorems.hex_e4.hex_a9.Thm_Mata2024_Bridges_levyGridCashBoundFromUnitMoment
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) (a x : ℝ) (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℕ,
      (∫⁻ ω, ENNReal.ofReal ((barrier M a x).L (T:ℝ≥0) ω) ∂P) ≤
          ENNReal.ofReal (|x|+a/4+B*(T:ℝ)) ∧
      (∫⁻ ω, ENNReal.ofReal ((barrier M a x).R (T:ℝ≥0) ω) ∂P) ≤
          ENNReal.ofReal (|x|+a/4+B*(T:ℝ)) := by
  let d (k : ℕ) : ℝ≥0 := 1/(2:ℝ≥0)^k
  have hd (k : ℕ) : d k ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  obtain ⟨B,hB,hgrid⟩ := Mata2024.Bridges.levyGridCashBoundFromUnitMoment M hM a x ha
  have HG (k : ℕ) := hgrid (d k) (hd k)
  choose A R hM hmono hband he using HG
  let Q (k : ℕ) (u : ℝ) := Nat.ceil (u*(2:ℝ)^k)
  have hQ (k : ℕ) : Monotone (Q k) := fun _ _ h =>
    Nat.ceil_mono (mul_le_mul_of_nonneg_right h (by positivity))
  let aC (k : ℕ) (t : ℝ) (ω : Ω) := if t < 0 then 0 else A k (Q k t) ω
  let rC (k : ℕ) (t : ℝ) (ω : Ω) := if t < 0 then 0 else R k (Q k t) ω
  let yC (k : ℕ) (t : ℝ) (ω : Ω) := if t < 0 then 0 else x+M.X ((Q k t:ℝ≥0)*d k) ω
  have hn (k : ℕ) (t : ℝ) (ω : Ω) : 0 ≤ aC k t ω ∧ 0 ≤ rC k t ω := by
    by_cases h : t < 0
    · simp [aC,rC,h]
    · exact ⟨by simpa [aC,h] using (hband k (Q k t) ω).1,
        by simpa [rC,h] using (hband k (Q k t) ω).2.1⟩
  have hmo (k : ℕ) (s t : ℝ) (ω : Ω) (h : s ≤ t) :
      aC k s ω ≤ aC k t ω ∧ rC k s ω ≤ rC k t ω := by
    by_cases hs : s < 0
    · simpa [aC,rC,hs] using hn k t ω
    · have ht : ¬ t < 0 := (le_of_not_gt hs).trans h |>.not_gt
      simpa only [aC,rC,if_neg hs,if_neg ht] using
        And.intro ((hmono k ω).1 (hQ k h)) ((hmono k ω).2 (hQ k h))
  have hs (k : ℕ) (t : ℝ) (ω : Ω) :
      yC k t ω-aC k t ω+rC k t ω ∈ Icc 0 a := by
    by_cases h : t < 0
    · simp [aC,rC,yC,h,ha.le]
    · simpa only [aC,rC,yC,if_neg h] using (hband k (Q k t) ω).2.2
  have hex (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      (Q k t:ℝ≥0)*d k = ((Nat.ceil ((t.toNNReal:ℝ)*(2:ℝ)^k):ℕ):ℝ≥0)/(2:ℝ≥0)^k := by
    dsimp only [d]
    rw [mul_one_div,Real.coe_toNNReal _ ht]
    done
  have hT (k T : ℕ) : (Q k (T:ℝ):ℝ≥0)*d k = (T:ℝ≥0) := by
    have hQ' : Q k (T:ℝ) = T*2^k := by
      unfold Q
      have hh : (T:ℝ)*(2:ℝ)^k = ((T*2^k:ℕ):ℝ) := by push_cast; norm_num
      rw [hh,Nat.ceil_natCast]
    dsimp only [d]
    simp only [hQ',Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one_div,mul_div_assoc]
    rw [div_self (pow_ne_zero _ (by norm_num : (2:ℝ≥0) ≠ 0)),mul_one]
  let π := barrier M a x
  have hp := (Noba2021.reflection_exists P F M a x (Or.inl ha)).1
  refine ⟨B,hB,fun T => ?_⟩
  have hx : ∀ᵐ ω ∂P,
      ENNReal.ofReal (π.L (T:ℝ≥0) ω) ≤ liminf (fun k => ENNReal.ofReal (aC k (T:ℝ) ω)) atTop ∧
      ENNReal.ofReal (π.R (T:ℝ≥0) ω) ≤ liminf (fun k => ENNReal.ofReal (rC k (T:ℝ) ω)) atTop := by
    filter_upwards [hp.1.2.2,hp.2,M.levy.cadlag_ae] with ω ho hω hX
    let Z : ℝ≥0 → ℝ := fun t => x+M.X t ω
    let y : ℝ → ℝ := fun t => if t < 0 then 0 else Z t.toNNReal
    obtain ⟨U,V,hU0,hV0,hUV,hbr,hU,hV,_⟩ :=
      Noba2021.Bridges.policyBarrierPathBundle Z _ _ a ha.le ho.1 ho.2.1 ho.2.2.1 ho.2.2.2.1
        ho.2.2.2.2.1 ho.2.2.2.2.2 hω.1 hω.2.1 hω.2.2.1 hω.2.2.2
    have hP := Noba2021.Bridges.initialAtomPathHyp (fun t => M.X t ω) hX x a ha
    obtain ⟨hLU,hRV⟩ := Noba2021.Bridges.largerBandCanonicalMatch y a hP U V
      hU0 hV0 hbr hU hV
    have hconv (t : ℝ) (_ : t ≤ (T:ℝ)) : Tendsto (fun k => yC k t ω) atTop (𝓝 (y t)) := by
      by_cases ht : t < 0
      · simpa [y,yC,ht] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
      · have ht' := le_of_not_gt ht
        have hceil := AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto t.toNNReal
        let u (k : ℕ) := (Q k t:ℝ≥0)*d k
        have hmem (k : ℕ) : t.toNNReal ≤ u k := by
          change t.toNNReal ≤ (Q k t:ℝ≥0)*d k
          rw [hex k t ht']
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.le_ceil ((t.toNNReal:ℝ)*(2:ℝ)^k)
        have hTend : Tendsto u atTop (𝓝[Ici t.toNNReal] t.toNNReal) :=
          tendsto_nhdsWithin_iff.mpr ⟨by
            have hh (k : ℕ) := hex k t ht'
            simpa only [u,hh] using hceil,
          Eventually.of_forall hmem⟩
        simpa only [y,Z,yC,if_neg ht,u] using
          (tendsto_const_nhds.add (((hX t.toNNReal).1).tendsto.comp hTend) :
            Tendsto (fun k => x+M.X (u k) ω) atTop (𝓝 (x+M.X t.toNNReal ω)))
    obtain ⟨hLa,hRa⟩ := Noba2021.Bridges.reflectionApproximationLower y a (T:ℝ)
      (fun k t => aC k t ω) (fun k t => rC k t ω) (fun k t => yC k t ω) (fun k t => hn k t ω)
      hconv (fun k s t ht _ => (show _ ≤ aC k s ω from by linarith [(hs k s ω).2]).trans
        (hmo k s t ω ht).1)
      (fun k s t ht _ => (show _ ≤ rC k s ω from by linarith [(hs k s ω).1]).trans (hmo k s t ω ht).2)
    rw [← hLU,← hRV,← NNReal.coe_natCast,(hUV (T:ℝ≥0)).1,(hUV (T:ℝ≥0)).2] at *
    exact ⟨hLa,hRa⟩
  have htt : ¬ (T:ℝ) < 0 := (Nat.cast_nonneg T).not_gt
  have hmeA (k : ℕ) : Measurable (fun ω => ENNReal.ofReal (aC k (T:ℝ) ω)) := by
    simpa only [aC,if_neg htt] using (hM k (Q k (T:ℝ))).1.ennreal_ofReal
  have hmeR (k : ℕ) : Measurable (fun ω => ENNReal.ofReal (rC k (T:ℝ) ω)) := by
    simpa only [rC,if_neg htt] using (hM k (Q k (T:ℝ))).2.ennreal_ofReal
  have hh (k : ℕ) := he k (Q k (T:ℝ)) T (hT k T)
  have hba (k : ℕ) : (∫⁻ ω, ENNReal.ofReal (aC k (T:ℝ) ω) ∂P) ≤ ENNReal.ofReal (|x|+a/4+B*(T:ℝ)) := by
    refine le_trans ?_ (hh k)
    apply lintegral_mono
    intro ω
    simpa only [aC,if_neg htt] using ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (hband k (Q k (T:ℝ)) ω).2.1)
  have hbr (k : ℕ) : (∫⁻ ω, ENNReal.ofReal (rC k (T:ℝ) ω) ∂P) ≤ ENNReal.ofReal (|x|+a/4+B*(T:ℝ)) := by
    refine le_trans ?_ (hh k)
    apply lintegral_mono
    intro ω
    simpa only [rC,if_neg htt] using ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (hband k (Q k (T:ℝ)) ω).1)
  exact ⟨(lintegral_mono_ae (hx.mono fun _ hw => hw.1)).trans
      ((lintegral_liminf_le hmeA).trans (liminf_le_of_frequently_le' (Eventually.of_forall hba).frequently)),
    (lintegral_mono_ae (hx.mono fun _ hw => hw.2)).trans
      ((lintegral_liminf_le hmeR).trans (liminf_le_of_frequently_le' (Eventually.of_forall hbr).frequently))⟩
