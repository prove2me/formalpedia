-- Prove2me | solution 1 for RefractedLevy2010.Bridges.poissonGridInterpolantsCTight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:51:25.850346+00:00
-- url     : https://prove2.me/submissions/d2f5c01f-3eff-477f-864c-53595060285f

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model
import Definitions.hex_30.hex_80.Def_DurrettProbability_Donsker
import Theorems.hex_90.hex_04.Thm_ManyServerQED_Scheduling_poisson_integer_grid_donsker
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Theorems.hex_f4.hex_cd.Thm_RefractedLevy2010_Bridges_polygonalCountExpansion
import Theorems.hex_5e.hex_f9.Thm_RefractedLevy2010_Bridges_weakContinuousPathNormBound
import Theorems.hex_f0.hex_de.Thm_RefractedLevy2010_Bridges_weakContinuousPathModulus

open MeasureTheory ProbabilityTheory Set Filter
open BellWilliams2001.ThresholdPolicy ManyServerQED.Scheduling DurrettProbability
open RankBasedSDI.LoadBalancing
open scoped NNReal ENNReal Topology BigOperators
noncomputable section

theorem solution {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (N : Ω → ℝ → ℝ) (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1)
    (B : ℝ≥0 → Ω' → ℝ) (hB : IsBrownianReal B Q)
    (hBc : ∀ ω, Continuous (fun t => B t ω)) :
    let L (n : ℕ) (ω : Ω) (t : ℝ) (_ : Fin 1) :=
      let u := (n:ℝ)^2*t
      let k : ℝ := (⌊u⌋₊ : ℕ)
      let s := u-k
      ((1-s)*(N ω k-k)+s*(N ω (k+1)-(k+1)))/(n:ℝ)
    IsCTight P L := by
  intro L
  let C (j : ℕ) (ω : Ω) := N ω ((j:ℝ)+1)-N ω j-1
  have D := ManyServerQED.Scheduling.poisson_integer_grid_donsker N hN hB hBc
  have hClock (T : ℕ) (hT : 0 < T) :
      Tendsto (fun n : ℕ => n^2*T) atTop atTop := by
    have hM : StrictMono (fun n : ℕ => n^2*T) := by
      intro i j hij
      exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hij (by decide : 2 ≠ 0)) hT
    exact hM.tendsto_atTop
  have hLaw (T : ℕ) (hT : 0 < T) :
      TendstoInDistribution (fun n => walkPath C (n^2*T)) atTop (brownianPath B) (fun _ => P) Q :=
    ⟨fun n => D.forall_aemeasurable (n^2*T),D.aemeasurable_limit,D.tendsto.comp (hClock T hT)⟩
  let timeU (T : ℕ) (hT : 0 < T) (s : ℝ) (hs : s ∈ Icc 0 (T:ℝ)) :
      Icc (0:ℝ) 1 := ⟨s/T,div_nonneg hs.1 (Nat.cast_nonneg _),
        (div_le_one (Nat.cast_pos.mpr hT)).mpr hs.2⟩
  have hTime (T : ℕ) (hT : 0 < T) (s : ℝ) (hs : s ∈ Icc 0 (T:ℝ))
      (r : ℝ) (hr : r ∈ Icc 0 (T:ℝ)) :
      dist (timeU T hT s hs) (timeU T hT r hr) = |s-r|/(T:ℝ) := by
    change dist (s/(T:ℝ)) (r/(T:ℝ)) = _
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg T : 0 ≤ (T : ℝ))]
  have hRep (T n : ℕ) (hT : 0 < T) (hn : 0 < n) (ω : Ω) (s : ℝ) (hs : s ∈ Icc 0 (T:ℝ)) :
      L n ω s 0 = Real.sqrt T * (walkPath C (n^2*T) ω) (timeU T hT s hs) := by
    let u := (n:ℝ)^2*s
    have hT' : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have hu : 0 ≤ u := mul_nonneg (sq_nonneg _) hs.1
    have hu' : u ≤ ((n^2*T:ℕ):ℝ) := by
      dsimp [u]
      push_cast
      exact mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)
    have he₁ : (↑(n^2*T) : ℝ)*((timeU T hT s hs : Icc (0:ℝ) 1):ℝ) = u := by
      change (↑(n^2*T) : ℝ)*(s/(T:ℝ))=u
      push_cast
      dsimp [u]
      field_simp [hT'.ne']
    have he₂ : Real.sqrt ((n^2*T:ℕ):ℝ) = (n:ℝ)*Real.sqrt T := by
      push_cast
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hn'.le]
    change L n ω s 0 = Real.sqrt T * (walkInterp C (n^2*T) ω
      ((↑(n^2*T) : ℝ)*((timeU T hT s hs : Icc (0:ℝ) 1):ℝ)) /
        Real.sqrt ((n^2*T:ℕ):ℝ))
    rw [he₁,he₂]
    have hI := RefractedLevy2010.Bridges.polygonalCountExpansion (N ω) (hN.zero ω) (n^2*T) u hu hu'
    change walkInterp C (n^2*T) ω u = _ at hI
    rw [hI]
    dsimp only [L,u]
    field_simp [hn'.ne',(Real.sqrt_pos.mpr hT').ne']
  constructor
  · intro t ht η hη
    let T := ⌈t⌉₊+1
    have hT : 0 < T := Nat.succ_pos _
    have htT : t ≤ T := (Nat.le_ceil t).trans (by exact_mod_cast Nat.le_succ ⌈t⌉₊)
    obtain ⟨K,hK,hBound⟩ :=
      RefractedLevy2010.Bridges.weakContinuousPathNormBound P Q
        (fun n => walkPath C (n^2*T)) (brownianPath B) (hLaw T hT) η hη
    refine ⟨Real.sqrt T*K,?_⟩
    filter_upwards [hBound,eventually_gt_atTop (0:ℕ)] with n hn hNn
    refine (measure_mono (t := {ω | K ≤ ‖walkPath C (n^2*T) ω‖}) ?_).trans hn
    intro ω hw
    by_contra hbad
    have hnorm : ‖walkPath C (n^2*T) ω‖ ≤ K := le_of_lt (lt_of_not_ge hbad)
    change ENNReal.ofReal (Real.sqrt T*K) < supDist (L n ω) (fun _ _ => 0) t at hw
    apply hw.not_ge
    unfold supDist
    apply iSup_le
    intro s
    apply iSup_le
    intro hs
    simp only [Fin.sum_univ_one,sub_zero]
    apply ENNReal.ofReal_le_ofReal
    let τ := timeU T hT s ⟨hs.1,hs.2.trans htT⟩
    rw [hRep T n hT hNn ω s ⟨hs.1,hs.2.trans htT⟩,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((ContinuousMap.norm_coe_le_norm _ τ).trans hnorm) (Real.sqrt_nonneg _)
  · intro t ht ε hε η hη
    let T := ⌈t⌉₊+1
    have hT : 0 < T := Nat.succ_pos _
    have hTr : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
    have htT : t ≤ T := (Nat.le_ceil t).trans (by exact_mod_cast Nat.le_succ ⌈t⌉₊)
    have hS : 0 < Real.sqrt (T:ℝ) := Real.sqrt_pos.mpr hTr
    obtain ⟨δ,hδ,hBound⟩ := RefractedLevy2010.Bridges.weakContinuousPathModulus P Q
      (fun n => walkPath C (n^2*T)) (brownianPath B) (hLaw T hT) (ε/Real.sqrt T) η (div_pos hε hS) hη
    refine ⟨δ*T,mul_pos hδ hTr,?_⟩
    filter_upwards [hBound,eventually_gt_atTop (0:ℕ)] with n hn hn'
    refine (measure_mono (t := {ω | ∃ (s r : Icc (0:ℝ) 1), dist s r ≤ δ ∧
        ε/Real.sqrt T ≤ dist ((walkPath C (n^2*T) ω) s) ((walkPath C (n^2*T) ω) r)}) ?_).trans hn
    intro ω H
    by_contra H'
    change ENNReal.ofReal ε < modulus (L n ω) t (δ*T) at H
    apply H.not_ge
    unfold modulus
    apply iSup_le
    intro s
    apply iSup_le
    intro r
    apply iSup_le
    rintro ⟨hs,hr,hdr⟩
    have hsT : s ∈ Icc (0:ℝ) (T:ℝ) := ⟨hs.1,hs.2.trans htT⟩
    have hrT : r ∈ Icc (0:ℝ) (T:ℝ) := ⟨hr.1,hr.2.trans htT⟩
    let u := timeU T hT s hsT
    let v := timeU T hT r hrT
    have hdist : dist u v ≤ δ := by
      rw [hTime T hT s hsT r hrT]
      exact (div_le_iff₀ hTr).mpr hdr
    have hsmall : dist ((walkPath C (n^2*T) ω) u) ((walkPath C (n^2*T) ω) v) ≤ ε/Real.sqrt T :=
      (lt_of_not_ge fun H => H' ⟨u,v,hdist,H⟩).le
    simp only [Fin.sum_univ_one]
    apply ENNReal.ofReal_le_ofReal
    rw [hRep T n hT hn' ω s hsT,hRep T n hT hn' ω r hrT,← mul_sub,abs_mul,
      abs_of_nonneg hS.le,← Real.dist_eq]
    exact (mul_le_mul_of_nonneg_left hsmall hS.le).trans_eq (mul_div_cancel₀ _ hS.ne')
