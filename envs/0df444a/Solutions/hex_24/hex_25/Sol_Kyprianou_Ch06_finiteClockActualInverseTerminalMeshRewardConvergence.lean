-- Prove2me | solution 1 for Kyprianou.Ch06.finiteClockActualInverseTerminalMeshRewardConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:35:05.28067+00:00
-- url     : https://prove2.me/submissions/a04cca08-2053-4e69-94f3-93838bc318fe

import Theorems.hex_6a.hex_b5.Thm_Kyprianou_Ch06_terminalLiveMeshRewardLimit
import Theorems.hex_4e.hex_ab.Thm_Kyprianou_Ch06_terminalSingleCellMeshIntegralLimit
import Theorems.hex_31.hex_dd.Thm_Kyprianou_Ch06_inverseClockApproximatesStrictRecordBeforeHorizon
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open Kyprianou.Ch06
/-- Connect terminal mesh rewards to chronological convergence. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (beta k0 kb m : ℝ) (hb : 0 ≤ beta)
    (hFinite : ∀ᵐ w ∂P, ∃ a : NNReal, ∀ t : NNReal, L t w ≤ a)
    (hK0 : ∀ s : NNReal,
      (∫ w, if inverseLocalTime L s w = ⊤ then (0:ℝ) else 1 ∂P) =
        Real.exp (-(s:ℝ)*k0))
    (hKB : ∀ s : NNReal,
      (∫ w, let tau := inverseLocalTime L s w
        if tau = ⊤ then (0:ℝ) else Real.exp (-beta*runningMaximum X (tau.untopD 0) w) ∂P) =
        Real.exp (-(s:ℝ)*kb))
    (hMixed : ∀ h : ℝ, 0 < h → ∀ n : ℕ,
      Integrable (fun w =>
        let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
        let tauNext := inverseLocalTime L (h.toNNReal*((n+1:ℕ):NNReal)) w
        if tauNext = ⊤ then (0:ℝ) else
          Real.exp (-beta*runningMaximum X (tau.untopD 0) w)) P)
    (hChrono : Tendsto (fun t : NNReal =>
      ∫ w, Real.exp (-beta*runningMaximum X t w) ∂P) atTop (nhds m)) :
    Tendsto (fun h : ℝ => ∑' n : ℕ, (
      (∫ w, let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
        if tau = ⊤ then (0:ℝ) else Real.exp (-beta*runningMaximum X (tau.untopD 0) w) ∂P) -
      (∫ w, let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
        let tauNext := inverseLocalTime L (h.toNNReal*((n+1:ℕ):NNReal)) w
        if tauNext = ⊤ then (0:ℝ) else Real.exp (-beta*runningMaximum X (tau.untopD 0) w) ∂P)))
      (nhdsWithin 0 (Ioi 0))
      (nhds m) := by
  classical
  let S (w : Omega) : Set NNReal := {s | inverseLocalTime L s w ≠ ⊤}
  let R (t : NNReal) (w : Omega) := Real.exp (-beta * runningMaximum X t w)
  let W (w : Omega) (s : NNReal) := R ((inverseLocalTime L s w).untopD 0) w
  let U (h : ℝ) (n : ℕ) (w : Omega) :=
    if inverseLocalTime L (h.toNNReal*(n:NNReal)) w = ⊤ then 0
    else W w (h.toNNReal*(n:NNReal))
  let V (h : ℝ) (n : ℕ) (w : Omega) :=
    if inverseLocalTime L (h.toNNReal*((n+1:ℕ):NNReal)) w = ⊤ then 0
    else W w (h.toNNReal*(n:NNReal))
  let A (h : ℝ) (n : ℕ) (w : Omega) := U h n w - V h n w
  let f (w : Omega) := ⨅ t : NNReal, R t w
  have hlive (w : Omega) (s : NNReal) : s ∈ S w ↔ ∃ t, s < L t w := by
    change inverseLocalTime L s w ≠ ⊤ ↔ _
    constructor
    · intro hs
      by_contra! h
      apply hs
      unfold inverseLocalTime
      have he : {t : NNReal | s < L t w} = ∅ := by ext t; simp [not_lt_of_ge (h t)]
      rw [he,image_empty,sInf_empty]
    · rintro ⟨t,ht⟩
      exact ne_of_lt ((sInf_le (show (t:WithTop NNReal) ∈
        (fun u : NNReal => (u:WithTop NNReal)) '' {u | s < L u w} from
        ⟨t,ht,rfl⟩)).trans_lt (WithTop.coe_lt_top t))
  have hd (w : Omega) (a b : NNReal) (hab : a ≤ b) (hb : b ∈ S w) : a ∈ S w := by
    obtain ⟨t,ht⟩ := (hlive w b).mp hb
    exact (hlive w a).mpr ⟨t,hab.trans_lt ht⟩
  have hnext (w : Omega) (s : NNReal) (hs : s ∈ S w) : ∃ r ∈ S w, s < r := by
    obtain ⟨t,ht⟩ := (hlive w s).mp hs
    obtain ⟨r,hr,hrt⟩ := exists_between ht
    exact ⟨r,(hlive w r).mpr ⟨t,hrt⟩,hr⟩
  have h0 : ∀ᵐ w ∂P, 0 ∈ S w := by
    let g (w : Omega) := if inverseLocalTime L 0 w = ⊤ then (0:ℝ) else 1
    have hg : (∫ w, g w ∂P) = 1 := by simpa [g] using hK0 0
    have hi : Integrable g P := by
      by_contra hn
      rw [integral_undef hn] at hg
      norm_num at hg
    have hInt : (∫ w, 1-g w ∂P) = 0 := by
      rw [integral_sub (integrable_const 1) hi,integral_const,hg]
      simp
    have hz := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun w => by dsimp [g]; split_ifs <;> norm_num)
      ((integrable_const 1).sub hi)).mp hInt
    filter_upwards [hz] with w hw
    change 1 - g w = 0 at hw
    change inverseLocalTime L 0 w ≠ ⊤
    intro he
    simp [g,he] at hw
  have hbound : ∀ᵐ w ∂P, ∃ B : NNReal, ∀ s ∈ S w, s ≤ B := by
    filter_upwards [hFinite] with w hw
    obtain ⟨B,hB⟩ := hw
    refine ⟨B,?_⟩
    intro s hs
    obtain ⟨t,ht⟩ := (hlive w s).mp hs
    exact ht.le.trans (hB t)
  have hAeq (h : ℝ) (n : ℕ) (w : Omega) :
      A h n w = if h.toNNReal*(n:NNReal) ∈ S w ∧
        h.toNNReal*((n+1:ℕ):NNReal) ∉ S w then W w (h.toNNReal*(n:NNReal)) else 0 := by
    have hle : h.toNNReal*(n:NNReal) ≤ h.toNNReal*((n+1:ℕ):NNReal) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n) (show 0 ≤ h.toNNReal from zero_le)
    by_cases h1 : h.toNNReal*(n:NNReal) ∈ S w
    · by_cases h2 : h.toNNReal*((n+1:ℕ):NNReal) ∈ S w
      · simp [A,U,V,S] at h1 h2 ⊢
        simp [h1,h2]
      · simp [S] at h1 h2
        simp [A,U,V,S,h1,h2]
    · have h2 : h.toNNReal*((n+1:ℕ):NNReal) ∉ S w :=
        fun hs => h1 (hd w _ _ hle hs)
      simp [S] at h1 h2
      simp [A,U,V,S,h1,h2]
  have hRprops : ∀ᵐ w ∂P, Antitone (fun t => R t w) ∧
      ∀ t, 0 ≤ R t w ∧ R t w ≤ 1 := by
    filter_upwards [Bridges.genericCadlag P X hX.2.2.2.2,hX.2.1] with w hc hz
    have hbd (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
      simpa using Kyprianou.Ch03.reflectionSignedCompactBoundV1 (fun u => X u w) hc 1 t
    have hn (t : NNReal) : 0 ≤ runningMaximum X t w := by
      rw [runningMaximum,← hz]
      exact le_csSup (hbd t) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    refine ⟨?_,fun t => ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (hn t))⟩⟩
    intro t u htu
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hb)
    exact csSup_le_csSup (hbd u) ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
      (image_mono (Icc_subset_Icc_right htu))
  have hAint (h : ℝ) (hh : 0 < h) (n : ℕ) :
      Integrable (U h n) P ∧ Integrable (V h n) P := by
    refine ⟨?_,hMixed h hh n⟩
    have hi : (∫ w, U h n w ∂P) =
        Real.exp (-((h.toNNReal*(n:NNReal)):ℝ)*kb) := hKB _
    by_contra hn
    rw [integral_undef hn] at hi
    exact (Real.exp_pos _).ne' hi.symm
  have hAm (h : ℝ) (hh : 0 < h) (n : ℕ) : AEStronglyMeasurable (A h n) P :=
    ((hAint h hh n).1.sub (hAint h hh n).2).aestronglyMeasurable
  have hc : ∀ h : ℝ, 0 < h → ∀ᵐ w ∂P, ∃ n : ℕ,
      0 ≤ A h n w ∧ A h n w ≤ 1 ∧ ∀ k ≠ n, A h k w = 0 := by
    intro h hh
    filter_upwards [h0,hbound,hRprops] with w hzero hB hRp
    obtain ⟨B,hB⟩ := hB
    obtain ⟨k,hk⟩ := exists_nat_gt ((B:ℝ)/h)
    have hk' : h.toNNReal*(k:NNReal) ∉ S w := by
      intro hm
      have hc' : h*(k:ℝ) ≤ (B:ℝ) := by
        simpa [NNReal.coe_mul, Real.coe_toNNReal _ hh.le] using
          (NNReal.coe_le_coe.mpr (hB _ hm))
      rw [div_lt_iff₀ hh] at hk
      nlinarith
    have he : ∃ n : ℕ, h.toNNReal*((n+1:ℕ):NNReal) ∉ S w := by
      refine ⟨k,?_⟩
      intro hm
      exact hk' (hd w _ _ (mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.le_succ k) (show 0 ≤ h.toNNReal from zero_le)) hm)
    let n := Nat.find he
    have hn' : h.toNNReal*((n+1:ℕ):NNReal) ∉ S w := Nat.find_spec he
    have hn : h.toNNReal*(n:NNReal) ∈ S w := by
      by_cases hz : n = 0
      · simpa [hz] using hzero
      · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hz
        rw [hj]
        exact not_not.mp (Nat.find_min he (by change j < n; omega))
    refine ⟨n,?_,?_,?_⟩
    · rw [hAeq,if_pos ⟨hn,hn'⟩]; exact (hRp.2 _).1
    · rw [hAeq,if_pos ⟨hn,hn'⟩]; exact (hRp.2 _).2
    · intro k hk
      rw [hAeq]
      apply if_neg
      rintro ⟨hks,hks'⟩
      rcases lt_or_gt_of_ne hk with hkn|hnk
      · exact hks' (hd w _ _ (mul_le_mul_of_nonneg_left
          (by exact_mod_cast (show k+1 ≤ n by omega)) (show 0 ≤ h.toNNReal from zero_le)) hn)
      · exact hn' (hd w _ _ (mul_le_mul_of_nonneg_left
          (by exact_mod_cast (show n+1 ≤ k by omega)) (show 0 ≤ h.toNNReal from zero_le)) hks)
  have hlim : ∀ᵐ w ∂P, Tendsto (fun h : ℝ => ∑' n : ℕ, A h n w)
      (nhdsWithin 0 (Ioi 0)) (nhds (f w)) := by
    filter_upwards [h0,hbound,hRprops,
      inverseClockApproximatesStrictRecordBeforeHorizon P X hX L F hL] with w hzero hB hRp hcap
    have hAnti : AntitoneOn (W w) (S w) := by
      intro a ha b hb' hab
      have hle : inverseLocalTime L a w ≤ inverseLocalTime L b w := by
        unfold inverseLocalTime
        exact sInf_le_sInf (image_mono fun t ht => hab.trans_lt ht)
      have hfin1 : inverseLocalTime L a w ≠ ⊤ := ha
      have hfin2 : inverseLocalTime L b w ≠ ⊤ := hb'
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hfin1
      obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hfin2
      rw [← hu,← hv] at hle
      change R ((inverseLocalTime L b w).untopD 0) w ≤ R ((inverseLocalTime L a w).untopD 0) w
      rw [← hu,← hv,WithTop.untopD_coe,WithTop.untopD_coe]
      exact hRp.1 (WithTop.coe_le_coe.mp hle)
    have hpos : ∀ s ∈ S w, 0 ≤ W w s := fun s _ => (hRp.2 _).1
    have hWbd : BddBelow (W w '' S w) := ⟨0,by rintro _ ⟨s,hs,rfl⟩; exact hpos s hs⟩
    have hRbd : BddBelow (range (fun t => R t w)) := ⟨0,by rintro _ ⟨t,rfl⟩; exact (hRp.2 t).1⟩
    have hf : sInf (W w '' S w) = f w := by
      apply le_antisymm
      · apply le_ciInf
        intro t
        by_contra! hh
        have hlt1 : R t w < 1 := hh.trans_le
          ((csInf_le hWbd ⟨0,hzero,rfl⟩).trans (hRp.2 _).2)
        have hbeta : 0 < beta := by
          by_contra! hbn
          have he : beta = 0 := le_antisymm hbn hb
          simp [R,he] at hlt1
        have hmax : 0 < runningMaximum X t w := by
          have he := Real.exp_lt_one_iff.mp hlt1
          nlinarith
        have hnear : ∃ x : ℚ, 0 < x ∧ (x:ℝ) < runningMaximum X t w ∧
            Real.exp (-beta*(x:ℝ)) < sInf (W w '' S w) := by
          have hcont : Continuous (fun z : ℝ => Real.exp (-beta*z)) := by fun_prop
          have hopen : IsOpen {z : ℝ | Real.exp (-beta*z) < sInf (W w '' S w)} :=
            isOpen_lt hcont continuous_const
          have hm : runningMaximum X t w ∈ {z : ℝ | Real.exp (-beta*z) < sInf (W w '' S w)} := hh
          obtain ⟨eps,heps,he⟩ := Metric.isOpen_iff.mp hopen _ hm
          obtain ⟨x,hx,hxt⟩ := exists_rat_btwn (show max 0 (runningMaximum X t w-eps) <
            runningMaximum X t w from max_lt hmax (by linarith))
          refine ⟨x,by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hx),hxt,he ?_⟩
          rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hxt)]
          linarith [le_max_right (0:ℝ) (runningMaximum X t w-eps)]
        obtain ⟨x,hx,hxt,hxr⟩ := hnear
        obtain ⟨s,hs,hsx⟩ := hcap t (t+1) (by simp) x hx hxt
        have hs' : s ∈ S w := ne_of_lt (hs.trans_le le_top)
        have hh' : W w s ≤ Real.exp (-beta*(x:ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsx (neg_nonpos.mpr hb))
        exact (not_lt_of_ge ((csInf_le hWbd ⟨s,hs',rfl⟩).trans hh')) hxr
      · apply le_csInf (show (W w '' S w).Nonempty from ⟨W w 0,0,hzero,rfl⟩)
        rintro _ ⟨s,hs,rfl⟩
        exact ciInf_le hRbd _
    rw [← hf]
    apply (terminalLiveMeshRewardLimit (S w) (W w) hzero (hd w) hB (hnext w) hAnti hpos).congr
    intro h
    apply tsum_congr
    intro n
    split_ifs with hn
    · rw [hAeq,if_pos hn]
    · rw [hAeq,if_neg hn]
  have hRm (t : NNReal) : AEStronglyMeasurable (R t) P := by
    have hm := Bridges.randomMaximumAEMeasurableAllTimesV2 P X hX
      (fun _ => t) aemeasurable_const
    exact ((aemeasurable_const.mul hm).exp).aestronglyMeasurable
  have hRb (t : NNReal) : ∀ᵐ w ∂P, ‖R t w‖ ≤ 1 := by
    filter_upwards [hRprops] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (hw.2 t).1]
    exact (hw.2 t).2
  have hRlim : ∀ᵐ w ∂P, Tendsto (fun t => R t w) atTop (nhds (f w)) := by
    filter_upwards [hRprops] with w hw
    exact tendsto_atTop_ciInf hw.1 ⟨0,by rintro _ ⟨t,rfl⟩; exact (hw.2 t).1⟩
  apply (tendsto_congr' _).mp
    (terminalSingleCellMeshIntegralLimit P A R f m hAm hc hlim hRm hRb hRlim hChrono)
  filter_upwards [self_mem_nhdsWithin] with h hh
  apply tsum_congr
  intro n
  exact integral_sub (hAint h hh n).1 (hAint h hh n).2
