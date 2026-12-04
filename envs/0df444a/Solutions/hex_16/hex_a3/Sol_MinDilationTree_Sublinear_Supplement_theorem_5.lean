-- Prove2me | solution 1 for MinDilationTree.Sublinear.Supplement.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:05:17.679779+00:00
-- url     : https://prove2.me/submissions/3deaab86-821b-4a20-96db-a903ee4e4b15

import Mathlib
import Definitions.hex_cd.hex_cd.Def_MinDilationTree_Sublinear_Supplement_Support

section
set_option autoImplicit false

open Complex Set Metric

namespace MinDilationTree.Sublinear.Dev.Core

/-! ### Nonvanishing maps on ℂ and logarithms -/

theorem exists_lift (F : ℂ → ℂ) (hF : Continuous F) (h0 : ∀ z, F z ≠ 0) :
    ∃ H : ℂ → ℂ, Continuous H ∧ ∀ z, Complex.exp (H z) = F z := by
  have cov := Complex.isCoveringMapOn_exp
  let f : C(ℂ, ({0}ᶜ : Set ℂ)) := ⟨fun z => ⟨F z, h0 z⟩, by exact hF.subtype_mk _⟩
  have hcov : IsCoveringMap (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : ({0}ᶜ : Set ℂ))) :=
    Complex.isCoveringMap_exp
  have he : (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : ({0}ᶜ : Set ℂ)))
      (Complex.log (F 0)) = f 0 := by
    apply Subtype.ext
    exact Complex.exp_log (h0 0)
  obtain ⟨H, ⟨_, hH⟩, _⟩ := hcov.existsUnique_continuousMap_lifts f 0 (Complex.log (F 0)) he
  refine ⟨H, H.continuous, fun z => ?_⟩
  have := congrFun hH z
  exact congrArg Subtype.val this

/-- A continuous function with `exp` identically one on a preconnected set is constant. -/
theorem const_of_exp_eq_one {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    (f : X → ℂ) (hf : ContinuousOn f s) (h : ∀ x ∈ s, Complex.exp (f x) = 1)
    {a b : X} (ha : a ∈ s) (hb : b ∈ s) : f a = f b := by
  have hk : ∀ x ∈ s, ∃ k : ℤ, f x = k * (2 * Real.pi * I) := fun x hx =>
    Complex.exp_eq_one_iff.1 (h x hx)
  have hg : ContinuousOn (fun x => (f x).im / (2 * Real.pi)) s :=
    (Complex.continuous_im.comp_continuousOn hf).div_const _
  have hval : ∀ x ∈ s, ∀ k : ℤ, f x = k * (2 * Real.pi * I) → (f x).im / (2 * Real.pi) = k := by
    intro x _ k hk
    rw [hk]
    have : ((k : ℂ) * (2 * Real.pi * I)).im = k * (2 * Real.pi) := by
      simp [Complex.mul_im]
    rw [this]
    field_simp
  obtain ⟨ka, hka⟩ := hk a ha
  obtain ⟨kb, hkb⟩ := hk b hb
  have hab : ka = kb := by
    by_contra hne
    have him := hs.image _ hg
    have hoc := him.ordConnected
    have hA : (ka : ℝ) ∈ (fun x => (f x).im / (2 * Real.pi)) '' s := ⟨a, ha, hval a ha ka hka⟩
    have hB : (kb : ℝ) ∈ (fun x => (f x).im / (2 * Real.pi)) '' s := ⟨b, hb, hval b hb kb hkb⟩
    have key : ∀ m : ℤ, ((m : ℝ) + 1 / 2) ∈ Set.uIcc (ka : ℝ) kb → False := by
      intro m hm
      have := hoc.uIcc_subset hA hB hm
      obtain ⟨x, hx, hxm⟩ := this
      obtain ⟨k, hk'⟩ := hk x hx
      have e := hval x hx k hk'
      have e2 : (k : ℝ) = m + 1 / 2 := e.symm.trans hxm
      have e3 : (2 * k : ℤ) = 2 * m + 1 := by
        have : (2 * (k : ℝ)) = 2 * m + 1 := by rw [e2]; ring
        exact_mod_cast this
      omega
    rcases lt_or_gt_of_ne hne with h1 | h1
    · apply key ka
      have : (ka : ℝ) + 1 ≤ kb := by exact_mod_cast h1
      rw [Set.mem_uIcc]; left; constructor <;> linarith
    · apply key kb
      have : (kb : ℝ) + 1 ≤ ka := by exact_mod_cast h1
      rw [Set.mem_uIcc]; right; constructor <;> linarith
  rw [hka, hkb, hab]

/-- Eilenberg: if `x` lies in a bounded component of the complement of a compact set `K`,
then `z - x` has no continuous logarithm on `K`. -/
theorem no_log (K : Set ℂ) (hK : IsCompact K) (x : ℂ) (hx : x ∉ K)
    (hb : Bornology.IsBounded (connectedComponentIn Kᶜ x))
    (g : ℂ → ℂ) (hg : ContinuousOn g K) (he : ∀ z ∈ K, Complex.exp (g z) = z - x) : False := by
  classical
  set U := connectedComponentIn Kᶜ x with hU
  have hUo : IsOpen U := hK.isClosed.isOpen_compl.connectedComponentIn
  have hxU : x ∈ U := mem_connectedComponentIn hx
  have hfr : frontier U ⊆ K := by
    intro z hz
    by_contra hzK
    have hzo : IsOpen (connectedComponentIn Kᶜ z) := hK.isClosed.isOpen_compl.connectedComponentIn
    have hzm : z ∈ connectedComponentIn Kᶜ z := mem_connectedComponentIn hzK
    have hzc : z ∈ closure U := frontier_subset_closure hz
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hzc _ hzo hzm
    have h1 := connectedComponentIn_eq hy1
    have h2 := connectedComponentIn_eq hy2
    have : z ∈ U := by
      have e : U = connectedComponentIn Kᶜ z := h2.trans h1.symm
      rw [e]; exact hzm
    exact hz.2 (hUo.interior_eq.symm ▸ this)
  -- extend g
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq (Y := ℂ) hK.isClosed
    ⟨K.restrict g, hg.restrict⟩
  have hGK : ∀ z ∈ K, G z = g z := by
    intro z hz
    exact DFunLike.congr_fun hG ⟨z, hz⟩
  set F : ℂ → ℂ := fun z => if z ∈ U then Complex.exp (G z) else z - x with hF
  have hFc : Continuous F := by
    apply continuous_if
    · intro z hz
      have hz' : z ∈ frontier U := hz
      have := hfr hz'
      rw [hGK z this, he z this]
    · exact (Complex.continuous_exp.comp G.continuous).continuousOn
    · exact (continuous_id.sub continuous_const).continuousOn
  have hF0 : ∀ z, F z ≠ 0 := by
    intro z
    simp only [hF]
    split_ifs with h
    · exact Complex.exp_ne_zero _
    · intro h0
      rw [sub_eq_zero] at h0
      exact h (h0 ▸ hxU)
  obtain ⟨H, hHc, hH⟩ := exists_lift F hFc hF0
  obtain ⟨M, hM⟩ := hb.subset_closedBall x
  set N : ℝ := |M| + 1 with hN
  have hNpos : 0 < N := by positivity
  set c : ℝ → ℂ := fun t => x + N * Complex.exp (t * I) with hc
  have hcU : ∀ t, c t ∉ U := by
    intro t h
    have := hM h
    rw [mem_closedBall, dist_eq_norm] at this
    have e : ‖c t - x‖ = N := by
      simp [hc, Complex.norm_exp_ofReal_mul_I, abs_of_pos hNpos]
    rw [e] at this
    have := le_abs_self M
    linarith
  set d : ℝ → ℂ := fun t => H (c t) - (Real.log N + t * I) with hd
  have hdc : Continuous d := by
    have : Continuous c := by fun_prop
    exact (hHc.comp this).sub (by fun_prop)
  have hd1 : ∀ t, Complex.exp (d t) = 1 := by
    intro t
    simp only [hd]
    rw [Complex.exp_sub, hH, Complex.exp_add]
    simp only [hF, if_neg (hcU t)]
    rw [← Complex.ofReal_exp, Real.exp_log hNpos]
    have : c t - x = N * Complex.exp (t * I) := by simp [hc]
    rw [this, div_self]
    exact mul_ne_zero (by exact_mod_cast hNpos.ne') (Complex.exp_ne_zero _)
  have := const_of_exp_eq_one isPreconnected_univ d hdc.continuousOn (fun t _ => hd1 t)
    (a := 0) (b := 2 * Real.pi) (mem_univ _) (mem_univ _)
  have hper : c (2 * Real.pi) = c 0 := by
    simp [hc, Complex.exp_two_pi_mul_I]
  simp only [hd, hper] at this
  have h2 := congrArg Complex.im this
  simp at h2
  linarith [Real.pi_pos]

/-! ### Increments of the argument along segments -/

noncomputable def δ (x u v : ℂ) : ℂ := by
  classical
  exact if x ∈ segment ℝ u v then 0 else Complex.log ((v - x) / (u - x))

theorem ne_left_of_notMem {x u v : ℂ} (h : x ∉ segment ℝ u v) : u - x ≠ 0 := by
  intro h0
  rw [sub_eq_zero] at h0
  exact h (h0 ▸ left_mem_segment ℝ u v)

theorem ne_right_of_notMem {x u v : ℂ} (h : x ∉ segment ℝ u v) : v - x ≠ 0 := by
  intro h0
  rw [sub_eq_zero] at h0
  exact h (h0 ▸ right_mem_segment ℝ u v)

theorem ratio_mem_slitPlane {x u v : ℂ} (h : x ∉ segment ℝ u v) :
    (v - x) / (u - x) ∈ Complex.slitPlane := by
  have hu := ne_left_of_notMem h
  have hv := ne_right_of_notMem h
  rw [Complex.mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  obtain ⟨hre, him⟩ := hc
  set t : ℝ := ((v - x) / (u - x)).re with ht
  have htr : (v - x) / (u - x) = (t : ℂ) := Complex.ext (by simp [ht]) (by simpa using him)
  have hvx : v - x = t * (u - x) := by
    rw [← htr, div_mul_cancel₀ _ hu]
  apply h
  have h1t : 0 < 1 - t := by linarith
  refine ⟨(-t) / (1 - t), 1 / (1 - t), div_nonneg (by linarith) h1t.le,
    div_nonneg zero_le_one h1t.le, by field_simp; ring, ?_⟩
  have h1t' : (1 : ℂ) - t ≠ 0 := by
    have : ((1 - t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1t.ne'
    simpa using this
  have hv' : v = x + t * (u - x) := by rw [← hvx]; ring
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  rw [hv']
  field_simp
  ring

theorem exp_δ {x u v : ℂ} (h : x ∉ segment ℝ u v) :
    Complex.exp (δ x u v) = (v - x) / (u - x) := by
  unfold δ
  rw [if_neg h, Complex.exp_log]
  exact div_ne_zero (ne_right_of_notMem h) (ne_left_of_notMem h)

theorem δ_antisymm (x u v : ℂ) : δ x v u = -δ x u v := by
  unfold δ
  rw [segment_symm ℝ v u]
  split_ifs with h
  · simp
  · have hs := ratio_mem_slitPlane h
    have : (u - x) / (v - x) = ((v - x) / (u - x))⁻¹ := (inv_div _ _).symm
    rw [this, Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hs)]

theorem δ_self (x u : ℂ) : δ x u u = 0 := by
  have h := δ_antisymm x u u
  linear_combination h / 2

/-- Additivity of the increment at an interior point of a segment. -/
theorem δ_split {x u v m : ℂ} (h : x ∉ segment ℝ u v) (hm : m ∈ segment ℝ u v) :
    δ x u v = δ x u m + δ x m v := by
  rw [segment_eq_image_lineMap] at hm
  obtain ⟨t0, ht0, rfl⟩ := hm
  set p : ℝ → ℂ := fun t => AffineMap.lineMap u v t with hp
  have hpm : ∀ t ∈ Icc (0:ℝ) 1, p t ∈ segment ℝ u v := by
    intro t ht
    rw [segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  have h1 : ∀ t ∈ Icc (0:ℝ) 1, x ∉ segment ℝ u (p t) := by
    intro t ht hc
    exact h ((convex_segment u v).segment_subset (left_mem_segment _ _ _) (hpm t ht) hc)
  have h2 : ∀ t ∈ Icc (0:ℝ) 1, x ∉ segment ℝ (p t) v := by
    intro t ht hc
    exact h ((convex_segment u v).segment_subset (hpm t ht) (right_mem_segment _ _ _) hc)
  have hpc : Continuous p := by
    rw [hp]; exact AffineMap.lineMap_continuous
  have hu : u - x ≠ 0 := ne_left_of_notMem h
  set f : ℝ → ℂ := fun t => Complex.log ((p t - x) / (u - x)) +
    Complex.log ((v - x) / (p t - x)) - Complex.log ((v - x) / (u - x)) with hf
  have hfc : ContinuousOn f (Icc 0 1) := by
    apply ContinuousOn.sub _ continuousOn_const
    apply ContinuousOn.add
    · apply ContinuousOn.clog
      · exact ((hpc.sub continuous_const).div_const _).continuousOn
      · intro t ht
        exact ratio_mem_slitPlane (h1 t ht)
    · apply ContinuousOn.clog
      · exact continuousOn_const.div (hpc.sub continuous_const).continuousOn
          (fun t ht => ne_left_of_notMem (h2 t ht))
      · intro t ht
        exact ratio_mem_slitPlane (h2 t ht)
  have hexp : ∀ t ∈ Icc (0:ℝ) 1, Complex.exp (f t) = 1 := by
    intro t ht
    have hpt : p t - x ≠ 0 := ne_left_of_notMem (h2 t ht)
    have hv : v - x ≠ 0 := ne_right_of_notMem h
    simp only [hf]
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log (div_ne_zero hpt hu),
      Complex.exp_log (div_ne_zero hv hpt), Complex.exp_log (div_ne_zero hv hu)]
    field_simp
  have h00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have := const_of_exp_eq_one isPreconnected_Icc f hfc hexp ht0 h00
  have hf0 : f 0 = 0 := by
    have : p 0 = u := by simp [hp]
    simp only [hf, this, div_self hu, Complex.log_one]
    ring
  rw [hf0] at this
  have e : AffineMap.lineMap u v t0 = p t0 := rfl
  rw [e]
  unfold δ
  rw [if_neg h, if_neg (h1 t0 ht0), if_neg (h2 t0 ht0)]
  simp only [hf] at this
  linear_combination -this

/-! ### The increment on a disk that misses `x` -/

theorem disk_notMem {x c u v : ℂ} {ρ : ℝ} (hρ : ρ < ‖x - c‖) (hu : ‖u - c‖ ≤ ρ)
    (hv : ‖v - c‖ ≤ ρ) : x ∉ segment ℝ u v := by
  intro h
  have : segment ℝ u v ⊆ closedBall c ρ :=
    (convex_closedBall c ρ).segment_subset (by rwa [mem_closedBall, dist_eq_norm])
      (by rwa [mem_closedBall, dist_eq_norm])
  have := this h
  rw [mem_closedBall, dist_eq_norm] at this
  linarith

noncomputable def lam (x c z : ℂ) : ℂ := Complex.log ((z - x) / (c - x))

theorem disk_re {x c u : ℂ} {ρ : ℝ} (hρ : ρ < ‖x - c‖) (hu : ‖u - c‖ ≤ ρ) :
    0 < ((u - x) / (c - x)).re := by
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hu
  have hc : c - x ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, sub_self, norm_zero] at hρ
    linarith
  have e : (u - x) / (c - x) = 1 + (u - c) / (c - x) := by
    field_simp
    ring
  have hn : ‖(u - c) / (c - x)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hc), norm_sub_rev c x]
    linarith
  have := (abs_le.1 (Complex.abs_re_le_norm ((u - c) / (c - x)))).1
  rw [e, Complex.add_re, Complex.one_re]
  linarith

theorem δ_disk {x c u v : ℂ} {ρ : ℝ} (hρ : ρ < ‖x - c‖) (hu : ‖u - c‖ ≤ ρ)
    (hv : ‖v - c‖ ≤ ρ) : δ x u v = lam x c v - lam x c u := by
  have hn := disk_notMem hρ hu hv
  have hc : c - x ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, sub_self, norm_zero] at hρ
    have := le_trans (norm_nonneg _) hu
    linarith
  have hux := ne_left_of_notMem hn
  have hvx := ne_right_of_notMem hn
  have ru := disk_re hρ hu
  have rv := disk_re hρ hv
  set α := (u - x) / (c - x) with hα
  set β := (v - x) / (c - x) with hβ
  have hα0 : α ≠ 0 := div_ne_zero hux hc
  have hβ0 : β ≠ 0 := div_ne_zero hvx hc
  have aα : |α.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ru)
  have aβ : |β.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl rv)
  unfold δ lam
  rw [if_neg hn, ← hα, ← hβ]
  have e : (v - x) / (u - x) = β / α := by
    rw [hα, hβ]; field_simp
  rw [e]
  have key : Complex.exp (Complex.log β - Complex.log α) = β / α := by
    rw [Complex.exp_sub, Complex.exp_log hβ0, Complex.exp_log hα0]
  rw [← key, Complex.log_exp]
  · rw [Complex.sub_im, Complex.log_im, Complex.log_im]
    have h1 := abs_lt.1 aα
    have h2 := abs_lt.1 aβ
    linarith
  · rw [Complex.sub_im, Complex.log_im, Complex.log_im]
    have h1 := abs_lt.1 aα
    have h2 := abs_lt.1 aβ
    linarith

/-! ### Sums of increments along walks of a graph -/

section Walks

variable {V : Type*} (G : SimpleGraph V)

def wsum (f : V → V → ℂ) : ∀ {u v : V}, G.Walk u v → ℂ
  | _, _, .nil => 0
  | _, _, .cons (u := u) (v := v) _ w => f u v + wsum f w

noncomputable def wlen (q : V → ℂ) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | _, _, .cons (u := u) (v := v) _ w => ‖q u - q v‖ + wlen q w

theorem wlen_nonneg (q : V → ℂ) {u v : V} (w : G.Walk u v) : 0 ≤ wlen G q w := by
  induction w with
  | nil => simp [wlen]
  | cons h w ih =>
    simp only [wlen]
    have := norm_nonneg (q ‹_› - q ‹_›)
    positivity

theorem norm_le_wlen (q : V → ℂ) {u v : V} (w : G.Walk u v) : ‖q u - q v‖ ≤ wlen G q w := by
  induction w with
  | nil => simp [wlen]
  | @cons a b c h w ih =>
    simp only [wlen]
    calc ‖q a - q c‖ ≤ ‖q a - q b‖ + ‖q b - q c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by linarith

variable {G}

theorem wsum_concat (f : V → V → ℂ) {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    wsum G f (p.concat h) = wsum G f p + f v w := by
  induction p with
  | nil => simp [SimpleGraph.Walk.concat_nil, wsum]
  | cons h' p ih =>
    simp only [SimpleGraph.Walk.concat_cons, wsum]
    rw [ih]; ring

/-- Potentials exist on a tree for antisymmetric edge functions. -/
theorem exists_potential (hG : G.IsTree) (f : V → V → ℂ) (hf : ∀ u v, f v u = -f u v) :
    ∃ Φ : V → ℂ, ∀ {u v : V} (w : G.Walk u v), wsum G f w = Φ v - Φ u := by
  classical
  obtain ⟨root⟩ := hG.connected.nonempty
  have hu := hG.existsUnique_path
  choose P hP hPu using fun v => hu root v
  refine ⟨fun v => wsum G f (P v), ?_⟩
  have hadj : ∀ u v, G.Adj u v → f u v = wsum G f (P v) - wsum G f (P u) := by
    intro u v h
    by_cases hv : v ∈ (P u).support
    · have hu' : u ∉ (P v).support := by
        have hpt : P v = (P u).takeUntil v hv := (hPu v _ ((hP u).takeUntil hv)).symm
        rw [hpt]
        exact SimpleGraph.Walk.endpoint_notMem_support_takeUntil (hP u) hv h.ne
      have : (P v).concat h.symm = P u :=
        hPu u _ (SimpleGraph.Walk.IsPath.concat (hP v) hu' h.symm)
      rw [← this, wsum_concat, hf u v]
      ring
    · have : (P u).concat h = P v :=
        hPu v _ (SimpleGraph.Walk.IsPath.concat (hP u) hv h)
      rw [← this, wsum_concat]
      ring
  intro u v w
  induction w with
  | nil => simp [wsum]
  | @cons a b c h w ih =>
    simp only [wsum]
    rw [ih, hadj a b h]
    ring

/-- A short walk between two points far from `x` does not wind around `x`. -/
theorem short_walk (x : ℂ) (q : V → ℂ) {a b : V} (w : G.Walk a b) (R : ℝ)
    (ha : R ≤ ‖q a - x‖) (hb : R ≤ ‖q b - x‖) (hlen : wlen G q w < 2 * R) :
    x ∉ segment ℝ (q a) (q b) ∧
      wsum G (fun u v => δ x (q u) (q v)) w = δ x (q a) (q b) := by
  set L := wlen G q w with hL
  set ρ := L / 2 with hρ
  have hL0 : 0 ≤ L := wlen_nonneg G q w
  have hρR : ρ < R := by rw [hρ]; linarith
  have hρa : ρ < ‖x - q a‖ := by rw [norm_sub_rev]; linarith
  have hρb : ρ < ‖x - q b‖ := by rw [norm_sub_rev]; linarith
  have hab : ‖q a - q b‖ ≤ L := norm_le_wlen G q w
  set c : ℂ := (1/2 : ℝ) • q a + (1/2 : ℝ) • q b with hc
  have hcab : c ∈ segment ℝ (q a) (q b) :=
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hca : ‖c - q a‖ ≤ ρ := by
    have : c - q a = (1/2 : ℝ) • (q b - q a) := by rw [hc]; module
    rw [this, norm_smul, norm_sub_rev, hρ]
    norm_num
    linarith
  have hcb : ‖c - q b‖ ≤ ρ := by
    have : c - q b = (1/2 : ℝ) • (q a - q b) := by rw [hc]; module
    rw [this, norm_smul, hρ]
    norm_num
    linarith
  have haa : ‖q a - q a‖ ≤ ρ := by simp [hρ]; linarith
  have hbb : ‖q b - q b‖ ≤ ρ := by simp [hρ]; linarith
  have hseg : x ∉ segment ℝ (q a) (q b) := by
    intro h
    have hsub : segment ℝ (q a) (q b) ⊆ segment ℝ (q a) c ∪ segment ℝ c (q b) := by
      intro z hz
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      rcases le_total t (1/2) with h' | h'
      · left
        rw [segment_eq_image_lineMap]
        refine ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
        simp only [AffineMap.lineMap_apply_module, hc]
        module
      · right
        rw [segment_eq_image_lineMap]
        refine ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
        simp only [AffineMap.lineMap_apply_module, hc]
        module
    rcases hsub h with h1 | h1
    · exact disk_notMem hρa haa hca h1
    · exact disk_notMem hρb hcb hbb h1
  refine ⟨hseg, ?_⟩
  -- the second half: the walk stays in the disk around `b`
  have phase2 : ∀ {u e : V} (w' : G.Walk u e), e = b → wlen G q w' ≤ ρ →
      ‖q u - q b‖ ≤ ρ ∧
      wsum G (fun u v => δ x (q u) (q v)) w' = lam x (q b) (q e) - lam x (q b) (q u) := by
    intro u e w'
    induction w' with
    | nil => intro he _; subst he; exact ⟨hbb, by simp [wsum]⟩
    | @cons u v e h w' ih =>
      intro he hl
      simp only [wlen] at hl
      have h1 := wlen_nonneg G q w'
      have h2 := norm_nonneg (q u - q v)
      obtain ⟨i1, i2⟩ := ih he (by linarith)
      have i3 : ‖q u - q b‖ ≤ ρ := by
        have := norm_le_wlen G q (SimpleGraph.Walk.cons h w')
        simp only [wlen] at this
        rw [← he]; linarith
      refine ⟨i3, ?_⟩
      simp only [wsum]
      rw [i2, δ_disk hρb i3 i1]
      ring
  have phase1 : ∀ {u f : V} (w' : G.Walk u f), f = b → ρ < wlen G q w' → wlen G q w' ≤ L →
      ‖q u - q a‖ ≤ L - wlen G q w' →
      ∃ m : ℂ, ‖m - q a‖ ≤ ρ ∧ ‖m - q b‖ ≤ ρ ∧
        wsum G (fun u v => δ x (q u) (q v)) w' =
          (lam x (q a) m - lam x (q a) (q u)) + (lam x (q b) (q f) - lam x (q b) m) := by
    intro u f w'
    induction w' with
    | nil =>
      intro _ h _ _
      simp only [wlen] at h
      rw [hρ] at h
      linarith
    | @cons u v f h w' ih =>
      intro he hl hlL hua
      simp only [wlen] at hl hlL hua
      have h1 := wlen_nonneg G q w'
      have h2 := norm_nonneg (q u - q v)
      have hua' : ‖q u - q a‖ ≤ ρ := by rw [hρ] at hl ⊢; linarith
      have hva : ‖q v - q a‖ ≤ L - wlen G q w' := by
        have := norm_sub_le_norm_sub_add_norm_sub (q v) (q u) (q a)
        rw [norm_sub_rev (q v) (q u)] at this
        linarith
      by_cases hcase : ρ < wlen G q w'
      · obtain ⟨m, m1, m2, m3⟩ := ih he hcase (by linarith) hva
        have hva' : ‖q v - q a‖ ≤ ρ := by rw [hρ] at hcase ⊢; linarith
        refine ⟨m, m1, m2, ?_⟩
        simp only [wsum]
        rw [m3, δ_disk hρa hua' hva']
        ring
      · push Not at hcase
        obtain ⟨vb, hsum⟩ := phase2 w' he hcase
        -- split the edge `u v`
        set e := ‖q u - q v‖ with hedef
        set s := ρ - wlen G q w' with hs
        have hs0 : 0 ≤ s := by linarith
        have hse : s < e := by linarith
        have he0 : 0 < e := lt_of_le_of_lt hs0 hse
        set t : ℝ := s / e with ht
        have ht0 : 0 ≤ t := div_nonneg hs0 he0.le
        have ht1 : t ≤ 1 := (div_le_one he0).2 hse.le
        set m : ℂ := AffineMap.lineMap (q v) (q u) t with hm
        have hmseg : m ∈ segment ℝ (q u) (q v) := by
          rw [segment_symm, segment_eq_image_lineMap]
          exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have hte : t * e = s := div_mul_cancel₀ _ he0.ne'
        have hmv : ‖m - q v‖ = s := by
          have : m - q v = t • (q u - q v) := by
            rw [hm, AffineMap.lineMap_apply_module]; module
          rw [this, norm_smul, Real.norm_of_nonneg ht0, ← hedef, hte]
        have hmu : ‖m - q u‖ = e - s := by
          have : m - q u = (1 - t) • (q v - q u) := by
            rw [hm, AffineMap.lineMap_apply_module]; module
          rw [this, norm_smul, Real.norm_of_nonneg (by linarith), norm_sub_rev, ← hedef]
          rw [sub_mul, one_mul, hte]
        clear_value t
        have mb : ‖m - q b‖ ≤ ρ := by
          have h3 := norm_sub_le_norm_sub_add_norm_sub m (q v) (q b)
          have h4 := norm_le_wlen G q w'
          rw [show q f = q b by rw [he]] at h4
          linarith
        have ma : ‖m - q a‖ ≤ ρ := by
          have h3 := norm_sub_le_norm_sub_add_norm_sub m (q u) (q a)
          rw [hρ] at hs ⊢
          linarith
        refine ⟨m, ma, mb, ?_⟩
        have hxuv : x ∉ segment ℝ (q u) (q v) := by
          intro hx
          have hsub : segment ℝ (q u) (q v) ⊆ segment ℝ (q u) m ∪ segment ℝ m (q v) := by
            intro z hz
            rw [segment_symm, segment_eq_image_lineMap] at hz
            obtain ⟨r, hr, rfl⟩ := hz
            rcases le_total r t with h' | h'
            · right
              rw [segment_symm, segment_eq_image_lineMap]
              rcases ht0.eq_or_lt with h0 | h0
              · have : r = 0 := le_antisymm (h0 ▸ h') hr.1
                refine ⟨0, by simp, by simp [this]⟩
              · refine ⟨r / t, ⟨div_nonneg hr.1 h0.le, (div_le_one h0).2 h'⟩, ?_⟩
                have hr' : r / t * t = r := div_mul_cancel₀ _ h0.ne'
                simp only [hm, AffineMap.lineMap_apply_module]
                have := h0.ne'
                match_scalars <;> field_simp <;> ring
            · left
              rw [segment_symm, segment_eq_image_lineMap]
              rcases ht1.eq_or_lt with h0 | h0
              · have : r = 1 := le_antisymm hr.2 (h0 ▸ h')
                refine ⟨1, by simp, by simp [this]⟩
              · have h0' : 0 < 1 - t := by linarith
                refine ⟨(r - t) / (1 - t), ⟨div_nonneg (by linarith) h0'.le,
                  (div_le_one h0').2 (by linarith [hr.2])⟩, ?_⟩
                have hr' : (r - t) / (1 - t) * (1 - t) = r - t := div_mul_cancel₀ _ h0'.ne'
                simp only [hm, AffineMap.lineMap_apply_module]
                have := h0'.ne'
                match_scalars <;> field_simp <;> ring
          rcases hsub hx with h5 | h5
          · exact disk_notMem hρa hua' ma h5
          · exact disk_notMem hρb mb vb h5
        simp only [wsum]
        rw [hsum, δ_split hxuv hmseg, δ_disk hρa hua' ma, δ_disk hρb mb vb]
        ring
  rcases hL0.eq_or_lt with h0 | h0
  · have hqab : q a = q b := by
      rw [← h0] at hab
      have := norm_le_zero_iff.1 hab
      exact sub_eq_zero.1 this
    have := (phase2 w rfl (by rw [← hL, hρ, ← h0]; norm_num)).2
    rw [this, hqab, δ_self]
    ring
  · obtain ⟨m, m1, m2, m3⟩ := phase1 w rfl (by rw [← hL, hρ]; linarith) (le_of_eq hL.symm)
      (by rw [← hL]; simp)
    rw [m3]
    rw [δ_split hseg hcab, δ_disk hρa haa hca, δ_disk hρb hcb hbb]
    have e1 := δ_disk hρa m1 hca
    have e2 := δ_disk hρb m2 hcb
    linear_combination e1 - e2

end Walks

/-! ### The main lemma: a plane graph whose bounded faces cover a disk -/

theorem main {n : ℕ} (q : Fin n → ℂ) (hq : Function.Injective q)
    (V : Set (Fin n)) (H : SimpleGraph (Fin n)) (hHV : ∀ a b, H.Adj a b → a ∈ V ∧ b ∈ V)
    (hplane : ∀ a b c d, H.Adj a b → H.Adj c d → s(a, b) ≠ s(c, d) →
      ∀ z, z ∈ segment ℝ (q a) (q b) → z ∈ segment ℝ (q c) (q d) →
        ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ z = q v)
    (hvert : ∀ a ∈ V, ∀ c d, H.Adj c d → q a ∈ segment ℝ (q c) (q d) → a = c ∨ a = d)
    (K : Set ℂ) (hK : K = q '' V ∪ {z | ∃ a b, H.Adj a b ∧ z ∈ segment ℝ (q a) (q b)})
    (x : ℂ) (R : ℝ) (hR : 0 < R)
    (hfill : ∀ z ∈ closedBall x R, z ∉ K → Bornology.IsBounded (connectedComponentIn Kᶜ z))
    (T : SimpleGraph (Fin n)) (hT : T.IsTree)
    (hshort : ∀ a b, H.Adj a b → ∃ w : T.Walk a b, wlen T q w < 2 * R) : False := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_potential hT (fun u v => δ x (q u) (q v))
    (fun u v => δ_antisymm x (q u) (q v))
  set O : Set (Fin n) := {a | a ∈ V ∧ R ≤ ‖q a - x‖} with hO
  -- loops of short walks do not wind
  have hloop : ∀ a b, H.Adj a b → a ∈ O → b ∈ O →
      x ∉ segment ℝ (q a) (q b) ∧ δ x (q a) (q b) = Φ b - Φ a := by
    intro a b h ha hb
    obtain ⟨w, hw⟩ := hshort a b h
    obtain ⟨h1, h2⟩ := short_walk x q w R ha.2 hb.2 hw
    exact ⟨h1, h2.symm.trans (hΦ w)⟩
  set c : ℂ → ℂ := fun z => z - (⌊z.im / (2 * Real.pi)⌋ : ℂ) * (2 * Real.pi * I) with hc
  have hcper : ∀ (z : ℂ) (k : ℤ), c (z + k * (2 * Real.pi * I)) = c z := by
    intro z k
    have him : (z + k * (2 * Real.pi * I)).im / (2 * Real.pi) = z.im / (2 * Real.pi) + k := by
      have : (z + k * (2 * Real.pi * I)).im = z.im + k * (2 * Real.pi) := by
        simp [Complex.mul_im]
      rw [this]; field_simp
    simp only [hc]
    rw [him, Int.floor_add_intCast]
    push_cast; ring
  set Λ : Fin n → ℂ := fun a => Φ a - c (Φ a - Complex.log (q a - x)) with hΛ
  have hqx : ∀ a ∈ O, q a - x ≠ 0 := by
    intro a ha h
    have := ha.2
    rw [h, norm_zero] at this
    linarith
  have hΛexp : ∀ a ∈ O, Complex.exp (Λ a) = q a - x := by
    intro a ha
    have e : Λ a = Complex.log (q a - x) +
        (⌊(Φ a - Complex.log (q a - x)).im / (2 * Real.pi)⌋ : ℂ) * (2 * Real.pi * I) := by
      simp only [hΛ, hc]; ring
    rw [e, Complex.exp_add, Complex.exp_log (hqx a ha), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hΛedge : ∀ a b, H.Adj a b → a ∈ O → b ∈ O → Λ b = Λ a + δ x (q a) (q b) := by
    intro a b h ha hb
    obtain ⟨h1, h2⟩ := hloop a b h ha hb
    have : Complex.exp ((Φ b - Complex.log (q b - x)) - (Φ a - Complex.log (q a - x))) = 1 := by
      have e : (Φ b - Complex.log (q b - x)) - (Φ a - Complex.log (q a - x)) =
          δ x (q a) (q b) - Complex.log (q b - x) + Complex.log (q a - x) := by
        rw [h2]; ring
      rw [e, Complex.exp_add, Complex.exp_sub, exp_δ h1, Complex.exp_log (hqx a ha),
        Complex.exp_log (hqx b hb)]
      have := hqx a ha
      have := hqx b hb
      field_simp
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 this
    have : c (Φ b - Complex.log (q b - x)) = c (Φ a - Complex.log (q a - x)) := by
      have e : Φ b - Complex.log (q b - x) =
          (Φ a - Complex.log (q a - x)) + k * (2 * Real.pi * I) := by
        linear_combination hk
      rw [e, hcper]
    simp only [hΛ]
    rw [this, h2]
    ring
  set B : Set ℂ := ball x R with hB
  have houtB : ∀ z, z ∉ B ↔ R ≤ ‖z - x‖ := by
    intro z
    rw [hB, mem_ball, dist_eq_norm, not_lt]
  set K' : Set ℂ := K ∩ Bᶜ with hK'
  set J := {e : Fin n × Fin n // H.Adj e.1 e.2 ∧ e.1 ∈ O} ⊕ {a : Fin n // a ∈ O} with hJ
  set P : J → Set ℂ := fun j => match j with
    | .inl e => segment ℝ (q e.1.1) (q e.1.2) ∩ Bᶜ
    | .inr a => {q a.1} with hP
  set f : J → ℂ → ℂ := fun j z => match j with
    | .inl e => Λ e.1.1 + δ x (q e.1.1) z
    | .inr a => Λ a.1 with hf
  -- the segment from the base point to a point of the piece misses `x`
  have hmiss : ∀ a b, H.Adj a b → a ∈ O → ∀ z ∈ segment ℝ (q a) (q b), z ∉ B →
      x ∉ segment ℝ (q a) z := by
    intro a b h ha z hz hzB hx
    by_cases hb : b ∈ O
    · have := (hloop a b h ha hb).1
      exact this ((convex_segment _ _).segment_subset (left_mem_segment _ _ _) hz hx)
    · have hbB : q b ∈ B := by
        by_contra hc'
        exact hb ⟨(hHV a b h).2, (houtB _).1 hc'⟩
      have hxB : x ∈ B := by rw [hB]; exact mem_ball_self hR
      -- `z` lies between `x` and `q b`
      apply hzB
      have hzxb : z ∈ segment ℝ x (q b) := by
        have h1 : Wbtw ℝ (q a) z (q b) := mem_segment_iff_wbtw.1 hz
        have h2 : Wbtw ℝ (q a) x z := mem_segment_iff_wbtw.1 hx
        exact mem_segment_iff_wbtw.2 (h1.trans_left_right h2)
      exact (convex_ball x R).segment_subset hxB hbB hzxb
  have hcov : K' = ⋃ j, P j := by
    apply subset_antisymm
    · rintro z ⟨hzK, hzB⟩
      rw [hK] at hzK
      rw [mem_iUnion]
      rcases hzK with ⟨a, haV, rfl⟩ | ⟨a, b, hab, hz⟩
      · exact ⟨.inr ⟨a, haV, (houtB _).1 hzB⟩, rfl⟩
      · by_cases ha : a ∈ O
        · exact ⟨.inl ⟨(a, b), hab, ha⟩, hz, hzB⟩
        · by_cases hb : b ∈ O
          · refine ⟨.inl ⟨(b, a), hab.symm, hb⟩, ?_, hzB⟩
            rw [segment_symm]; exact hz
          · exfalso
            have haB : q a ∈ B := by
              by_contra h'
              exact ha ⟨(hHV a b hab).1, (houtB _).1 h'⟩
            have hbB : q b ∈ B := by
              by_contra h'
              exact hb ⟨(hHV a b hab).2, (houtB _).1 h'⟩
            exact hzB ((convex_ball x R).segment_subset haB hbB hz)
    · apply iUnion_subset
      rintro (⟨⟨a, b⟩, hab, ha⟩ | ⟨a, ha⟩) z hz
      · refine ⟨?_, hz.2⟩
        rw [hK]
        exact Or.inr ⟨a, b, hab, hz.1⟩
      · have : z = q a := hz
        subst this
        refine ⟨?_, (houtB _).2 ha.2⟩
        rw [hK]
        exact Or.inl ⟨a, ha.1, rfl⟩
  have hsegc : ∀ a b : Fin n, IsCompact (segment ℝ (q a) (q b)) := by
    intro a b
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hPcl : ∀ j, IsClosed (P j) := by
    rintro (⟨⟨a, b⟩, hab, ha⟩ | ⟨a, ha⟩)
    · exact (hsegc a b).isClosed.inter (by rw [hB]; exact isOpen_ball.isClosed_compl)
    · exact isClosed_singleton
  have hPcont : ∀ j, ContinuousOn (f j) (P j) := by
    rintro (⟨⟨a, b⟩, hab, ha⟩ | ⟨a, ha⟩)
    · have heq : EqOn (fun z => Λ a + δ x (q a) z)
          (fun z => Λ a + Complex.log ((z - x) / (q a - x)))
          (segment ℝ (q a) (q b) ∩ Bᶜ) := by
        intro z hz
        have := hmiss a b hab ha z hz.1 hz.2
        simp only [δ, if_neg this]
      refine ContinuousOn.congr ?_ heq
      apply continuousOn_const.add
      apply ContinuousOn.clog
      · exact ((continuous_id.sub continuous_const).div_const _).continuousOn
      · intro z hz
        exact ratio_mem_slitPlane (hmiss a b hab ha z hz.1 hz.2)
    · exact continuousOn_const
  -- values at vertices
  have hvertex : ∀ (j : J) (v : Fin n), v ∈ O → q v ∈ P j → f j (q v) = Λ v := by
    rintro (⟨⟨a, b⟩, hab, ha⟩ | ⟨a, ha⟩) v hv hm
    · rcases hvert v hv.1 a b hab hm.1 with rfl | rfl
      · simp only [hf, δ_self, add_zero]
      · simp only [hf]
        exact (hΛedge a v hab ha hv).symm
    · have : v = a := hq hm
      simp only [hf, this]
  have hagree : ∀ (i j : J) (z : ℂ), z ∈ P i → z ∈ P j → f i z = f j z := by
    intro i j z hi hj
    rcases i with ⟨⟨a, b⟩, hab, ha⟩ | ⟨a, ha⟩
    · rcases j with ⟨⟨c', d⟩, hcd, hc'⟩ | ⟨c', hc'⟩
      · by_cases hsame : s(a, b) = s(c', d)
        · rcases Sym2.eq_iff.1 hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · have h1 := hΛedge a b hab ha hc'
            have hx := (hloop a b hab ha hc').1
            have h2 := δ_split hx hi.1
            simp only [hf]
            rw [h1, h2, δ_antisymm x z (q b)]
            ring
        · obtain ⟨v, v1, v2, rfl⟩ := hplane a b c' d hab hcd hsame z hi.1 hj.1
          have hvO : v ∈ O := by
            refine ⟨?_, (houtB _).1 hi.2⟩
            rcases v1 with rfl | rfl
            · exact (hHV _ _ hab).1
            · exact (hHV _ _ hab).2
          rw [hvertex (.inl ⟨(a, b), hab, ha⟩) v hvO hi,
            hvertex (.inl ⟨(c', d), hcd, hc'⟩) v hvO hj]
      · have : z = q c' := hj
        subst this
        rw [hvertex (.inl ⟨(a, b), hab, ha⟩) c' hc' hi]
    · have : z = q a := hi
      subst this
      rw [hvertex j a ha hj]
  set g : ℂ → ℂ := fun z => if h : ∃ j, z ∈ P j then f h.choose z else 0 with hg
  have hgP : ∀ j, EqOn g (f j) (P j) := by
    intro j z hz
    have h : ∃ j, z ∈ P j := ⟨j, hz⟩
    simp only [hg, dif_pos h]
    exact hagree _ _ z h.choose_spec hz
  have hgc : ContinuousOn g K' := by
    rw [hcov]
    exact (locallyFinite_of_finite P).continuousOn_iUnion hPcl
      (fun j => (hPcont j).congr (hgP j))
  have hge : ∀ z ∈ K', Complex.exp (g z) = z - x := by
    intro z hz
    rw [hcov, mem_iUnion] at hz
    obtain ⟨j, hj⟩ := hz
    rw [hgP j hj]
    rcases j with ⟨⟨a, b⟩, hab, ha⟩ | ⟨a, ha⟩
    · have hx := hmiss a b hab ha z hj.1 hj.2
      simp only [hf]
      rw [Complex.exp_add, hΛexp a ha, exp_δ hx]
      exact mul_div_cancel₀ _ (hqx a ha)
    · have : z = q a := hj
      subst this
      exact hΛexp a ha
  have hKc : IsCompact K := by
    rw [hK]
    apply IsCompact.union
    · exact (Set.toFinite (q '' V)).isCompact
    · have : {z | ∃ a b, H.Adj a b ∧ z ∈ segment ℝ (q a) (q b)} =
          ⋃ e ∈ {e : Fin n × Fin n | H.Adj e.1 e.2}, segment ℝ (q e.1) (q e.2) := by
        ext z
        simp
      rw [this]
      exact (Set.toFinite _).isCompact_biUnion (fun e _ => hsegc _ _)
  have hK'c : IsCompact K' := by
    rw [hK']
    exact hKc.inter_right (by rw [hB]; exact isOpen_ball.isClosed_compl)
  have hxK' : x ∉ K' := by
    intro h
    exact h.2 (by rw [hB]; exact mem_ball_self hR)
  refine no_log K' hK'c x hxK' ?_ g hgc hge
  -- `x` lies in a bounded component of the complement of `K'`
  obtain ⟨M, hM⟩ := hKc.isBounded.subset_closedBall x
  set N : ℝ := max M R with hN
  have hsub : connectedComponentIn K'ᶜ x ⊆ closedBall x N := by
    intro w hw
    by_contra hwN
    rw [mem_closedBall, dist_eq_norm, not_le] at hwN
    set U := connectedComponentIn K'ᶜ x with hU
    have hUo : IsOpen U := hK'c.isClosed.isOpen_compl.connectedComponentIn
    have hUc : IsConnected U := isConnected_connectedComponentIn_iff.2 hxK'
    have hpc := (hUo.isConnected_iff_isPathConnected).1 hUc
    have hj := hpc.joinedIn x (mem_connectedComponentIn hxK') w hw
    set γ := hj.somePath with hγ
    have hγU : ∀ t, γ t ∈ U := hj.somePath_mem
    set γ' : ℝ → ℂ := ⇑γ.extend with hγ'
    have hγ'c : Continuous γ' := γ.extend.continuous
    set S : Set ℝ := Icc 0 1 ∩ {t | ‖γ' t - x‖ ≤ R} with hS
    have hSc : IsCompact S :=
      isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)
    have hSne : S.Nonempty := by
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      show ‖γ' 0 - x‖ ≤ R
      rw [hγ', γ.extend_zero, sub_self, norm_zero]
      exact hR.le
    obtain ⟨t, htS, htmax⟩ := hSc.exists_isGreatest hSne
    have hγ'U : ∀ s ∈ Icc (0:ℝ) 1, γ' s ∈ U := by
      intro s hs
      rw [hγ', γ.extend_apply hs]
      exact hγU _
    have h1 : γ' 1 = w := γ.extend_one
    have hRN : R ≤ N := le_max_right _ _
    have ht1 : t < 1 := by
      rcases htS.1.2.eq_or_lt with h | h
      · have := htS.2
        simp only [mem_setOf_eq, h, h1] at this
        linarith
      · exact h
    have hafter : ∀ s ∈ Ioc t 1, R < ‖γ' s - x‖ := by
      intro s hs
      by_contra hc'
      push Not at hc'
      have : s ∈ S := ⟨⟨le_trans htS.1.1 hs.1.le, hs.2⟩, hc'⟩
      exact absurd (htmax this) (not_le.2 hs.1)
    have htR : R ≤ ‖γ' t - x‖ := by
      have hcl : IsClosed {s | R ≤ ‖γ' s - x‖} := isClosed_le continuous_const (by fun_prop)
      have : closure (Ioc t 1) ⊆ {s | R ≤ ‖γ' s - x‖} :=
        closure_minimal (fun s hs => (hafter s hs).le) hcl
      rw [closure_Ioc ht1.ne] at this
      exact this ⟨le_rfl, ht1.le⟩
    have hpath : γ' '' Icc t 1 ⊆ Kᶜ := by
      rintro z ⟨s, hs, rfl⟩ hzK
      have hsR : R ≤ ‖γ' s - x‖ := by
        rcases hs.1.eq_or_lt with h | h
        · rw [← h]; exact htR
        · exact (hafter s ⟨h, hs.2⟩).le
      have : γ' s ∈ K' := ⟨hzK, (houtB _).2 hsR⟩
      exact (connectedComponentIn_subset K'ᶜ x) (hγ'U s ⟨le_trans htS.1.1 hs.1, hs.2⟩) this
    set z := γ' t with hz
    have hzB : z ∈ closedBall x R := by
      rw [mem_closedBall, dist_eq_norm]; exact htS.2
    have hzK : z ∉ K := hpath ⟨t, ⟨le_rfl, ht1.le⟩, rfl⟩
    have hbz := hfill z hzB hzK
    -- the ray beyond `w`
    set ray : Set ℂ := (fun s : ℝ => x + s • (w - x)) '' Ici 1 with hray
    have hrayc : IsPreconnected ray :=
      isPreconnected_Ici.image _ (by fun_prop : Continuous fun s : ℝ => x + s • (w - x)).continuousOn
    have hrayK : ray ⊆ Kᶜ := by
      rintro y ⟨s, hs, rfl⟩ hyK
      have := hM hyK
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (le_trans zero_le_one hs)] at this
      have h2 : ‖w - x‖ ≤ s * ‖w - x‖ := le_mul_of_one_le_left (norm_nonneg _) hs
      have h3 : M ≤ N := le_max_left _ _
      linarith
    have hw_ray : w ∈ ray := ⟨1, by simp, by simp⟩
    have hconn : IsPreconnected (γ' '' Icc t 1 ∪ ray) := by
      refine IsPreconnected.union w ⟨1, ⟨ht1.le, le_rfl⟩, h1⟩ hw_ray ?_ hrayc
      exact isPreconnected_Icc.image _ hγ'c.continuousOn
    have hcomp : γ' '' Icc t 1 ∪ ray ⊆ connectedComponentIn Kᶜ z :=
      hconn.subset_connectedComponentIn (Or.inl ⟨t, ⟨le_rfl, ht1.le⟩, rfl⟩)
        (union_subset hpath hrayK)
    obtain ⟨M', hM'⟩ := hbz.subset_closedBall x
    have hwx : 0 < ‖w - x‖ := lt_of_le_of_lt (le_trans hR.le hRN) hwN
    set s : ℝ := max 1 ((|M'| + 1) / ‖w - x‖) with hs
    have hs1 : (1:ℝ) ≤ s := le_max_left _ _
    have := hM' (hcomp (Or.inr ⟨s, hs1, rfl⟩))
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (le_trans zero_le_one hs1)] at this
    have h2 : |M'| + 1 ≤ s * ‖w - x‖ := by
      have := le_max_right 1 ((|M'| + 1) / ‖w - x‖)
      rwa [← hs, div_le_iff₀ hwx] at this
    have := le_abs_self M'
    linarith
  exact (isBounded_closedBall).subset hsub

end MinDilationTree.Sublinear.Dev.Core
end

section
set_option autoImplicit false

open scoped ENNReal
open Set Metric

namespace MinDilationTree.Sublinear.Dev.Wrap

open MinDilationTree.Sublinear

noncomputable def φ : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

theorem φ_norm (a b : Plane) : ‖φ a - φ b‖ = ‖a - b‖ := by
  rw [← map_sub, φ.norm_map]

theorem φ_segment (a b : Plane) : φ '' segment ℝ a b = segment ℝ (φ a) (φ b) := by
  have := image_segment ℝ (φ.toLinearEquiv.toLinearMap.toAffineMap) a b
  simpa using this

theorem φ_mem_segment {z a b : Plane} : φ z ∈ segment ℝ (φ a) (φ b) ↔ z ∈ segment ℝ a b := by
  rw [← φ_segment]
  exact φ.injective.mem_set_image

theorem wlen_eq {n : ℕ} (p : Fin n → Plane) (T : SimpleGraph (Fin n)) {a b : Fin n}
    (w : T.Walk a b) :
    walkLength p T w = ENNReal.ofReal (Core.wlen T (fun i => φ (p i)) w) := by
  induction w with
  | nil => simp [walkLength, Core.wlen]
  | cons h w ih =>
    simp only [walkLength, Core.wlen]
    rw [ih, ← φ_norm, ← ENNReal.ofReal_add (norm_nonneg _) (Core.wlen_nonneg _ _ _)]

/-- The reduction of the dilation bound to the topological core lemma. -/
theorem opt_ge {n : ℕ} (p : Fin n → Plane) (hp : Function.Injective p)
    (V : Set (Fin n)) (H : SimpleGraph (Fin n)) (hHV : ∀ a b, H.Adj a b → a ∈ V ∧ b ∈ V)
    (r : ℝ) (hr : 0 < r) (hlen : ∀ a b, H.Adj a b → ‖p a - p b‖ ≤ r)
    (hplane : ∀ a b c d, H.Adj a b → H.Adj c d → s(a, b) ≠ s(c, d) →
      ∀ z, z ∈ segment ℝ (p a) (p b) → z ∈ segment ℝ (p c) (p d) →
        ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ z = p v)
    (hvert : ∀ a ∈ V, ∀ c d, H.Adj c d → p a ∈ segment ℝ (p c) (p d) → a = c ∨ a = d)
    (K : Set Plane) (hK : K = p '' V ∪ {z | ∃ a b, H.Adj a b ∧ z ∈ segment ℝ (p a) (p b)})
    (x : Plane) (R : ℝ)
    (hfill : ∀ z ∈ closedBall x R, z ∉ K → Bornology.IsBounded (connectedComponentIn Kᶜ z)) :
    ENNReal.ofReal (2 * R / r) ≤ opt p := by
  unfold opt
  refine le_iInf fun T => le_iInf fun hT => ?_
  rcases le_or_gt R 0 with hR | hR
  · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)]
    exact bot_le
  by_contra hc
  rw [not_le] at hc
  set q : Fin n → ℂ := fun i => φ (p i) with hq
  have hqi : Function.Injective q := φ.injective.comp hp
  have hshort : ∀ a b, H.Adj a b → ∃ w : T.Walk a b, Core.wlen T q w < 2 * R := by
    intro a b hab
    have hne : a ≠ b := hab.ne
    have hd : 0 < ‖p a - p b‖ := norm_pos_iff.2 (sub_ne_zero.2 (hp.ne hne))
    have h1 : pairDilation p T a b < ENNReal.ofReal (2 * R / r) := by
      refine lt_of_le_of_lt ?_ hc
      unfold dilation
      exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hne le_rfl))
    unfold pairDilation at h1
    rw [ENNReal.div_lt_iff (Or.inl (by simpa using hd)) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul (by positivity)] at h1
    have h2 : graphDistance p T a b < ENNReal.ofReal (2 * R) := by
      refine lt_of_lt_of_le h1 (ENNReal.ofReal_le_ofReal ?_)
      rw [div_mul_eq_mul_div, div_le_iff₀ hr]
      exact mul_le_mul_of_nonneg_left (hlen a b hab) (by linarith)
    unfold graphDistance at h2
    obtain ⟨w, hw⟩ := iInf_lt_iff.1 h2
    rw [wlen_eq, ENNReal.ofReal_lt_ofReal_iff (by linarith)] at hw
    exact ⟨w, hw⟩
  set K' : Set ℂ := φ '' K with hK'
  refine Core.main q hqi V H hHV ?_ ?_ K' ?_ (φ x) R hR ?_ T hT hshort
  · intro a b c d hab hcd hne z hz1 hz2
    obtain ⟨z0, rfl⟩ := φ.surjective z
    obtain ⟨v, v1, v2, v3⟩ := hplane a b c d hab hcd hne z0 (φ_mem_segment.1 hz1)
      (φ_mem_segment.1 hz2)
    exact ⟨v, v1, v2, by rw [v3]⟩
  · intro a ha c d hcd hm
    exact hvert a ha c d hcd (φ_mem_segment.1 hm)
  · rw [hK', hK, image_union, ← image_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨z0, ⟨a, b, hab, hz⟩, rfl⟩
      exact ⟨a, b, hab, φ_mem_segment.2 hz⟩
    · rintro ⟨a, b, hab, hz⟩
      obtain ⟨z0, rfl⟩ := φ.surjective z
      exact ⟨z0, ⟨a, b, hab, φ_mem_segment.1 hz⟩, rfl⟩
  · intro z hz hzK
    obtain ⟨z0, rfl⟩ := φ.surjective z
    have hz0 : z0 ∈ closedBall x R := by
      rw [mem_closedBall] at hz ⊢
      rwa [φ.dist_map] at hz
    have hz0K : z0 ∉ K := fun h => hzK ⟨z0, h, rfl⟩
    have hb := hfill z0 hz0 hz0K
    have hcomp : K'ᶜ = φ '' Kᶜ := by
      rw [hK']
      exact (image_compl_eq (f := φ) ⟨φ.injective, φ.surjective⟩).symm
    have := φ.toHomeomorph.image_connectedComponentIn (s := Kᶜ) hz0K
    have e : connectedComponentIn K'ᶜ (φ z0) = φ '' connectedComponentIn Kᶜ z0 := by
      rw [hcomp]
      exact this.symm
    rw [e]
    obtain ⟨M, hM⟩ := hb.subset_closedBall x
    refine (isBounded_closedBall (x := φ x) (r := M)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_closedBall, φ.dist_map]
    exact hM hy

end MinDilationTree.Sublinear.Dev.Wrap

namespace MinDilationTree.Sublinear.Supplement

open MinDilationTree.Sublinear

theorem chk_theorem_5 {n : ℕ} (p : Fin n → Plane) (hp : Function.Injective p)
    (D : SimpleGraph (Fin n)) (hD : IsDelaunay p D) (r : ℝ) (hr : 0 < r)
    (P : Set Plane) (hP : P ∈ support p D r)
    (x : Plane) (R : ℝ) (hdisk : Metric.closedBall x R ⊆ P) :
    ENNReal.ofReal (2 * R / r) ≤ opt p := by
  obtain ⟨⟨i, hi⟩, _⟩ := hP
  set G := thresholdGraph p D r with hG
  set V : Set (Fin n) := {j | G.Reachable i j} with hV
  let H : SimpleGraph (Fin n) :=
    { Adj := fun a b => G.Adj a b ∧ G.Reachable i a
      symm := ⟨fun a b h => ⟨h.1.symm, h.2.trans h.1.reachable⟩⟩
      loopless := ⟨fun a h => G.irrefl h.1⟩ }
  have hHD : ∀ a b, H.Adj a b → D.Adj a b := fun a b h => h.1.1
  have hplane : ∀ a b c d, H.Adj a b → H.Adj c d → s(a, b) ≠ s(c, d) →
      ∀ z, z ∈ segment ℝ (p a) (p b) → z ∈ segment ℝ (p c) (p d) →
        ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ z = p v := by
    intro a b c d hab hcd hne z h1 h2
    have c1 : a ≠ c ∨ b ≠ d := by
      by_contra h
      push Not at h
      exact hne (by rw [h.1, h.2])
    have c2 : a ≠ d ∨ b ≠ c := by
      by_contra h
      push Not at h
      exact hne (by rw [h.1, h.2, Sym2.eq_swap])
    have := hD.1 a b c d (hHD _ _ hab) (hHD _ _ hcd) c1 c2 ⟨h1, h2⟩
    obtain ⟨m1, m2⟩ := this
    have m1' : z = p a ∨ z = p b := m1
    have m2' : z = p c ∨ z = p d := m2
    rcases m1' with rfl | rfl
    · refine ⟨a, Or.inl rfl, ?_, rfl⟩
      rcases m2' with h | h
      · exact Or.inl (hp h)
      · exact Or.inr (hp h)
    · refine ⟨b, Or.inr rfl, ?_, rfl⟩
      rcases m2' with h | h
      · exact Or.inl (hp h)
      · exact Or.inr (hp h)
  refine Dev.Wrap.opt_ge p hp V H ?_ r hr ?_ hplane ?_ (componentTrace p G i) ?_ x R ?_
  · intro a b h
    exact ⟨h.2, h.2.trans h.1.reachable⟩
  · intro a b h
    exact h.1.2
  · intro a ha c d hcd hm
    by_cases hac : a = c
    · exact Or.inl hac
    -- `a` has an incident edge
    have hex : ∃ e, G.Adj a e := by
      have hca : G.Reachable a c := (ha : G.Reachable i a).symm.trans hcd.2
      obtain ⟨w⟩ := hca
      cases w with
      | nil => exact absurd rfl hac
      | cons h _ => exact ⟨_, h⟩
    obtain ⟨e, he⟩ := hex
    have hae : H.Adj a e := ⟨he, ha⟩
    by_cases hs : s(a, e) = s(c, d)
    · rcases Sym2.eq_iff.1 hs with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨v, _, v2, v3⟩ := hplane a e c d hae hcd hs (p a) (left_mem_segment _ _ _) hm
    have := hp v3
    rwa [← this] at v2
  · unfold componentTrace
    ext z
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, k, hj, hjk, hz⟩)
      · exact Or.inl ⟨j, hj, rfl⟩
      · exact Or.inr ⟨j, k, ⟨hjk, hj⟩, hz⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨j, k, hjk, hz⟩)
      · exact Or.inl ⟨j, hj, rfl⟩
      · exact Or.inr ⟨j, k, hjk.2, hjk.1, hz⟩
  · intro z hz hzK
    have := hdisk hz
    rw [← hi] at this
    rcases this with h | h
    · exact absurd h hzK
    · exact h.2

end MinDilationTree.Sublinear.Supplement
end

theorem solution : type_of% @MinDilationTree.Sublinear.Supplement.chk_theorem_5 := @MinDilationTree.Sublinear.Supplement.chk_theorem_5
