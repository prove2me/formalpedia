-- Prove2me | solution 1 for EthierKurtz.spin_flip_cylinder_range_dense
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T11:51:21.360034+00:00
-- url     : https://prove2.me/submissions/a4caed93-00e8-47c3-9e48-4eef5e889734

import Definitions.hex_53.hex_3e.Def_EthierKurtz_spinFlipGraph

open Filter
open scoped Topology BigOperators ENNReal

namespace EthierKurtz.SpinFlipRangeProof

open EthierKurtz

section Basic

variable {S : Type*}

theorem abs_sub_le_two_norm (f : C(S → Bool, ℝ)) (a b : S → Bool) : |f a - f b| ≤ 2 * ‖f‖ := by
  have h1 := f.norm_coe_le_norm a
  have h2 := f.norm_coe_le_norm b
  rw [Real.norm_eq_abs] at h1 h2
  calc |f a - f b| ≤ |f a| + |f b| := abs_sub _ _
    _ ≤ 2 * ‖f‖ := by linarith

theorem bddAbove_range_flip (f : C(S → Bool, ℝ)) (i : S) :
    BddAbove (Set.range (fun η : S → Bool => |f (spinFlip i η) - f η|)) :=
  ⟨2 * ‖f‖, by rintro _ ⟨η, rfl⟩; exact abs_sub_le_two_norm f _ _⟩

theorem abs_sub_le_spinVariation (f : C(S → Bool, ℝ)) (i : S) (η : S → Bool) :
    |f (spinFlip i η) - f η| ≤ spinVariation f i :=
  le_csSup (bddAbove_range_flip f i) ⟨η, rfl⟩

theorem spinVariation_nonneg (f : C(S → Bool, ℝ)) (i : S) : 0 ≤ spinVariation f i :=
  (abs_nonneg _).trans (abs_sub_le_spinVariation f i (fun _ => false))

theorem spinVariation_le_iff (f : C(S → Bool, ℝ)) (i : S) (b : ℝ) :
    spinVariation f i ≤ b ↔ ∀ η, |f (spinFlip i η) - f η| ≤ b := by
  refine ⟨fun h η => (abs_sub_le_spinVariation f i η).trans h, fun h => ?_⟩
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨η, rfl⟩; exact h η)

theorem spinFlip_apply (i k : S) (η : S → Bool) [DecidableEq S] :
    spinFlip i η k = if k = i then !η i else η k := by
  unfold spinFlip
  by_cases h : k = i
  · subst h; simp
  · simp [h]

theorem spinFlip_apply_of_ne {i k : S} (h : k ≠ i) (η : S → Bool) :
    spinFlip i η k = η k := by
  classical
  rw [spinFlip_apply, if_neg h]

theorem spinFlip_apply_self (i : S) (η : S → Bool) : spinFlip i η i = !η i := by
  classical
  rw [spinFlip_apply, if_pos rfl]

theorem spinFlip_spinFlip (i : S) (η : S → Bool) : spinFlip i (spinFlip i η) = η := by
  classical
  funext k; simp only [spinFlip_apply]; split_ifs <;> simp_all

theorem spinFlip_comm (i k : S) (η : S → Bool) :
    spinFlip i (spinFlip k η) = spinFlip k (spinFlip i η) := by
  classical
  funext m; simp only [spinFlip_apply]
  split_ifs <;> subst_vars <;> simp_all

theorem continuous_spinFlip (k : S) : Continuous (spinFlip k : (S → Bool) → S → Bool) := by
  classical
  refine continuous_pi fun m => ?_
  by_cases hm : m = k
  · subst hm
    simp only [spinFlip_apply_self]
    exact (continuous_of_discreteTopology (f := fun b : Bool => !b)).comp (continuous_apply m)
  · simp only [spinFlip_apply_of_ne hm]; exact continuous_apply m

/-- A function depending only on finitely many coordinates. -/
def IsCylinder (f : C(S → Bool, ℝ)) : Prop :=
  ∃ F : Finset S, ∀ η ξ : S → Bool, (∀ i ∈ F, η i = ξ i) → f η = f ξ

theorem IsCylinder.add {f g : C(S → Bool, ℝ)} (hf : IsCylinder f) (hg : IsCylinder g) :
    IsCylinder (f + g) := by
  classical
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  refine ⟨F ∪ G, fun η ξ h => ?_⟩
  simp only [ContinuousMap.add_apply]
  rw [hF η ξ (fun i hi => h i (Finset.mem_union_left _ hi)),
    hG η ξ (fun i hi => h i (Finset.mem_union_right _ hi))]

theorem IsCylinder.mul {f g : C(S → Bool, ℝ)} (hf : IsCylinder f) (hg : IsCylinder g) :
    IsCylinder (f * g) := by
  classical
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  refine ⟨F ∪ G, fun η ξ h => ?_⟩
  simp only [ContinuousMap.mul_apply]
  rw [hF η ξ (fun i hi => h i (Finset.mem_union_left _ hi)),
    hG η ξ (fun i hi => h i (Finset.mem_union_right _ hi))]

/-- The subalgebra of cylinder functions. -/
noncomputable def cylSubalgebra : Subalgebra ℝ C(S → Bool, ℝ) where
  carrier := {f | IsCylinder f}
  mul_mem' := IsCylinder.mul
  add_mem' := IsCylinder.add
  algebraMap_mem' _ := ⟨∅, fun _ _ _ => rfl⟩

/-- Cylinder functions are dense (Stone–Weierstrass). -/
theorem dense_isCylinder : Dense {f : C(S → Bool, ℝ) | IsCylinder f} := by
  have h := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (cylSubalgebra (S := S)) ?_
  · have : closure ((cylSubalgebra (S := S)) : Set C(S → Bool, ℝ)) = Set.univ := by
      rw [← Subalgebra.topologicalClosure_coe, h]; rfl
    exact dense_iff_closure_eq.2 this
  · intro η ξ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    let g : C(S → Bool, ℝ) := ⟨fun ζ => if ζ i then 1 else 0,
      (continuous_of_discreteTopology (f := fun b : Bool => if b then (1:ℝ) else 0)).comp
        (continuous_apply i)⟩
    refine ⟨g, ⟨g, ⟨{i}, fun a b h => ?_⟩, rfl⟩, ?_⟩
    · simp [g, h i (Finset.mem_singleton_self i)]
    · simp only [g, ContinuousMap.coe_mk]
      cases hη : η i <;> cases hξ : ξ i <;> simp_all

theorem spinVariation_eq_zero_of_not_mem {F : Finset S} {f : C(S → Bool, ℝ)}
    (hf : ∀ η ζ : S → Bool, (∀ i ∈ F, η i = ζ i) → f η = f ζ) {k : S} (hk : k ∉ F) :
    spinVariation f k = 0 := by
  refine le_antisymm ((spinVariation_le_iff f k 0).2 fun η => ?_) (spinVariation_nonneg f k)
  rw [hf (spinFlip k η) η (fun i hi => spinFlip_apply_of_ne (by rintro rfl; exact hk hi) η),
    sub_self, abs_zero]

theorem flip_sub_eq_zero_of_not_mem {F : Finset S} {f : C(S → Bool, ℝ)}
    (hf : ∀ η ζ : S → Bool, (∀ i ∈ F, η i = ζ i) → f η = f ζ) {k : S} (hk : k ∉ F)
    (η : S → Bool) : f (spinFlip k η) - f η = 0 := by
  rw [hf (spinFlip k η) η (fun i hi => spinFlip_apply_of_ne (by rintro rfl; exact hk hi) η),
    sub_self]

end Basic

section Graph

variable {S : Type*} (c : S → C(S → Bool, ℝ))

theorem norm_flip_term_le (hnonneg : ∀ i η, 0 ≤ c i η) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M)
    (f : C(S → Bool, ℝ)) (i : S) (η : S → Bool) :
    ‖c i η * (f (spinFlip i η) - f η)‖ ≤ M * spinVariation f i := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnonneg i η)]
  have h1 : c i η ≤ M := by
    have := (c i).norm_coe_le_norm η
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (hM i))
  exact mul_le_mul h1 (abs_sub_le_spinVariation f i η) (abs_nonneg _)
    ((hnonneg i η).trans h1)

theorem flip_series_summable (hnonneg : ∀ i η, 0 ≤ c i η) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M)
    (f : C(S → Bool, ℝ)) (hf : Summable (spinVariation f)) (η : S → Bool) :
    Summable (fun i => c i η * (f (spinFlip i η) - f η)) :=
  Summable.of_norm_bounded (hf.mul_left M) fun i => norm_flip_term_le c hnonneg M hM f i η

theorem flip_series_continuous (hnonneg : ∀ i η, 0 ≤ c i η) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M)
    (f : C(S → Bool, ℝ)) (hf : Summable (spinVariation f)) :
    Continuous (fun η => ∑' i, c i η * (f (spinFlip i η) - f η)) := by
  refine continuous_tsum (fun i => ?_) (hf.mul_left M)
    (fun i η => norm_flip_term_le c hnonneg M hM f i η)
  exact (c i).continuous.mul ((f.continuous.comp (continuous_spinFlip i)).sub f.continuous)

theorem exists_mem_spinFlipGraph (hnonneg : ∀ i η, 0 ≤ c i η) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M)
    (f : C(S → Bool, ℝ)) (hf : Summable (spinVariation f)) :
    ∃ g, (f, g) ∈ spinFlipGraph c :=
  ⟨⟨_, flip_series_continuous c hnonneg M hM f hf⟩, hf, fun _ => rfl⟩

theorem summable_of_isCylinder (f : C(S → Bool, ℝ)) (hf : IsCylinder f) :
    Summable (spinVariation f) := by
  obtain ⟨F, hF⟩ := hf
  exact summable_of_ne_finset_zero (s := F) fun k hk => spinVariation_eq_zero_of_not_mem hF hk

end Graph

section Freeze

variable {S : Type*}

/-- Keep the coordinates in `F` and replace the others by those of `ξ`. -/
noncomputable def freeze (F : Finset S) (ξ η : S → Bool) : S → Bool := by
  classical
  exact fun k => if k ∈ F then η k else ξ k

theorem freeze_apply_of_mem {F : Finset S} {k : S} (hk : k ∈ F) (ξ η : S → Bool) :
    freeze F ξ η k = η k := by
  classical
  unfold freeze; split_ifs; all_goals simp_all

theorem freeze_apply_of_not_mem {F : Finset S} {k : S} (hk : k ∉ F) (ξ η : S → Bool) :
    freeze F ξ η k = ξ k := by
  classical
  unfold freeze; split_ifs; all_goals simp_all

theorem freeze_spinFlip_of_mem {F : Finset S} {k : S} (hk : k ∈ F) (ξ η : S → Bool) :
    freeze F ξ (spinFlip k η) = spinFlip k (freeze F ξ η) := by
  classical
  funext m
  by_cases hm : m ∈ F
  · rw [freeze_apply_of_mem hm, spinFlip_apply, spinFlip_apply, freeze_apply_of_mem hm,
      freeze_apply_of_mem hk]
  · have hmk : m ≠ k := fun e => hm (e ▸ hk)
    rw [freeze_apply_of_not_mem hm, spinFlip_apply_of_ne hmk, freeze_apply_of_not_mem hm]

theorem apply_freeze_of_dependsOn {F : Finset S} {f : C(S → Bool, ℝ)}
    (hf : ∀ η ζ : S → Bool, (∀ i ∈ F, η i = ζ i) → f η = f ζ) (ξ η : S → Bool) :
    f (freeze F ξ η) = f η :=
  hf _ _ fun _ hi => freeze_apply_of_mem hi ξ η

theorem flip_agree_on {F : Finset S} {i : S} (hi : i ∈ F)
    {η ζ : S → Bool} (h : ∀ k ∈ F, η k = ζ k) :
    ∀ k ∈ F, spinFlip i η k = spinFlip i ζ k := by
  classical
  intro k hk
  simp only [spinFlip_apply]
  split_ifs
  · rw [h i hi]
  · exact h k hk

end Freeze

section FiniteSolve

variable {S : Type*}

/-- Solvability of the finite frozen-rate resolvent equation. -/
theorem exists_frozen_solution (F : Finset S) (ξ : S → Bool)
    (b : S → C(S → Bool, ℝ)) (hb : ∀ i η, 0 ≤ b i η) (r : ℝ) (hr : 0 < r)
    (h : C(S → Bool, ℝ)) (hh : ∀ η ζ : S → Bool, (∀ i ∈ F, η i = ζ i) → h η = h ζ) :
    ∃ u : C(S → Bool, ℝ), (∀ η ζ : S → Bool, (∀ i ∈ F, η i = ζ i) → u η = u ζ) ∧
      ∀ η, r * u η - ∑ i ∈ F, b i (freeze F ξ η) * (u (spinFlip i η) - u η) = h η := by
  classical
  let embed : (F → Bool) → S → Bool := fun y k => if hk : k ∈ F then y ⟨k, hk⟩ else ξ k
  let restr : (S → Bool) → F → Bool := fun η k => η k
  have hER : ∀ η, embed (restr η) = freeze F ξ η := by
    intro η; funext k
    by_cases hk : k ∈ F
    · simp [embed, restr, hk, freeze_apply_of_mem hk]
    · simp [embed, hk, freeze_apply_of_not_mem hk]
  let sw : S → (F → Bool) → (F → Bool) := fun i y => restr (spinFlip i (embed y))
  let Lf : ((F → Bool) → ℝ) → (F → Bool) → ℝ := fun U y =>
    r * U y - ∑ i ∈ F, b i (embed y) * (U (sw i y) - U y)
  let L : ((F → Bool) → ℝ) →ₗ[ℝ] ((F → Bool) → ℝ) :=
    { toFun := Lf
      map_add' := by
        intro U V; funext y
        simp only [Lf, Pi.add_apply]
        rw [show (∑ i ∈ F, b i (embed y) * (U (sw i y) + V (sw i y) - (U y + V y)))
          = (∑ i ∈ F, b i (embed y) * (U (sw i y) - U y)) +
            ∑ i ∈ F, b i (embed y) * (V (sw i y) - V y) by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
          ring]
        ring
      map_smul' := by
        intro a U; funext y
        simp only [Lf, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [show (∑ i ∈ F, b i (embed y) * (a * U (sw i y) - a * U y))
          = a * ∑ i ∈ F, b i (embed y) * (U (sw i y) - U y) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          ring]
        ring }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro U hU
    have hU' : ∀ y, Lf U y = 0 := fun y => congrFun hU y
    obtain ⟨y1, hy1⟩ := Finite.exists_max U
    obtain ⟨y2, hy2⟩ := Finite.exists_min U
    have h1 : U y1 ≤ 0 := by
      have e := hU' y1
      have : ∑ i ∈ F, b i (embed y1) * (U (sw i y1) - U y1) ≤ 0 :=
        Finset.sum_nonpos fun i _ =>
          mul_nonpos_of_nonneg_of_nonpos (hb _ _) (sub_nonpos.2 (hy1 _))
      simp only [Lf] at e
      nlinarith
    have h2 : 0 ≤ U y2 := by
      have e := hU' y2
      have : 0 ≤ ∑ i ∈ F, b i (embed y2) * (U (sw i y2) - U y2) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hb _ _) (sub_nonneg.2 (hy2 _))
      simp only [Lf] at e
      nlinarith
    funext y
    exact le_antisymm ((hy1 y).trans h1) (h2.trans (hy2 y))
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨U, hU⟩ := hsurj (fun y => h (embed y))
  have hrestr : Continuous restr := continuous_pi fun k => continuous_apply (k : S)
  refine ⟨⟨fun η => U (restr η), continuous_of_discreteTopology.comp hrestr⟩, ?_, ?_⟩
  · intro η ζ hηζ
    show U (restr η) = U (restr ζ)
    congr 1; funext k; exact hηζ k k.2
  · intro η
    have e := congrFun hU (restr η)
    change Lf U (restr η) = h (embed (restr η)) at e
    simp only [Lf, hER] at e
    rw [apply_freeze_of_dependsOn hh] at e
    rw [← e]
    simp only [ContinuousMap.coe_mk]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 2
    simp only [sw, hER]
    congr 1
    funext k
    exact (flip_agree_on hi (fun m hm => (freeze_apply_of_mem hm ξ η)) k k.2).symm

end FiniteSolve

section Estimate

variable {S : Type*}

/-- Liggett's variation estimate for the finite frozen-rate resolvent equation. -/
theorem frozen_variation_estimate (F : Finset S) (ξ : S → Bool)
    (c : S → C(S → Bool, ℝ)) (hnonneg : ∀ i η, 0 ≤ c i η)
    (r : ℝ) (hr : 0 ≤ r) (h u : C(S → Bool, ℝ))
    (hu : ∀ η, r * u η - ∑ i ∈ F, c i (freeze F ξ η) * (u (spinFlip i η) - u η) = h η)
    (k : S) (hk : k ∈ F) :
    r * spinVariation u k ≤ spinVariation h k +
      ∑ i ∈ F, spinVariation (c i) k * spinVariation u i := by
  classical
  set v : S → ℝ := fun m => spinVariation u m with hv
  let D : (S → Bool) → ℝ := fun η => u (spinFlip k η) - u η
  have hDc : Continuous D := (u.continuous.comp (continuous_spinFlip k)).sub u.continuous
  obtain ⟨η, -, hη⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hDc.continuousOn
  have hmax : ∀ ζ, D ζ ≤ D η := fun ζ => hη (Set.mem_univ ζ)
  have hvk : v k ≤ D η := by
    refine (spinVariation_le_iff u k _).2 fun ζ => abs_le.2 ⟨?_, hmax ζ⟩
    have := hmax (spinFlip k ζ)
    simp only [D, spinFlip_spinFlip] at this
    linarith
  have hv0 : ∀ m, 0 ≤ v m := fun m => spinVariation_nonneg u m
  set η' := spinFlip k η with hη'
  have hfr : freeze F ξ η' = spinFlip k (freeze F ξ η) := freeze_spinFlip_of_mem hk ξ η
  have hterm : ∀ i ∈ F,
      c i (freeze F ξ η') * (u (spinFlip i η') - u η') -
        c i (freeze F ξ η) * (u (spinFlip i η) - u η) ≤
      spinVariation (c i) k * v i := by
    intro i _
    set b' := c i (freeze F ξ η')
    set b := c i (freeze F ξ η)
    have hb : 0 ≤ b := hnonneg _ _
    have hdiff : |b' - b| ≤ spinVariation (c i) k := by
      simp only [b', b, hfr]; exact abs_sub_le_spinVariation _ _ _
    have hsplit : b' * (u (spinFlip i η') - u η') - b * (u (spinFlip i η) - u η)
        = b * (u (spinFlip i η') - u (spinFlip i η) - D η) +
          (b' - b) * (u (spinFlip i η') - u η') := by
      simp only [D, hη']; ring
    by_cases hki : i = k
    · subst hki
      have hfirst : b * (u (spinFlip i η') - u (spinFlip i η) - D η) ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos hb
        simp only [hη', spinFlip_spinFlip, D]
        have := (hv0 i).trans hvk
        simp only [D] at this
        linarith
      have hsecond : (b' - b) * (u (spinFlip i η') - u η') ≤ spinVariation (c i) i * v i := by
        calc (b' - b) * (u (spinFlip i η') - u η')
            ≤ |(b' - b) * (u (spinFlip i η') - u η')| := le_abs_self _
          _ = |b' - b| * |u (spinFlip i η') - u η'| := abs_mul _ _
          _ ≤ _ := mul_le_mul hdiff (abs_sub_le_spinVariation u i η') (abs_nonneg _)
              (spinVariation_nonneg _ _)
      rw [hsplit]; linarith
    · have hfirst : b * (u (spinFlip i η') - u (spinFlip i η) - D η) ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos hb
        have := hmax (spinFlip i η)
        simp only [D] at this
        rw [hη', spinFlip_comm i k η]
        linarith
      have hsecond : (b' - b) * (u (spinFlip i η') - u η') ≤ spinVariation (c i) k * v i := by
        calc (b' - b) * (u (spinFlip i η') - u η')
            ≤ |(b' - b) * (u (spinFlip i η') - u η')| := le_abs_self _
          _ = |b' - b| * |u (spinFlip i η') - u η'| := abs_mul _ _
          _ ≤ _ := mul_le_mul hdiff (abs_sub_le_spinVariation u i η') (abs_nonneg _)
              (spinVariation_nonneg _ _)
      rw [hsplit]; linarith
  have hsum := Finset.sum_le_sum fun i hi => hterm i hi
  have heq : r * D η = (h η' - h η) +
      ∑ i ∈ F, (c i (freeze F ξ η') * (u (spinFlip i η') - u η') -
        c i (freeze F ξ η) * (u (spinFlip i η) - u η)) := by
    have e1 := hu η'
    have e2 := hu η
    simp only [Finset.sum_sub_distrib]
    simp only [D, hη'] at *
    linarith
  have hh : h η' - h η ≤ spinVariation h k :=
    (le_abs_self _).trans (abs_sub_le_spinVariation h k η)
  calc r * v k ≤ r * D η := mul_le_mul_of_nonneg_left hvk hr
    _ ≤ _ := by rw [heq]; linarith

end Estimate

section Domination

variable {S : Type*}

/-- Iterates `Γ^m a` of a nonnegative infinite matrix acting on a nonnegative vector. -/
noncomputable def matIter (Γ : S → S → ℝ≥0∞) (a : S → ℝ≥0∞) : ℕ → S → ℝ≥0∞
  | 0 => a
  | m + 1 => fun k => ∑' l, Γ k l * matIter Γ a m l

theorem tsum_matIter_succ_le (Γ : S → S → ℝ≥0∞) (C : ℝ≥0∞) (hcol : ∀ l, ∑' k, Γ k l ≤ C)
    (x : S → ℝ≥0∞) (m : ℕ) :
    ∑' k, matIter Γ x (m + 1) k ≤ C * ∑' k, matIter Γ x m k := by
  simp only [matIter]
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun l => ?_
  rw [ENNReal.tsum_mul_right]
  gcongr
  exact hcol l

theorem tsum_matIter_le (Γ : S → S → ℝ≥0∞) (C : ℝ≥0∞) (hcol : ∀ l, ∑' k, Γ k l ≤ C)
    (x : S → ℝ≥0∞) (m : ℕ) :
    ∑' k, matIter Γ x m k ≤ C ^ m * ∑' k, x k := by
  induction m with
  | zero => simp [matIter]
  | succ m ih =>
    calc ∑' k, matIter Γ x (m + 1) k ≤ C * ∑' k, matIter Γ x m k :=
          tsum_matIter_succ_le Γ C hcol x m
      _ ≤ C * (C ^ m * ∑' k, x k) := by gcongr
      _ = C ^ (m + 1) * ∑' k, x k := by rw [pow_succ]; ring

theorem le_partial_add_tail (Γ : S → S → ℝ≥0∞) (ρ : ℝ≥0∞) (a v : S → ℝ≥0∞)
    (hv : ∀ k, v k ≤ ρ * (a k + ∑' l, Γ k l * v l)) (N : ℕ) :
    ∀ k, v k ≤ (∑ m ∈ Finset.range N, ρ ^ (m + 1) * matIter Γ a m k) +
      ρ ^ N * matIter Γ v N k := by
  induction N with
  | zero => intro k; simp [matIter]
  | succ N ih =>
    intro k
    calc v k ≤ ρ * (a k + ∑' l, Γ k l * v l) := hv k
      _ ≤ ρ * (a k + ∑' l, Γ k l * ((∑ m ∈ Finset.range N, ρ ^ (m + 1) * matIter Γ a m l) +
            ρ ^ N * matIter Γ v N l)) := by
          gcongr with l; exact ih l
      _ = (∑ m ∈ Finset.range (N + 1), ρ ^ (m + 1) * matIter Γ a m k) +
            ρ ^ (N + 1) * matIter Γ v (N + 1) k := by
          simp only [mul_add, ENNReal.tsum_add, Finset.mul_sum]
          rw [Finset.sum_range_succ', Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          have e1 : ∀ i, ∑' l, Γ k l * (ρ ^ (i + 1) * matIter Γ a i l) =
              ρ ^ (i + 1) * matIter Γ a (i + 1) k := by
            intro i
            simp only [matIter]
            rw [← ENNReal.tsum_mul_left]
            congr 1; funext l; ring
          have e2 : ∑' l, Γ k l * (ρ ^ N * matIter Γ v N l) =
              ρ ^ N * matIter Γ v (N + 1) k := by
            simp only [matIter]
            rw [← ENNReal.tsum_mul_left]
            congr 1; funext l; ring
          rw [e2, Finset.mul_sum]
          simp only [e1]
          have h0 : matIter Γ a 0 k = a k := rfl
          rw [h0]
          have : ∀ i ∈ Finset.range N, ρ * (ρ ^ (i + 1) * matIter Γ a (i + 1) k) =
              ρ ^ (i + 1 + 1) * matIter Γ a (i + 1) k := by
            intro i _; ring
          rw [Finset.sum_congr rfl this]
          ring

/-- Uniform domination of finitely supported subsolutions of `r v ≤ a + Γ v` by a fixed
summable sequence, when the column sums of `Γ` are at most `C < r`. -/
theorem exists_dominating_sequence (Γ : S → S → ℝ) (hΓ : ∀ k l, 0 ≤ Γ k l) (C r : ℝ)
    (hC : 0 ≤ C) (hr : C < r)
    (hcol : ∀ l, Summable (fun k => Γ k l) ∧ ∑' k, Γ k l ≤ C)
    (a : S → ℝ) (ha : ∀ k, 0 ≤ a k) (has : Summable a) :
    ∃ w : S → ℝ, (∀ k, 0 ≤ w k) ∧ Summable w ∧
      ∀ (v : S → ℝ) (F : Finset S), (∀ k, 0 ≤ v k) → (∀ k ∉ F, v k = 0) →
        (∀ k ∈ F, r * v k ≤ a k + ∑ l ∈ F, Γ k l * v l) → ∀ k, v k ≤ w k := by
  classical
  have hr0 : 0 < r := hC.trans_lt hr
  set Γ' : S → S → ℝ≥0∞ := fun k l => ENNReal.ofReal (Γ k l)
  set a' : S → ℝ≥0∞ := fun k => ENNReal.ofReal (a k)
  set ρ : ℝ≥0∞ := ENNReal.ofReal r⁻¹
  set C' : ℝ≥0∞ := ENNReal.ofReal C
  have hcol' : ∀ l, ∑' k, Γ' k l ≤ C' := by
    intro l
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => hΓ k l) (hcol l).1]
    exact ENNReal.ofReal_le_ofReal (hcol l).2
  have hq : C' * ρ < 1 := by
    rw [← ENNReal.ofReal_mul hC, ENNReal.ofReal_lt_one]
    rw [← div_eq_mul_inv, div_lt_one hr0]; exact hr
  have hA : ∑' k, a' k ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg ha has]; exact ENNReal.ofReal_ne_top
  set w' : S → ℝ≥0∞ := fun k => ∑' m, ρ ^ (m + 1) * matIter Γ' a' m k
  have hW : ∑' k, w' k ≠ ∞ := by
    have : ∑' k, w' k ≤ ρ * (∑' k, a' k) * (1 - C' * ρ)⁻¹ := by
      simp only [w']
      rw [ENNReal.tsum_comm]
      calc ∑' m, ∑' k, ρ ^ (m + 1) * matIter Γ' a' m k
          = ∑' m, ρ ^ (m + 1) * ∑' k, matIter Γ' a' m k := by
            congr 1; funext m; rw [ENNReal.tsum_mul_left]
        _ ≤ ∑' m, ρ ^ (m + 1) * (C' ^ m * ∑' k, a' k) := by
            gcongr with m; exact tsum_matIter_le Γ' C' hcol' a' m
        _ = ∑' m, ρ * (∑' k, a' k) * (C' * ρ) ^ m := by
            congr 1; funext m; rw [mul_pow, pow_succ]; ring
        _ = ρ * (∑' k, a' k) * (1 - C' * ρ)⁻¹ := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ne_top_of_le_ne_top ?_ this
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA) ?_
    exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq).ne'
  have hw'fin : ∀ k, w' k ≠ ∞ := fun k => ne_top_of_le_ne_top hW (ENNReal.le_tsum k)
  refine ⟨fun k => (w' k).toReal, fun k => ENNReal.toReal_nonneg,
    ENNReal.summable_toReal hW, ?_⟩
  intro v F hv0 hvF hvest k
  set v' : S → ℝ≥0∞ := fun k => ENNReal.ofReal (v k)
  have hV : ∑' k, v' k ≠ ∞ := by
    rw [tsum_eq_sum (s := F) (fun k hk => by simp [v', hvF k hk])]
    exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top
  have hv' : ∀ k, v' k ≤ ρ * (a' k + ∑' l, Γ' k l * v' l) := by
    intro k
    by_cases hk : k ∈ F
    · have h1 : v k ≤ r⁻¹ * (a k + ∑ l ∈ F, Γ k l * v l) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hr0, mul_comm]; exact hvest k hk
      calc v' k ≤ ENNReal.ofReal (r⁻¹ * (a k + ∑ l ∈ F, Γ k l * v l)) :=
            ENNReal.ofReal_le_ofReal h1
        _ = ρ * (a' k + ∑ l ∈ F, Γ' k l * v' l) := by
            rw [ENNReal.ofReal_mul (inv_nonneg.2 hr0.le),
              ENNReal.ofReal_add (ha k)
                (Finset.sum_nonneg fun l _ => mul_nonneg (hΓ k l) (hv0 l)),
              ENNReal.ofReal_sum_of_nonneg (fun l _ => mul_nonneg (hΓ k l) (hv0 l))]
            simp only [ENNReal.ofReal_mul (hΓ _ _), Γ', v', a', ρ]
        _ ≤ ρ * (a' k + ∑' l, Γ' k l * v' l) := by
            gcongr; exact ENNReal.sum_le_tsum F
    · simp [v', hvF k hk]
  have hbound : ∀ N : ℕ, v' k ≤ w' k + (C' * ρ) ^ N * ∑' k, v' k := by
    intro N
    refine (le_partial_add_tail Γ' ρ a' v' hv' N k).trans (add_le_add ?_ ?_)
    · exact ENNReal.sum_le_tsum _
    · calc ρ ^ N * matIter Γ' v' N k ≤ ρ ^ N * (C' ^ N * ∑' k, v' k) := by
            gcongr
            exact (ENNReal.le_tsum k).trans (tsum_matIter_le Γ' C' hcol' v' N)
        _ = (C' * ρ) ^ N * ∑' k, v' k := by rw [mul_pow]; ring
  have htend : Tendsto (fun N : ℕ => w' k + (C' * ρ) ^ N * ∑' k, v' k) atTop (𝓝 (w' k)) := by
    have := (ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
      (Or.inr hV))
    simpa using (tendsto_const_nhds (x := w' k)).add this
  have hle : v' k ≤ w' k := ge_of_tendsto' htend hbound
  calc v k = (v' k).toReal := (ENNReal.toReal_ofReal (hv0 k)).symm
    _ ≤ (w' k).toReal := ENNReal.toReal_mono (hw'fin k) hle

end Domination

section Assembly

variable {S : Type*}

/-- Uniform approximation: a continuous function almost depends on finitely many
coordinates. -/
theorem exists_finset_abs_sub_lt (g : C(S → Bool, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ F0 : Finset S, ∀ η ζ : S → Bool, (∀ i ∈ F0, η i = ζ i) → |g η - g ζ| < ε := by
  obtain ⟨h, hh, hgh⟩ := Metric.dense_iff.1 (dense_isCylinder (S := S)) g (ε / 2) (by linarith)
  obtain ⟨F0, hF0⟩ := hgh
  refine ⟨F0, fun η ζ hηζ => ?_⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hh
  have h1 : |g η - h η| < ε / 2 := by
    have := (g - h).norm_coe_le_norm η
    rw [Real.norm_eq_abs] at this
    simp only [ContinuousMap.sub_apply] at this
    linarith [norm_sub_rev g h]
  have h2 : |g ζ - h ζ| < ε / 2 := by
    have := (g - h).norm_coe_le_norm ζ
    rw [Real.norm_eq_abs] at this
    simp only [ContinuousMap.sub_apply] at this
    linarith [norm_sub_rev g h]
  rw [show g η - g ζ = (g η - h η) - (g ζ - h ζ) by rw [hF0 η ζ hηζ]; ring]
  calc |(g η - h η) - (g ζ - h ζ)| ≤ |g η - h η| + |g ζ - h ζ| := abs_sub _ _
    _ < ε := by linarith

/-- The defect created by freezing the coordinates outside `F`. -/
noncomputable def freezeDefect (F : Finset S) (ξ : S → Bool) (g : C(S → Bool, ℝ)) : ℝ :=
  sSup (Set.range fun η : S → Bool => |g (freeze F ξ η) - g η|)

theorem abs_sub_le_freezeDefect (F : Finset S) (ξ : S → Bool) (g : C(S → Bool, ℝ))
    (η : S → Bool) : |g (freeze F ξ η) - g η| ≤ freezeDefect F ξ g :=
  le_csSup ⟨2 * ‖g‖, by rintro _ ⟨η, rfl⟩; exact abs_sub_le_two_norm g _ _⟩ ⟨η, rfl⟩

theorem freezeDefect_nonneg (F : Finset S) (ξ : S → Bool) (g : C(S → Bool, ℝ)) :
    0 ≤ freezeDefect F ξ g :=
  (abs_nonneg _).trans (abs_sub_le_freezeDefect F ξ g ξ)

theorem freezeDefect_le (F : Finset S) (ξ : S → Bool) (g : C(S → Bool, ℝ)) (b : ℝ)
    (hg0 : ∀ η, 0 ≤ g η) (hgb : ∀ η, g η ≤ b) : freezeDefect F ξ g ≤ b := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨η, rfl⟩
  have h1 := hg0 η; have h2 := hgb η; have h3 := hg0 (freeze F ξ η)
  have h4 := hgb (freeze F ξ η)
  rw [abs_le]; constructor <;> linarith

theorem tendsto_freezeDefect (ξ : S → Bool) (g : C(S → Bool, ℝ)) :
    Tendsto (fun F : Finset S => freezeDefect F ξ g) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨F0, hF0⟩ := exists_finset_abs_sub_lt g (half_pos hε)
  filter_upwards [eventually_ge_atTop F0] with F hF
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (freezeDefect_nonneg F ξ g)]
  refine lt_of_le_of_lt (csSup_le (Set.range_nonempty _) ?_) (half_lt_self hε)
  rintro _ ⟨η, rfl⟩
  exact (hF0 _ _ fun i hi => freeze_apply_of_mem (hF hi) ξ η).le

/-- The range condition for the spin-flip operator on cylinder functions. -/
theorem spin_flip_range_dense_aux
    (c : S → C(S → Bool, ℝ))
    (hnonneg : ∀ i η, 0 ≤ c i η)
    (hrates : ∃ M : ℝ, ∀ i, ‖c i‖ ≤ M)
    (hinfluence : ∃ M : ℝ, ∀ i,
      Summable (spinVariation (c i)) ∧ (∑' j, spinVariation (c i) j) ≤ M) :
    ∃ r : ℝ, 0 < r ∧
      Dense ((fun fg : C(S → Bool, ℝ) × C(S → Bool, ℝ) => r • fg.1 - fg.2) ''
        {fg : C(S → Bool, ℝ) × C(S → Bool, ℝ) |
          fg ∈ spinFlipGraph c ∧ ∃ F : Finset S, ∀ η ξ : S → Bool,
            (∀ i ∈ F, η i = ξ i) → fg.1 η = fg.1 ξ}) := by
  classical
  obtain ⟨M, hM⟩ := hrates
  obtain ⟨K, hK⟩ := hinfluence
  set M0 := max M 0
  set K0 := max K 0
  have hM' : ∀ i, ‖c i‖ ≤ M0 := fun i => (hM i).trans (le_max_left _ _)
  have hcM : ∀ i η, c i η ≤ M0 := fun i η => by
    have := (c i).norm_coe_le_norm η
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (hM' i))
  have hK0 : 0 ≤ K0 := le_max_right _ _
  set r := K0 + 1 with hrdef
  have hr : 0 < r := by linarith
  refine ⟨r, hr, ?_⟩
  rw [Metric.dense_iff]
  intro g ε hε
  obtain ⟨h, hball, Fh, hFh⟩ :=
    Metric.dense_iff.1 (dense_isCylinder (S := S)) g (ε / 2) (half_pos hε)
  set a : S → ℝ := fun k => spinVariation h k
  have ha0 : ∀ k, 0 ≤ a k := fun k => spinVariation_nonneg h k
  have has : Summable a := summable_of_ne_finset_zero (s := Fh)
    fun k hk => spinVariation_eq_zero_of_not_mem hFh hk
  -- the influence matrix Γ k l = var_k (c l)
  set Γ : S → S → ℝ := fun k l => spinVariation (c l) k
  have hΓ0 : ∀ k l, 0 ≤ Γ k l := fun k l => spinVariation_nonneg _ _
  have hcol : ∀ l, Summable (fun k => Γ k l) ∧ ∑' k, Γ k l ≤ K0 :=
    fun l => ⟨(hK l).1, (hK l).2.trans (le_max_left _ _)⟩
  obtain ⟨w, hw0, hws, hdomw⟩ := exists_dominating_sequence Γ hΓ0 K0 r hK0 (by linarith)
    hcol a ha0 has
  set ξ : S → Bool := fun _ => false
  set B : Finset S → S → ℝ := fun F i => freezeDefect F ξ (c i) * w i with hBdef
  have hB0 : ∀ F i, 0 ≤ B F i := fun F i => mul_nonneg (freezeDefect_nonneg _ _ _) (hw0 _)
  have hBle : ∀ F i, B F i ≤ M0 * w i := fun F i =>
    mul_le_mul_of_nonneg_right (freezeDefect_le F ξ (c i) M0 (hnonneg i) (hcM i)) (hw0 i)
  have hbound_sum : Summable (fun i => M0 * w i) := hws.mul_left M0
  have hBsum : ∀ F, Summable (B F) := fun F =>
    Summable.of_nonneg_of_le (hB0 F) (hBle F) hbound_sum
  have htend : Tendsto (fun F => ∑' i, B F i) atTop (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := B) (g := fun _ => (0 : ℝ))
      hbound_sum (fun i => ?_) (Eventually.of_forall fun F i => by
        rw [Real.norm_of_nonneg (hB0 F i)]; exact hBle F i)
    · simpa using this
    · have := (tendsto_freezeDefect ξ (c i)).mul_const (w i)
      simpa [B] using this
  obtain ⟨F, hFsmall, hFh_le⟩ :=
    ((htend.eventually (gt_mem_nhds (half_pos hε))).and (eventually_ge_atTop Fh)).exists
  have hhF : ∀ η ζ : S → Bool, (∀ i ∈ F, η i = ζ i) → h η = h ζ :=
    fun η ζ hηζ => hFh η ζ fun i hi => hηζ i (hFh_le hi)
  obtain ⟨u, huF, hu⟩ := exists_frozen_solution F ξ c hnonneg r hr h hhF
  set v : S → ℝ := fun k => spinVariation u k
  have hv0 : ∀ k, 0 ≤ v k := fun k => spinVariation_nonneg u k
  have hvF : ∀ k ∉ F, v k = 0 := fun k hk => spinVariation_eq_zero_of_not_mem huF hk
  have hest : ∀ k ∈ F, r * v k ≤ a k + ∑ l ∈ F, Γ k l * v l := fun k hk =>
    frozen_variation_estimate F ξ c hnonneg r hr.le h u hu k hk
  have hvw : ∀ k, v k ≤ w k := hdomw v F hv0 hvF hest
  obtain ⟨gu, hgu⟩ := exists_mem_spinFlipGraph c hnonneg M0 hM' u
    (summable_of_isCylinder u ⟨F, huF⟩)
  refine ⟨r • u - gu, ?_, (u, gu), ⟨hgu, F, huF⟩, rfl⟩
  have herr : ‖r • u - gu - h‖ ≤ ∑' i, B F i := by
    refine (ContinuousMap.norm_le _ (tsum_nonneg (hB0 F))).2 fun η => ?_
    set Δ : S → ℝ := fun i => u (spinFlip i η) - u η
    have hΔ : ∀ i, |Δ i| ≤ w i := fun i =>
      (abs_sub_le_spinVariation u i η).trans (hvw i)
    set D : S → ℝ := fun i =>
      (if i ∈ F then c i (freeze F ξ η) * Δ i else 0) - c i η * Δ i
    have hT : Summable (fun i => c i η * Δ i) :=
      flip_series_summable c hnonneg M0 hM' u hgu.1 η
    have hfin : Summable (fun i => if i ∈ F then c i (freeze F ξ η) * Δ i else 0) :=
      summable_of_ne_finset_zero (s := F) fun i hi => by rw [if_neg hi]
    have hval : (r • u - gu - h) η = ∑' i, D i := by
      have e1 := hu η
      have e2 := hgu.2 η
      have e3 : ∑' i, (if i ∈ F then c i (freeze F ξ η) * Δ i else 0) =
          ∑ i ∈ F, c i (freeze F ξ η) * (u (spinFlip i η) - u η) := by
        rw [tsum_eq_sum (s := F) (fun i hi => by rw [if_neg hi])]
        exact Finset.sum_congr rfl fun i hi => by rw [if_pos hi]
      simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
      rw [hfin.tsum_sub hT]
      simp only [Δ] at e3 ⊢
      rw [e3, ← e2]
      linarith
    rw [hval]
    refine tsum_of_norm_bounded (hBsum F).hasSum fun i => ?_
    rw [Real.norm_eq_abs]
    by_cases hin : i ∈ F
    · have hD : D i = (c i (freeze F ξ η) - c i η) * Δ i := by
        simp only [D, if_pos hin]; ring
      rw [hD, abs_mul]
      exact mul_le_mul (abs_sub_le_freezeDefect F ξ _ η) (hΔ i) (abs_nonneg _)
        (freezeDefect_nonneg _ _ _)
    · have hD : D i = 0 := by
        simp only [D, if_neg hin, Δ, flip_sub_eq_zero_of_not_mem huF hin η]; ring
      rw [hD, abs_zero]; exact hB0 F i
  rw [Metric.mem_ball, dist_eq_norm] at hball ⊢
  calc ‖r • u - gu - g‖ = ‖(r • u - gu - h) + (h - g)‖ := by congr 1; abel
    _ ≤ ‖r • u - gu - h‖ + ‖h - g‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (herr.trans hFsmall.le) hball
    _ = ε := add_halves ε

end Assembly

end EthierKurtz.SpinFlipRangeProof

open EthierKurtz EthierKurtz.SpinFlipRangeProof

theorem solution (S : Type*) [Countable S]
    (c : S → C(S → Bool, ℝ))
    (hnonneg : ∀ i η, 0 ≤ c i η)
    (hrates : ∃ M : ℝ, ∀ i, ‖c i‖ ≤ M)
    (hinfluence : ∃ M : ℝ, ∀ i,
      Summable (spinVariation (c i)) ∧ (∑' j, spinVariation (c i) j) ≤ M) :
    ∃ r : ℝ, 0 < r ∧
      Dense ((fun fg : C(S → Bool, ℝ) × C(S → Bool, ℝ) => r • fg.1 - fg.2) ''
        {fg : C(S → Bool, ℝ) × C(S → Bool, ℝ) |
          fg ∈ spinFlipGraph c ∧ ∃ F : Finset S, ∀ η ξ : S → Bool,
            (∀ i ∈ F, η i = ξ i) → fg.1 η = fg.1 ξ}) :=
  spin_flip_range_dense_aux c hnonneg hrates hinfluence
