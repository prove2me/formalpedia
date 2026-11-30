-- Prove2me | solution 1 for ScenarioApproach.EmpiricalCosts.uniform_kthLargest_joint_cdf
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T06:50:47.470667+00:00
-- url     : https://prove2.me/submissions/d75b9999-8459-4419-abc0-f10a41a5210d

import Mathlib
import Definitions.hex_2a.hex_26.Def_ScenarioApproach_EmpiricalCosts_empiricalCost
import Definitions.hex_ee.hex_8a.Def_ScenarioApproach_EmpiricalCosts_orderedDirichletCDF

namespace ScenarioApproach.EmpiricalCosts

open MeasureTheory Set

/-- product of uniform laws on `[0,1]` -/
noncomputable abbrev uI (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Icc 0 1)

lemma uI_eq (n : ℕ) : uI n = (volume : Measure (Fin n → ℝ)).restrict (univ.pi fun _ => Icc 0 1) := by
  rw [volume_pi, Measure.restrict_pi_pi]

lemma volume_hyperplane {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (volume : Measure (Fin n → ℝ)) {w | w i = w j} = 0 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j
  have hs : {w : Fin n → ℝ | w i = w j} = (LinearMap.ker L : Set (Fin n → ℝ)) := by
    ext w; simp [L, sub_eq_zero]
  rw [hs]
  apply Measure.addHaar_submodule
  intro h
  have : (Pi.single i 1 : Fin n → ℝ) ∈ LinearMap.ker L := by rw [h]; trivial
  simp [L, hij.symm] at this

lemma uI_hyperplane {n : ℕ} {i j : Fin n} (hij : i ≠ j) : uI n {w | w i = w j} = 0 := by
  rw [uI_eq]
  exact Measure.restrict_le_self.absolutelyContinuous (volume_hyperplane hij)

lemma uI_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun w : Fin n → ℝ => w ∘ σ) (uI n) (uI n) := by
  have := measurePreserving_arrowCongr' (fun _ : Fin n => (volume : Measure ℝ).restrict (Icc 0 1))
    (fun _ => (volume : Measure ℝ).restrict (Icc 0 1)) σ.symm (MeasurableEquiv.refl ℝ)
    (fun _ => MeasurePreserving.id _)
  convert this using 1
  funext w
  ext i
  simp [MeasurableEquiv.arrowCongr', Equiv.arrowCongr']

lemma measurableSet_strictMono (n : ℕ) : MeasurableSet {x : Fin n → ℝ | StrictMono x} := by
  simp only [StrictMono, ofPred_forall]
  exact .iInter fun i => .iInter fun j => .iInter fun _ =>
    measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

lemma uI_not_injective (n : ℕ) : uI n {w : Fin n → ℝ | Function.Injective w}ᶜ = 0 := by
  have hsub : {w : Fin n → ℝ | Function.Injective w}ᶜ ⊆
      ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j), {w | w i = w j} := by
    intro w hw
    simp only [mem_compl_iff, mem_ofPred_eq, Function.Injective, not_forall] at hw
    obtain ⟨i, j, h, hne⟩ := hw
    simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨i, j, hne, h⟩
  refine measure_mono_null hsub ?_
  simp only [measure_iUnion_null_iff]
  intro i j hij
  exact uI_hyperplane hij

/-- symmetrization: a permutation invariant set has `n!` times the measure of its
strictly increasing part. -/
lemma uI_symm {n : ℕ} (P : Set (Fin n → ℝ)) (hP : ∀ (σ : Equiv.Perm (Fin n)) w, w ∘ σ ∈ P ↔ w ∈ P)
    (hPm : MeasurableSet (P ∩ {x | StrictMono x})) :
    uI n P = (n.factorial : ENNReal) * uI n (P ∩ {x | StrictMono x}) := by
  set Q := P ∩ {x : Fin n → ℝ | StrictMono x}
  rw [← measure_inter_conull (t := {w : Fin n → ℝ | Function.Injective w}) (uI_not_injective n)]
  have hU : P ∩ {w : Fin n → ℝ | Function.Injective w} =
      ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), (fun w => w ∘ σ) ⁻¹' Q := by
    ext w
    simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_univ, iUnion_true, mem_iUnion,
      mem_preimage, Q]
    constructor
    · rintro ⟨hw, hinj⟩
      refine ⟨Tuple.sort w, (hP _ _).2 hw, ?_⟩
      exact (Tuple.monotone_sort w).strictMono_of_injective (hinj.comp (Equiv.injective _))
    · rintro ⟨σ, hw, hsm⟩
      refine ⟨(hP σ w).1 hw, ?_⟩
      have : w = (w ∘ σ) ∘ σ.symm := by ext i; simp
      rw [this]
      exact hsm.injective.comp σ.symm.injective
  rw [hU, measure_biUnion_finset]
  · have : ∀ σ : Equiv.Perm (Fin n), uI n ((fun w => w ∘ σ) ⁻¹' Q) = uI n Q :=
      fun σ => (uI_perm σ).measure_preimage hPm.nullMeasurableSet
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  · intro σ _ τ _ hστ
    refine Set.disjoint_left.2 fun w h1 h2 => hστ ?_
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, Q] at h1 h2
    have := Tuple.unique_monotone h1.2.monotone h2.2.monotone
    have hinj : Function.Injective w := by
      have : w = (w ∘ σ) ∘ σ.symm := by ext i; simp
      rw [this]
      exact h1.2.injective.comp σ.symm.injective
    ext i
    exact congrArg Fin.val (hinj (congrFun this i))
  · intro σ _
    exact hPm.preimage (measurable_pi_lambda _ fun i => measurable_pi_apply (σ i))

lemma uI_ordered_below {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    uI n ({x : Fin n → ℝ | ∀ i, x i < t} ∩ {x | StrictMono x}) =
      ENNReal.ofReal (t ^ n / n.factorial) := by
  have hm : MeasurableSet ({x : Fin n → ℝ | ∀ i, x i < t} ∩ {x | StrictMono x}) := by
    refine MeasurableSet.inter ?_ (measurableSet_strictMono n)
    simp only [ofPred_forall]
    exact .iInter fun i => measurableSet_lt (measurable_pi_apply i) measurable_const
  have h := uI_symm {x : Fin n → ℝ | ∀ i, x i < t} (fun σ w => by
    simp only [mem_ofPred_eq, Function.comp_apply]
    exact ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩) hm
  have hP : uI n {x : Fin n → ℝ | ∀ i, x i < t} = ENNReal.ofReal (t ^ n) := by
    have : {x : Fin n → ℝ | ∀ i, x i < t} = univ.pi fun _ => Iio t := by ext; simp
    rw [this, Measure.pi_pi]
    have h2 : Iio t ∩ Icc (0:ℝ) 1 = Ico 0 t := by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]; constructor <;> intro h <;>
        refine ⟨?_, ?_⟩ <;> try linarith [h.1, h.2]
      exact ⟨h.1, by linarith [h.2]⟩
    simp only [Measure.restrict_apply measurableSet_Iio, h2, Real.volume_Ico, sub_zero,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow ht0]
  rw [hP] at h
  have hf : (n.factorial : ENNReal) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hf' : (n.factorial : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.factorial_pos n), h, ENNReal.ofReal_natCast,
    mul_comm, ENNReal.mul_div_cancel_right hf hf']

lemma kthLargest_comp_perm' {m : ℕ} (c : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (k : ℕ) :
    kthLargest (c ∘ σ) k = kthLargest c k := by
  unfold kthLargest
  split_ifs with h
  · exact congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := c) (σ := σ)) _
  · rfl

lemma one_sub_kthLargest_one_sub {m : ℕ} (w : Fin m → ℝ) (hw : StrictMono w) {k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    1 - kthLargest (fun i => 1 - w i) k = w ⟨k - 1, by omega⟩ := by
  set f : Fin m → ℝ := fun i => 1 - w i
  have hmono : Monotone (f ∘ Fin.revPerm) := by
    intro a b hab
    simp only [Function.comp_apply, Fin.revPerm_apply, f]
    have : Fin.rev b ≤ Fin.rev a := Fin.rev_le_rev.2 hab
    linarith [hw.monotone this]
  have hs := (Tuple.comp_sort_eq_comp_iff_monotone (f := f) (σ := Fin.revPerm)).2 hmono
  unfold kthLargest
  rw [dif_pos ⟨hk1, hkm⟩]
  have := congrFun hs ⟨m - k, by omega⟩
  simp only [Function.comp_apply] at this
  rw [← this]
  simp only [Fin.revPerm_apply, f, sub_sub_cancel]
  congr 1
  ext
  simp only [Fin.val_rev]
  omega

/-- splitting `Fin (n + M)` coordinates into a lower block and an upper block -/
noncomputable def splitE (n M : ℕ) : (Fin n → ℝ) × (Fin M → ℝ) ≃ᵐ (Fin (n + M) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin M => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv)

lemma splitE_mp (n M : ℕ) : MeasurePreserving (splitE n M) ((uI n).prod (uI M)) (uI (n + M)) :=
  (measurePreserving_piCongrLeft (fun _ : Fin (n + M) => (volume : Measure ℝ).restrict (Icc 0 1))
    finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin M =>
      (volume : Measure ℝ).restrict (Icc 0 1)))

lemma splitE_castAdd {n M : ℕ} (x : Fin n → ℝ) (α : Fin M → ℝ) (i : Fin n) :
    splitE n M (x, α) (Fin.castAdd M i) = x i := by
  have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) finSumFinEquiv
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin M => ℝ)).symm (x, α)) (Sum.inl i)
  simp only [splitE, MeasurableEquiv.trans_apply]
  exact this.trans rfl

lemma splitE_natAdd {n M : ℕ} (x : Fin n → ℝ) (α : Fin M → ℝ) (j : Fin M) :
    splitE n M (x, α) (Fin.natAdd n j) = α j := by
  have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) finSumFinEquiv
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin M => ℝ)).symm (x, α)) (Sum.inr j)
  simp only [splitE, MeasurableEquiv.trans_apply]
  exact this.trans rfl

lemma strictMono_splitE {n M : ℕ} (hM : 0 < M) (x : Fin n → ℝ) (α : Fin M → ℝ) :
    StrictMono (splitE n M (x, α)) ↔
      StrictMono x ∧ StrictMono α ∧ ∀ i, x i < α ⟨0, hM⟩ := by
  constructor
  · intro h
    refine ⟨fun i i' hii => ?_, fun j j' hjj => ?_, fun i => ?_⟩
    · have := h (show Fin.castAdd M i < Fin.castAdd M i' from hii)
      rwa [splitE_castAdd, splitE_castAdd] at this
    · have := h (show Fin.natAdd n j < Fin.natAdd n j' by
        rw [Fin.lt_def] at hjj ⊢; simp; omega)
      rwa [splitE_natAdd, splitE_natAdd] at this
    · have := h (show Fin.castAdd M i < Fin.natAdd n ⟨0, hM⟩ by
        rw [Fin.lt_def]; simp)
      rwa [splitE_castAdd, splitE_natAdd] at this
  · rintro ⟨hx, hα, hxα⟩ a b hab
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left i' =>
        rw [splitE_castAdd, splitE_castAdd]
        exact hx (show i < i' from hab)
      | right j' =>
        rw [splitE_castAdd, splitE_natAdd]
        exact (hxα i).trans_le (hα.monotone (by rw [Fin.le_def]; simp))
    | right j =>
      induction b using Fin.addCases with
      | left i' =>
        exfalso
        rw [Fin.lt_def] at hab
        simp at hab
        omega
      | right j' =>
        rw [splitE_natAdd, splitE_natAdd]
        refine hα ?_
        rw [Fin.lt_def] at hab ⊢
        simp at hab
        omega

lemma uI_split {n M : ℕ} (hM : 0 < M) (ε' : Fin M → ℝ) :
    uI (n + M) {v | StrictMono v ∧ ∀ j, v (Fin.natAdd n j) ≤ ε' j} =
      ∫⁻ α in univ.pi (fun _ : Fin M => Icc (0:ℝ) 1),
        {α : Fin M → ℝ | StrictMono α ∧ ∀ j, α j ≤ ε' j}.indicator
          (fun α => ENNReal.ofReal ((α ⟨0, hM⟩) ^ n / n.factorial)) α := by
  set B := {v : Fin (n + M) → ℝ | StrictMono v ∧ ∀ j, v (Fin.natAdd n j) ≤ ε' j}
  have hB : MeasurableSet B := by
    refine MeasurableSet.inter (measurableSet_strictMono _) ?_
    show MeasurableSet {v : Fin (n + M) → ℝ | ∀ j, v (Fin.natAdd n j) ≤ ε' j}
    simp only [ofPred_forall]
    exact .iInter fun j => measurableSet_le (measurable_pi_apply _) measurable_const
  rw [← (splitE_mp n M).measure_preimage_equiv B,
    Measure.prod_apply_symm (hB.preimage (splitE n M).measurable), uI_eq M]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Icc)] with α hα
  simp only [mem_univ_pi] at hα
  by_cases hA : α ∈ {α : Fin M → ℝ | StrictMono α ∧ ∀ j, α j ≤ ε' j}
  · rw [indicator_of_mem hA]
    have : (fun x => (x, α)) ⁻¹' (splitE n M ⁻¹' B) =
        {x : Fin n → ℝ | ∀ i, x i < α ⟨0, hM⟩} ∩ {x | StrictMono x} := by
      ext x
      simp only [mem_preimage, B, mem_ofPred_eq, mem_inter_iff, strictMono_splitE hM,
        splitE_natAdd]
      constructor
      · rintro ⟨⟨h1, _, h3⟩, _⟩; exact ⟨h3, h1⟩
      · rintro ⟨h3, h1⟩; exact ⟨⟨h1, hA.1, h3⟩, hA.2⟩
    rw [this, uI_ordered_below (hα _).1 (hα _).2]
  · rw [indicator_of_notMem hA]
    refine measure_mono_null (fun x hx => ?_) measure_empty
    simp only [mem_preimage, B, mem_ofPred_eq, strictMono_splitE hM, splitE_natAdd] at hx
    exact hA ⟨hx.1.2.1, hx.2⟩

lemma volume_not_injective (n : ℕ) :
    (volume : Measure (Fin n → ℝ)) {w : Fin n → ℝ | Function.Injective w}ᶜ = 0 := by
  have hsub : {w : Fin n → ℝ | Function.Injective w}ᶜ ⊆
      ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j), {w | w i = w j} := by
    intro w hw
    simp only [mem_compl_iff, mem_ofPred_eq, Function.Injective, not_forall] at hw
    obtain ⟨i, j, h, hne⟩ := hw
    simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨i, j, hne, h⟩
  refine measure_mono_null hsub ?_
  simp only [measure_iUnion_null_iff]
  intro i j hij
  exact volume_hyperplane hij

lemma measurableSet_monotone (n : ℕ) : MeasurableSet {x : Fin n → ℝ | Monotone x} := by
  simp only [Monotone, ofPred_forall]
  exact .iInter fun i => .iInter fun j => .iInter fun _ =>
    measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)

lemma lintegral_to_integral {n M : ℕ} (hM : 0 < M) (ε' : Fin M → ℝ) :
    ∫⁻ α in univ.pi (fun _ : Fin M => Icc (0:ℝ) 1),
        {α : Fin M → ℝ | StrictMono α ∧ ∀ j, α j ≤ ε' j}.indicator
          (fun α => ENNReal.ofReal ((α ⟨0, hM⟩) ^ n / n.factorial)) α =
      ENNReal.ofReal (∫ α in (univ.pi fun j : Fin M => Icc (0:ℝ) (ε' j)) ∩
          {α : Fin M → ℝ | Monotone α ∧ ∀ j, α j ∈ Icc (0 : ℝ) 1},
        (α ⟨0, hM⟩) ^ n / n.factorial) := by
  set C := univ.pi (fun _ : Fin M => Icc (0:ℝ) 1)
  set A' := {α : Fin M → ℝ | StrictMono α ∧ ∀ j, α j ≤ ε' j}
  set A := (univ.pi fun j : Fin M => Icc (0:ℝ) (ε' j)) ∩
          {α : Fin M → ℝ | Monotone α ∧ ∀ j, α j ∈ Icc (0 : ℝ) 1}
  have hCm : MeasurableSet C := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hA'm : MeasurableSet A' := by
    refine MeasurableSet.inter (measurableSet_strictMono _) ?_
    show MeasurableSet {v : Fin M → ℝ | ∀ j, v j ≤ ε' j}
    simp only [ofPred_forall]
    exact .iInter fun j => measurableSet_le (measurable_pi_apply _) measurable_const
  have hAm : MeasurableSet A := by
    refine (MeasurableSet.univ_pi fun _ => measurableSet_Icc).inter
      ((measurableSet_monotone M).inter ?_)
    show MeasurableSet {v : Fin M → ℝ | ∀ j, v j ∈ Icc (0:ℝ) 1}
    simp only [ofPred_forall]
    exact .iInter fun j => measurableSet_Icc.preimage (measurable_pi_apply _)
  rw [lintegral_indicator hA'm, Measure.restrict_restrict hA'm]
  have hsub : A' ∩ C ⊆ A := by
    rintro α ⟨⟨h1, h2⟩, h3⟩
    simp only [mem_univ_pi, C] at h3
    exact ⟨fun j _ => ⟨(h3 j).1, h2 j⟩, h1.monotone, h3⟩
  have hdiff : A \ (A' ∩ C) ⊆ {w : Fin M → ℝ | Function.Injective w}ᶜ := by
    rintro α ⟨⟨hbox, hmon, h01⟩, hn⟩ hinj
    apply hn
    exact ⟨⟨hmon.strictMono_of_injective hinj, fun j => (hbox j trivial).2⟩,
      mem_univ_pi.2 h01⟩
  have hae : (A' ∩ C : Set (Fin M → ℝ)) =ᵐ[(volume : Measure (Fin M → ℝ))] A := by
    rw [ae_eq_set, sdiff_eq_empty.2 hsub]
    exact ⟨measure_empty, measure_mono_null hdiff (volume_not_injective M)⟩
  rw [Measure.restrict_congr_set hae]
  have hC : IsCompact C := isCompact_univ_pi fun _ => isCompact_Icc
  have hint : IntegrableOn (fun α : Fin M → ℝ => (α ⟨0, hM⟩) ^ n / n.factorial) A := by
    refine (ContinuousOn.integrableOn_compact hC ?_).mono_set ?_
    · exact (((continuous_apply _).pow n).div_const _).continuousOn
    · intro α hα
      exact mem_univ_pi.2 hα.2.2
  rw [ofReal_integral_eq_lintegral_ofReal hint]
  refine ae_restrict_of_forall_mem hAm fun α hα => ?_
  exact div_nonneg (pow_nonneg (hα.2.2 _).1 n) (Nat.cast_nonneg _)

lemma reflect_mp (m : ℕ) :
    MeasurePreserving (MeasurableEquiv.subLeft (1 : Fin m → ℝ)) (uI m) (uI m) := by
  have h1 : MeasurePreserving (fun x : ℝ => 1 - x) ((volume : Measure ℝ).restrict (Icc 0 1))
      ((volume : Measure ℝ).restrict (Icc 0 1)) := by
    have := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage
      (measurableSet_Icc (a := (0:ℝ)) (b := 1))
    convert this using 2
    simp
  have := measurePreserving_pi _ _ (fun _ : Fin m => h1)
  convert this using 1
  funext a
  rfl

lemma integral_cast {K K' n : ℕ} (h : K = K') (g : ℕ → ℝ) (hK : 0 < K) (hK' : 0 < K') :
    ∫ α in (univ.pi fun j : Fin K => Icc (0:ℝ) (g j)) ∩
          {α : Fin K → ℝ | Monotone α ∧ ∀ j, α j ∈ Icc (0 : ℝ) 1}, (α ⟨0, hK⟩) ^ n =
    ∫ α in (univ.pi fun j : Fin K' => Icc (0:ℝ) (g j)) ∩
          {α : Fin K' → ℝ | Monotone α ∧ ∀ j, α j ∈ Icc (0 : ℝ) 1}, (α ⟨0, hK'⟩) ^ n := by
  subst h; rfl

/-- Joint distribution function of the upper order statistics of `N` i.i.d. uniform variables:
with `U_[k]` the `k`-th largest of `u 0, …, u (N-1)`, the vector `(1 - U_[d], …, 1 - U_[N])`
follows the ordered Dirichlet law with parameters `(d, 1, …, 1)`. -/
theorem uniform_kthLargest_joint_cdf_aux {d N : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (ε : ℕ → ℝ) :
    Measure.pi (fun _ : Fin N => (volume : Measure ℝ).restrict (Set.Icc 0 1))
        {u | ∀ k : ℕ, d ≤ k → k ≤ N → 1 - kthLargest u k ≤ ε k} =
      ENNReal.ofReal (orderedDirichletCDF d N ε) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = n + M := ⟨N - n, by omega⟩
  have hM : 0 < M := by omega
  set S := {u : Fin (n + M) → ℝ | ∀ k : ℕ, n + 1 ≤ k → k ≤ n + M → 1 - kthLargest u k ≤ ε k}
  set S' := {w : Fin (n + M) → ℝ | ∀ k : ℕ, n + 1 ≤ k → k ≤ n + M →
    1 - kthLargest (fun i => 1 - w i) k ≤ ε k}
  set B := {v : Fin (n + M) → ℝ | StrictMono v ∧ ∀ j : Fin M, v (Fin.natAdd n j) ≤ ε (n + 1 + j)}
  change uI (n + M) S = _
  rw [← (reflect_mp (n + M)).measure_preimage_equiv S]
  have hS' : (MeasurableEquiv.subLeft (1 : Fin (n + M) → ℝ)) ⁻¹' S = S' := rfl
  have hSB : S' ∩ {x | StrictMono x} = B := by
    ext w
    simp only [mem_inter_iff, mem_ofPred_eq, S', B]
    constructor
    · rintro ⟨h, hw⟩
      refine ⟨hw, fun j => ?_⟩
      have := h (n + 1 + j) (by omega) (by omega)
      rw [one_sub_kthLargest_one_sub w hw (by omega) (by omega)] at this
      convert this using 2
      ext; simp
    · rintro ⟨hw, h⟩
      refine ⟨fun k hk1 hk2 => ?_, hw⟩
      rw [one_sub_kthLargest_one_sub w hw (by omega) (by omega)]
      have := h ⟨k - (n + 1), by omega⟩
      convert this using 2
      · ext; simp; omega
      · simp; omega
  have hBm : MeasurableSet B := by
    refine MeasurableSet.inter (measurableSet_strictMono _) ?_
    show MeasurableSet {v : Fin (n + M) → ℝ | ∀ j : Fin M, v (Fin.natAdd n j) ≤ ε (n + 1 + j)}
    simp only [ofPred_forall]
    exact .iInter fun j => measurableSet_le (measurable_pi_apply _) measurable_const
  rw [hS', uI_symm S' (fun σ w => by
      simp only [S', mem_ofPred_eq, Function.comp_apply]
      have : ∀ k, kthLargest (fun i => 1 - w (σ i)) k = kthLargest (fun i => 1 - w i) k :=
        fun k => kthLargest_comp_perm' (fun i => 1 - w i) σ k
      simp only [this]) (hSB ▸ hBm), hSB]
  rw [uI_split hM (fun j => ε (n + 1 + j)), lintegral_to_integral]
  unfold orderedDirichletCDF
  rw [dif_pos ⟨by omega, by omega⟩]
  rw [integral_cast (K' := M) (by omega) (fun k => ε (n + 1 + k)) _ hM]
  rw [integral_div, Nat.add_sub_cancel, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end ScenarioApproach.EmpiricalCosts


open ScenarioApproach.EmpiricalCosts in
theorem solution {d N : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (ε : ℕ → ℝ) :
    MeasureTheory.Measure.pi
        (fun _ : Fin N => (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc 0 1))
        {u | ∀ k : ℕ, d ≤ k → k ≤ N → 1 - kthLargest u k ≤ ε k} =
      ENNReal.ofReal (orderedDirichletCDF d N ε) :=
  uniform_kthLargest_joint_cdf_aux hd hdN ε
