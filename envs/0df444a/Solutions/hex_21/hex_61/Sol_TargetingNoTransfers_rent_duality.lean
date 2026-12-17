-- Prove2me | solution 1 for TargetingNoTransfers.rent_duality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:44:45.919868+00:00
-- url     : https://prove2.me/submissions/c6f646a4-0a67-4340-9e93-5633182e54ba

import Theorems.hex_ec.hex_41.Thm_TargetingNoTransfers_lemma_15

open TargetingNoTransfers MeasureTheory Set
private lemma compact_simplex (N : ℕ) : IsCompact (simplex N) := by
  have he : simplex N = mk '' stdSimplex ℝ (Fin N) := by
    ext θ
    exact ⟨fun h => ⟨θ.ofLp,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
  exact he ▸ (isCompact_stdSimplex ℝ (Fin N)).image (PiLp.continuous_toLp 2 _)

private lemma simplex_conv {N} : Convex ℝ (simplex N) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i; exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp [PiLp.add_apply,PiLp.smul_apply,Finset.sum_add_distrib,← Finset.mul_sum,hx.2,hy.2,hab]

private lemma best {N} (q θ : Pt N) (i : Fin N) : θ i*q i ≤ Upure q θ :=
  le_ciSup (Finite.bddAbove_range fun j => θ j*q j) i

private lemma realize {N} [Nonempty (Fin N)] (q θ : Pt N) :
    ∃ i, Upure q θ = θ i*q i := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun k => θ k*q k) Finset.univ_nonempty
  exact ⟨i,le_antisymm (ciSup_le fun j => hi j (Finset.mem_univ _)) (best q θ i)⟩

private lemma cont_pure {N} [Nonempty (Fin N)] (q : Pt N) : Continuous (Upure q) := by
  change Continuous (fun θ : Pt N => ⨆ i, θ i*q i)
  simp_rw [← Finset.sup'_univ_eq_ciSup]
  exact Continuous.finset_sup'_apply _ fun i _ => (PiLp.continuous_apply 2 _ i).mul continuous_const

private lemma positive_pure {N} {q θ : Pt N} (hq : ∀ i, 0 < q i) (ht : θ ∈ simplex N) :
    0 < Upure q θ := by
  have h : ∃ i, 0 < θ i := by
    by_contra! hn
    have hz (i) := le_antisymm (hn i) (ht.1 i)
    have := ht.2; simp [hz] at this
  obtain ⟨i,hi⟩ := h
  exact (mul_pos hi (hq i)).trans_le (best q θ i)

private lemma pure_K {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) : InK (Upure q) := by
  refine ⟨(cont_pure q).continuousOn, fun _ ht => (positive_pure hq ht).le, simplex_conv, ?_⟩
  intro θ _ τ _ a b ha hb _
  obtain ⟨i,hi⟩ := realize q (a • θ+b • τ)
  rw [hi]
  change (a*θ i+b*τ i)*q i ≤ a*Upure q θ+b*Upure q τ
  linarith only [mul_le_mul_of_nonneg_left (best q θ i) ha,mul_le_mul_of_nonneg_left (best q τ i) hb]

private lemma mem_region {N} [Nonempty (Fin N)] {q θ : Pt N} (hq : ∀ i, 0 < q i) (i : Fin N) :
    θ ∈ region q i ↔ θ ∈ simplex N ∧ Upure q θ = θ i*q i := by
  let m := ∑ j, 1/q j
  have hm : 0 < m := Finset.sum_pos (fun j _ => one_div_pos.mpr (hq j)) Finset.univ_nonempty
  have hratio (k) : theta0 q k / theta0 q i = q i/q k := by
    change (1/q k/m)/(1/q i/m)=_; field_simp [hm.ne',(hq k).ne',(hq i).ne']
  constructor
  · rintro ⟨ht,hi,_,hc⟩
    refine ⟨ht,le_antisymm (ciSup_le fun k => ?_) (best q θ i)⟩
    rcases eq_or_ne k i with rfl|hk
    · rfl
    have h := hc k hk
    rw [hratio] at h
    linarith only [(div_le_div_iff₀ hi (hq k)).mp h]
  · rintro ⟨ht,he⟩
    have hi : 0 < θ i := pos_of_mul_pos_left (he ▸ positive_pure hq ht) (hq i).le
    refine ⟨ht,hi,div_pos (one_div_pos.mpr (hq i)) hm,?_⟩
    intro k _
    rw [hratio,div_le_div_iff₀ hi (hq k)]
    linarith only [(best q θ k).trans_eq he]

private lemma compact_region {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) (i : Fin N) :
    IsCompact (region q i) := by
  have he : region q i = simplex N ∩ {θ | Upure q θ = θ i*q i} := Set.ext fun _ => mem_region hq i
  rw [he]; exact (compact_simplex N).inter_right (isClosed_eq (cont_pure _) (by fun_prop))

private lemma compact_R {N} (i : Fin N) : IsCompact (Rset i) := by
  let D (k : Fin N) := {p : Pt N × Pt N | p.2 k * p.1 i ≤ p.1 k * p.2 i}
  have he : Rset i = (simplex N ×ˢ simplex N) ∩ ⋂ k : {k : Fin N // k ≠ i}, D k := by
    ext p; simp [Rset,D,and_assoc]
  rw [he]
  exact ((compact_simplex N).prod (compact_simplex N)).inter_right
    (isClosed_iInter (fun k => isClosed_le (by fun_prop) (by fun_prop)))

private lemma cont_B {N} {U : Pt N → ℝ} (hU : InK U) (i : Fin N) : ContinuousOn (Bop i U) (Rset i) := by
  exact (ContinuousOn.mul (by fun_prop) (hU.1.comp continuous_snd.continuousOn fun _ hp => hp.2.1)).sub
    (ContinuousOn.mul (by fun_prop) (hU.1.comp continuous_fst.continuousOn fun _ hp => hp.1))

private def chosen {N} (q : Pt N) (j : Fin N) : Set (Pt N) :=
  {θ | θ ∈ region q j ∧ ∀ k, k < j → θ ∉ region q k}

private lemma chosen_meas {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) (j : Fin N) :
    MeasurableSet (chosen q j) := by
  have he : chosen q j = region q j ∩ ⋂ k : {k : Fin N // k < j}, (region q k.1)ᶜ := by
    ext; simp [chosen]
  rw [he]; exact (compact_region hq j).measurableSet.inter
    (MeasurableSet.iInter fun k => (compact_region hq k.1).measurableSet.compl)

private lemma chosen_unique {N} [Nonempty (Fin N)] {q θ : Pt N} (hq : ∀ i, 0 < q i)
    (ht : θ ∈ simplex N) : ∃! j, θ ∈ chosen q j := by
  classical
  let s := Finset.univ.filter (fun k => θ ∈ region q k)
  have hem (k) : k ∈ s ↔ θ ∈ region q k := by simp [s]
  obtain ⟨k,hk⟩ := realize q θ
  have hn : s.Nonempty := ⟨k,(hem _).2 ((mem_region hq _).2 ⟨ht,hk⟩)⟩
  let j := s.min' hn
  have hj := (hem _).1 (s.min'_mem hn)
  have hmin (l) (hl : θ ∈ region q l) : j ≤ l := s.min'_le l ((hem _).2 hl)
  refine ⟨j,⟨hj,fun l hl hv => hl.not_ge (hmin l hv)⟩,?_⟩
  intro l hl
  exact le_antisymm (le_of_not_gt fun hjl => hl.2 j hjl hj) (hmin l hl.1)

private lemma signed_support {X : Type*} [MeasurableSpace X] {s : Set X} (hs : MeasurableSet s)
    {μ : SignedMeasure X} (hμ : μ.restrict sᶜ = 0) :
    (∀ᵐ x ∂μ.toJordanDecomposition.posPart, x ∈ s) ∧ (∀ᵐ x ∂μ.toJordanDecomposition.negPart, x ∈ s) := by
  let p := μ.toJordanDecomposition.posPart
  let n := μ.toJordanDecomposition.negPart
  have eqs : p.toSignedMeasure - n.toSignedMeasure = μ := μ.toSignedMeasure_toJordanDecomposition
  have h := hμ
  rw [← eqs,VectorMeasure.restrict_sub,VectorMeasure.restrict_toSignedMeasure hs.compl,
    VectorMeasure.restrict_toSignedMeasure hs.compl,sub_eq_zero,Measure.toSignedMeasure_eq_toSignedMeasure_iff] at h
  have ms := ((μ.toJordanDecomposition.mutuallySingular.restrict sᶜ).symm.restrict sᶜ).symm
  change p.restrict sᶜ ⟂ₘ n.restrict sᶜ at ms
  rw [← h,Measure.MutuallySingular.self_iff] at ms
  exact ⟨ae_iff.mpr (Measure.restrict_eq_zero.mp ms),ae_iff.mpr (Measure.restrict_eq_zero.mp (h ▸ ms))⟩

private lemma exact_B {N} {u : Pt N → ℝ} (hu : ∀ θ ∈ simplex N, 0 ≤ u θ)
    (hr : CondR u) (i : Fin N) (p : Pt N × Pt N) (hp : p ∈ Rset i) : Bop i u p ≤ 0 := by
  obtain ⟨x,y⟩ := p
  obtain ⟨hx,hy,hrel⟩ := hp
  change x i*u y-y i*u x ≤ 0
  rcases (hx.1 i).eq_or_lt with hi|hi
  · rw [← hi,zero_mul]; linarith [mul_nonneg (hy.1 i) (hu x hx)]
  rcases (hy.1 i).eq_or_lt with hj|hj
  · have hy0 (k) : y k = 0 := by
      rcases eq_or_ne k i with rfl|hn
      · exact hj.symm
      have hk := hrel k hn
      change y k*x i ≤ x k*y i at hk
      rw [← hj,mul_zero] at hk
      exact le_antisymm (nonpos_of_mul_nonpos_left hk hi) (hy.1 k)
    have hh := hy.2; simp [hy0] at hh
  have hc := hr i y hy x hx ⟨hj,hi,fun k hk => (div_le_div_iff₀ hj hi).2 (hrel k hk)⟩
  linarith [(div_le_div_iff₀ hj hi).1 hc]


local instance {N : ℕ} : CompactSpace (simplex N) := isCompact_iff_compactSpace.mp (compact_simplex N)
local instance {N : ℕ} (i : Fin N) : CompactSpace (Rset i) := isCompact_iff_compactSpace.mp (compact_R i)

private def asC {N} (u : Pt N → ℝ) (h : ContinuousOn u (simplex N)) : C(simplex N,ℝ) :=
  ⟨_,h.domRestrict⟩
private def asB {N} (u : Pt N → ℝ) (h : InK u) (i : Fin N) : C(Rset i,ℝ) :=
  ⟨_,(cont_B h i).domRestrict⟩

private lemma star_choice {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i)
    {x : Pt N} {j : Fin N} (hj : x ∈ chosen q j) : thetaStar q x = x j := by
  classical
  let s := Finset.univ.filter (fun i => ∀ k, x k*q k ≤ x i*q i)
  have hem (k) : k ∈ s ↔ x ∈ region q k := by
    rw [mem_region hq]
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,hj.1.1]
    exact ⟨fun h => le_antisymm (ciSup_le h) (best q x k), fun h l => (best q x l).trans_eq h⟩
  have hn : s.Nonempty := ⟨j,(hem j).2 hj.1⟩
  have hmin : s.min' hn = j := le_antisymm (s.min'_le _ ((hem j).2 hj.1))
    (le_of_not_gt (fun hl => hj.2 _ hl ((hem _).1 (s.min'_mem _))))
  unfold thetaStar
  rw [dif_pos hn,hmin]

private lemma invStarOn {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) :
    Measurable (fun θ : simplex N => (thetaStar q θ.val)⁻¹) ∧
      ∃ D : ℝ, ∀ θ : simplex N, |(thetaStar q θ.val)⁻¹| ≤ D := by
  classical
  have sel (θ : simplex N) : (thetaStar q θ.val)⁻¹ =
      ∑ j, ((chosen q j).indicator (fun x : Pt N => (x j)⁻¹)) θ.val := by
    obtain ⟨j,hj,he⟩ := chosen_unique hq θ.property
    rw [star_choice hq hj,Finset.sum_eq_single j]
    · rw [indicator_of_mem hj]
    · intro k _ hn; exact indicator_of_notMem (fun hk => hn (he k hk)) _
    · simp
  constructor
  · simp_rw [sel]
    exact Finset.measurable_sum _ fun j _ =>
      (Measurable.indicator (by fun_prop) (chosen_meas hq j)).comp measurable_subtype_coe
  · have bdd (j : Fin N) := (compact_region hq j).bddAbove_image
      (show ContinuousOn (fun θ : Pt N => |(θ j)⁻¹|) (region q j) from
        ((PiLp.continuous_apply 2 _ j).continuousOn.inv₀ (fun _ h => h.2.1.ne')).abs)
    choose M hM using bdd
    refine ⟨⨆ j, M j,fun θ => ?_⟩
    obtain ⟨j,hj,_⟩ := chosen_unique hq θ.property
    rw [star_choice hq hj]
    exact (hM j (mem_image_of_mem _ hj.1)).trans (le_ciSup (Finite.bddAbove_range M) j)

private lemma rent_supp {N} (P : Primitives N) (q : Pt N) :
    (rentMeasure P q).restrict (simplex N)ᶜ = 0 := by
  have hs := (compact_simplex N).measurableSet
  have hb {A : Set (Pt N)} (hA : A ⊆ simplex N) (ν : Measure (Pt N)) (f : Pt N → ℝ) :
      ((ν.restrict A).withDensityᵥ f).restrict (simplex N)ᶜ = 0 := by
    ext T hT
    rw [VectorMeasure.restrict_apply _ hs.compl hT,VectorMeasure.zero_apply]
    have hn : (ν.restrict A) (T ∩ (simplex N)ᶜ) = 0 := by
      rw [Measure.restrict_apply (hT.inter hs.compl)]
      have he : T ∩ (simplex N)ᶜ ∩ A = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro _ h; exact h.1.2 (hA h.2)
      rw [he,measure_empty]
    apply (ν.restrict A).withDensityᵥ_absolutelyContinuous f
    rwa [Measure.toENNRealVectorMeasure_apply_measurable (hT.inter hs.compl)]
  unfold rentMeasure
  rw [VectorMeasure.restrict_sub,hb Subset.rfl,hb (fun _ h => h.1),sub_self]

private lemma weighted_functional {N} (q : Pt N) (μ : Measure (simplex N)) [IsFiniteMeasure μ]
    (hmeas : Measurable (fun θ : simplex N => (thetaStar q θ.val)⁻¹))
    (D : ℝ) (hD : ∀ θ : simplex N, |(thetaStar q θ.val)⁻¹| ≤ D) :
    ∃ L : C(simplex N,ℝ) →L[ℝ] ℝ, ∀ f, L f = ∫ θ, f θ / thetaStar q θ.val ∂μ := by
  let act (f : C(simplex N,ℝ)) (θ : simplex N) := f θ / thetaStar q θ.val
  have bound (f : C(simplex N,ℝ)) (θ : simplex N) : ‖act f θ‖ ≤ ‖f‖*D := by
    dsimp only [act]; rw [div_eq_mul_inv,norm_mul]
    exact mul_le_mul (f.norm_coe_le_norm θ) (hD θ) (norm_nonneg _) (norm_nonneg _)
  have integ (f : C(simplex N,ℝ)) : Integrable (act f) μ := by
    apply Integrable.of_bound _ _ (ae_of_all _ (bound f))
    simpa [act,div_eq_mul_inv,Pi.mul_def] using (f.continuous.measurable.mul hmeas).aestronglyMeasurable
  let T : C(simplex N,ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ θ, act f θ ∂μ
    map_add' := fun f g => by simpa [act,add_div] using integral_add (integ f) (integ g)
    map_smul' := fun a f => by simp [act,mul_div_assoc,integral_const_mul] }
  refine ⟨T.mkContinuous (D*μ.real univ) (fun f => ?_),fun _ => rfl⟩
  exact (norm_integral_le_of_norm_le_const (ae_of_all μ (bound f))).trans_eq (by ring)

private lemma rent_functional {N} [Nonempty (Fin N)] (P : Primitives N) (q : Pt N) (hq : ∀ i, 0 < q i) :
    ∃ L : C(simplex N,ℝ) →L[ℝ] ℝ, ∀ u (hu : ContinuousOn u (simplex N)),
      L (asC u hu) = sint (rentMeasure P q) (fun θ => u θ / thetaStar q θ) := by
  have hm := (compact_simplex N).measurableSet
  obtain ⟨hw,D,hD⟩ := invStarOn hq
  have ha (μ : Measure (Pt N)) [IsFiniteMeasure μ] (h : ∀ᵐ θ ∂μ, θ ∈ simplex N) :
      ∃ L : C(simplex N,ℝ) →L[ℝ] ℝ, ∀ u (hu : ContinuousOn u (simplex N)),
      L (asC u hu) = ∫ θ, u θ / thetaStar q θ ∂μ := by
    obtain ⟨L,hL⟩ := weighted_functional q (μ.comap Subtype.val) hw D hD
    refine ⟨L,fun u hu => ?_⟩
    rw [hL]
    exact (integral_subtype_comap hm (fun θ => u θ / thetaStar q θ)).trans (by rw [Measure.restrict_eq_self_of_ae_mem h])
  obtain ⟨hp,hn⟩ := signed_support hm (rent_supp P q)
  obtain ⟨L,hL⟩ := ha _ hp
  obtain ⟨M,hM⟩ := ha _ hn
  exact ⟨L-M,fun u hu => by simp [sint,hL u hu,hM u hu]⟩

private abbrev Y (N : ℕ) := (i : Fin N) → C(Rset i,ℝ)

private lemma kzero {N} : InK (0 : Pt N → ℝ) :=
  ⟨continuousOn_const,fun _ _ => le_rfl,convexOn_const _ simplex_conv⟩
private lemma kadd {N} {u v : Pt N → ℝ} (h : InK u) (k : InK v) : InK (u+v) :=
  ⟨h.1.add k.1,fun x hx => add_nonneg (h.2.1 x hx) (k.2.1 x hx),h.2.2.add k.2.2⟩
private lemma ksmul {N} {u : Pt N → ℝ} (h : InK u) (a : ℝ) (ha : 0 ≤ a) : InK (a • u) :=
  ⟨continuousOn_const.smul h.1,fun x hx => mul_nonneg ha (h.2.1 x hx),h.2.2.smul ha⟩

private lemma separate_rent {N : ℕ} (hN : 2 ≤ N) (L : C(simplex N,ℝ) →L[ℝ] ℝ)
    (hL : ∀ u (h : InUcal u), L (asC u h.1.1) ≤ 0) :
    ∃ Λ : Y N →ₗ[ℝ] ℝ, (∀ y, 0 ≤ y → 0 ≤ Λ y) ∧
      ∀ u (h : InK u), L (asC u h.1) ≤ Λ (asB u h) := by
  classical
  let S : Set (Y N × ℝ) := {z | ∃ (u : Pt N → ℝ) (h : InK u), (∀ i (p : Rset i), Bop i u p.val ≤ -z.1 i p) ∧
    z.2 ≤ L (asC u h.1)}
  have zero : (0 : Y N × ℝ) ∈ S := by
    refine ⟨0,kzero,fun i p => by simp [Bop],?_⟩
    change 0 ≤ L 0; simp
  have add {z w : Y N × ℝ} (hz : z ∈ S) (hw : w ∈ S) : z+w ∈ S := by
    obtain ⟨u,hu,hB,hV⟩ := hz; obtain ⟨v,hv,hB',hV'⟩ := hw
    refine ⟨u+v,kadd hu hv,fun i p => ?_,?_⟩
    · have ha := hB i p; have hb := hB' i p
      change Bop i (u+v) p.val ≤ -(z.1 i p+w.1 i p)
      simp only [Bop,Pi.add_apply] at *; linarith only [ha,hb]
    · change z.2+w.2 ≤ L (asC u hu.1 + asC v hv.1); rw [map_add]; exact add_le_add hV hV'
  have scale {z : Y N × ℝ} (hz : z ∈ S) {a : ℝ} (ha : 0 ≤ a) : a • z ∈ S := by
    obtain ⟨u,hu,hB,hV⟩ := hz
    refine ⟨a • u,ksmul hu a ha,fun i p => ?_,?_⟩
    · have hh := mul_le_mul_of_nonneg_left (hB i p) ha
      change Bop i (a • u) p.val ≤ -(a*z.1 i p)
      simp only [Bop,Pi.smul_apply,smul_eq_mul] at *; linarith only [hh]
    · change a*z.2 ≤ L (a • asC u hu.1); rw [map_smul]; exact mul_le_mul_of_nonneg_left hV ha
  have cvx : Convex ℝ S := fun _ hz _ hw _ _ ha hb _ => add (scale hz ha) (scale hw hb)
  obtain ⟨C,hC⟩ := lemma_15 hN
  let K := ‖L‖*|C|
  have upper (z : Y N × ℝ) (hz : z ∈ S) : z.2 ≤ K * ‖z.1‖ := by
    obtain ⟨u,hu,hB,hV⟩ := hz
    have err (i) (p) (hp : p ∈ Rset i) : Bop i u p ≤ ‖z.1‖ :=
      (hB i ⟨p,hp⟩).trans <| (neg_le_abs _).trans <| ((z.1 i).norm_coe_le_norm ⟨p,hp⟩).trans (norm_le_pi_norm z.1 i)
    obtain ⟨v,hv,hd⟩ := hC u hu _ (norm_nonneg _) err
    have d : ‖asC u hu.1 - asC v hv.1.1‖ ≤ |C| * ‖z.1‖ := by
      apply (ContinuousMap.norm_le _ (by positivity)).2
      intro θ
      exact (hd θ θ.property).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
    have hb := L.le_opNorm (asC u hu.1 - asC v hv.1.1)
    rw [map_sub,Real.norm_eq_abs] at hb
    have hv0 := hL v hv
    have hh := (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_left d (norm_nonneg L)))
    dsimp only [K]; linarith only [hV,hv0,hh]
  have out : ((0,1) : Y N × ℝ) ∉ closure S := by
    have hcl : IsClosed {z : Y N × ℝ | z.2 ≤ K*‖z.1‖} := isClosed_le continuous_snd (by fun_prop)
    intro h
    have he := closure_minimal (fun z hz => upper z hz) hcl h
    change (1 : ℝ) ≤ K*‖(0 : Y N)‖ at he; norm_num at he
  obtain ⟨f,t,hft,ht⟩ := geometric_hahn_banach_closed_point cvx.closure isClosed_closure out
  have h0 := hft _ (subset_closure zero)
  rw [map_zero] at h0
  let a := f (0,1)
  have ha : 0 < a := h0.trans ht
  have non {z : Y N × ℝ} (hz : z ∈ S) : f z ≤ 0 := by
    by_contra! h
    have he := hft _ (subset_closure (scale hz (div_nonneg h0.le h.le)))
    rw [map_smul, smul_eq_mul,div_mul_cancel₀ _ h.ne'] at he
    exact lt_irrefl _ he
  let Λ : Y N →ₗ[ℝ] ℝ := a⁻¹ • f.toLinearMap.comp (LinearMap.inl ℝ (Y N) ℝ)
  have ev (y : Y N) : Λ y = a⁻¹*f (y,0) := rfl
  have dec (y : Y N) (b : ℝ) : f (-y,b) = - f (y,0) + b*a := by
    have he : (-y,b) = - (y,(0 : ℝ)) + b • ((0,1) : Y N × ℝ) := by ext <;> simp
    rw [he,map_add,map_neg,map_smul]; rfl
  refine ⟨Λ,?_,?_⟩
  · intro y hy
    have h : (-y,(0 : ℝ)) ∈ S := by
      refine ⟨0,kzero,fun i p => ?_,?_⟩
      · simpa [Bop] using hy i p
      · change 0 ≤ L 0; simp
    have h' := non h
    rw [dec] at h'; rw [ev]; exact mul_nonneg (inv_nonneg.mpr ha.le) (by linarith)
  · intro u h
    have hs : (-asB u h,L (asC u h.1)) ∈ S := by
      refine ⟨u,h,fun i p => ?_,le_rfl⟩
      change Bop i u p.val ≤ - -(Bop i u p.val); simp
    have he := non hs
    rw [dec] at he
    rw [ev,← div_eq_inv_mul,le_div_iff₀ ha]; linarith

open CompactlySupported CompactlySupportedContinuousMap
private lemma represent {N : ℕ} (Λ : Y N →ₗ[ℝ] ℝ) (hpos : ∀ y, 0 ≤ y → 0 ≤ Λ y) :
    ∃ γ : Fin N → Measure (Pt N × Pt N), (∀ i, IsFiniteMeasure (γ i) ∧ γ i (Rset i)ᶜ = 0) ∧
      ∀ u (h : InK u), Λ (asB u h) = ∑ i, ∫ p in Rset i, Bop i u p ∂γ i := by
  classical
  let I (i : Fin N) := LinearMap.single ℝ (fun j => C(Rset j,ℝ)) i
  let F (i : Fin N) : C_c(Rset i,ℝ) →ₚ[ℝ] ℝ := {
    toFun := fun g => Λ (I i g.toContinuousMap)
    map_add' := fun x y => by change Λ (I i (x.toContinuousMap + y.toContinuousMap)) = _; simp
    map_smul' := fun a x => by change Λ (I i (a • x.toContinuousMap)) = _; simp
    monotone' := fun x y hxy => by
      have hx : 0 ≤ I i (y.toContinuousMap-x.toContinuousMap) := by
        intro j p
        by_cases hj : i=j
        · subst j; simpa [I] using (sub_nonneg.mpr (hxy p))
        · simp [I,Pi.single_eq_of_ne (Ne.symm hj)]
      have hz := hpos _ hx
      rw [map_sub,map_sub] at hz; exact sub_nonneg.mp hz }
  let ν (i) := RealRMK.rieszMeasure (F i)
  let γ (i) := (ν i).map Subtype.val
  have hm (i : Fin N) := (compact_R i).measurableSet
  have hsup (i) : ∀ᵐ p ∂γ i, p ∈ Rset i :=
    (ae_map_iff measurable_subtype_coe.aemeasurable (hm i)).2 (ae_of_all _ fun p => p.property)
  refine ⟨γ,fun i => ⟨inferInstanceAs (IsFiniteMeasure ((RealRMK.rieszMeasure (F i)).map Subtype.val)),ae_iff.mp (hsup i)⟩,?_⟩
  intro u h
  have he : asB u h = ∑ i, I i (asB u h i) := (Finset.univ_sum_single _).symm
  rw [he,map_sum]
  apply Finset.sum_congr rfl; intro i _
  let g : C_c(Rset i,ℝ) := ⟨asB u h i,HasCompactSupport.of_compactSpace _⟩
  rw [Measure.restrict_eq_self_of_ae_mem (hsup i),(MeasurableEmbedding.subtype_coe (hm i)).integral_map]
  exact (RealRMK.integral_rieszMeasure (F i) g).symm

theorem solution {N : ℕ} (P : Primitives N) (hP : P.Standing) (q : Pt N) (x : Pt N → Pt N)
    (hx : IsPureOptionMech P.G P.s q x) :
    (∀ U : Pt N → ℝ, InUcal U → sint (rentMeasure P q) (fun θ => U θ / thetaStar q θ) ≤ 0) ↔
    ∃ γ : Fin N → Measure (Pt N × Pt N), IsDualCertificate P q γ := by
  letI : NeZero N := ⟨by have := hP.1; omega⟩
  constructor
  · intro h
    obtain ⟨L,hL⟩ := rent_functional P q hx.1
    obtain ⟨Λ,hp,hb⟩ := separate_rent hP.1 L (fun u hu => (hL _ _).trans_le (h u hu))
    obtain ⟨γ,hs,hr⟩ := represent Λ hp
    exact ⟨γ,hs,fun u hu => (hL _ _).symm.trans_le ((hb u hu).trans_eq (hr u hu))⟩
  · rintro ⟨γ,hs,hc⟩ u hu
    apply (hc u hu.1).trans
    apply Finset.sum_nonpos; intro i _
    apply integral_nonpos_of_ae
    exact (ae_restrict_mem (compact_R i).measurableSet).mono fun p hp => exact_B hu.1.2.1 hu.2 i p hp
