-- Prove2me | solution 1 for ContentStyle.invariance_from_matching_likelihoods
-- status  : ACCEPTED   (disprove)
-- author  : @Xeroth
-- created : 2026-11-28T19:24:10.523659+00:00
-- url     : https://prove2.me/submissions/2e116e7b-676c-4f53-8014-c20cbb3186c5

import Mathlib
import Definitions.hex_bd.hex_91.Def_ContentStyle_Basic

open MeasureTheory
open scoped ContDiff

namespace ContentStyle

theorem _root_.solution : ¬ (∀ {nc ns d : ℕ}
    (C : Set (Fin nc → ℝ)) (S : Set (Fin ns → ℝ))
    (M Mhat : LatentModel nc ns) (f fhat : Latent nc ns → Obs d)
    (hM : IsAugModel C S M) (hMhat : IsAugModel C S Mhat)
    (hf : CondI C S f) (hfhat : CondI C S fhat)
    (hX : fhat '' (C ×ˢ S) = f '' (C ×ˢ S))
    (hmatch : ∀ E : Set (Obs d × Obs d), MeasurableSet E →
      obsPairProb C S M f E = obsPairProb C S Mhat fhat E), pairProb C S M {w | (Function.invFunOn fhat (C ×ˢ S) (f w.1)).1 ≠
      (Function.invFunOn fhat (C ×ˢ S) (f w.2)).1} = 0) := by
  classical
  have lowerEnvelope {α : Type} [MeasurableSpace α] (μ : Measure α) (p : Set α)
      (hp : μ.restrict p = μ) (hq : μ.restrict pᶜ = μ)
      (u v : α → ENNReal) (hu : Measurable u) (hv : Measurable v) :
      (∫⁻ x, p.piecewise u v x ∂μ) = ∫⁻ x, min (u x) (v x) ∂μ := by
    apply le_antisymm
    · rw [← iSup_lintegral_measurable_le_eq_lintegral (p.piecewise u v)]
      refine iSup_le fun g => iSup_le fun hg => iSup_le fun hle => ?_
      have bound (s : Set α) (hs : μ.restrict s = μ) (a : α → ENNReal)
          (ha : Measurable a) (h : ∀ x ∈ s, g x ≤ a x) : ∀ᵐ x ∂μ, g x ≤ a x := by
        nth_rewrite 1 [← hs]
        exact (ae_restrict_iff (measurableSet_le hg ha)).2 (Filter.Eventually.of_forall h)
      have h1 := bound p hp u hu (fun x hx => by simpa [Set.piecewise,hx] using hle x)
      have h2 := bound pᶜ hq v hv (fun x hx => by
        have hn : x ∉ p := hx
        simpa [Set.piecewise,hn] using hle x)
      apply lintegral_mono_ae
      filter_upwards [h1,h2] with x h1x h2x using le_min h1x h2x
    · apply lintegral_mono
      intro x
      by_cases hx : x ∈ p <;> simp [Set.piecewise,hx]
  have vitali : ∃ V : Set ℝ, V ⊆ Set.Ico 0 1 ∧ volume V ≠ 0 ∧
      ∀ B ⊆ V, MeasurableSet B → volume B = 0 := by
    let O (x : ℝ) := Set.range (fun q : ℚ => x + (q : ℝ))
    have shift (x : ℝ) (q : ℚ) : O (x + q) = O x := by
      ext y
      constructor
      · rintro ⟨r,rfl⟩
        exact ⟨q+r, by push_cast; ring⟩
      · rintro ⟨r,rfl⟩
        exact ⟨r-q, by push_cast; ring⟩
    let pick (s : Set ℝ) := if hs : (s ∩ Set.Ico 0 1).Nonempty then hs.some else 0
    have pick_mem (x : ℝ) : pick (O x) ∈ O x ∩ Set.Ico 0 1 := by
      have hs : (O x ∩ Set.Ico 0 1).Nonempty := by
        refine ⟨Int.fract x, ⟨?_, Int.fract_nonneg x, Int.fract_lt_one x⟩⟩
        exact ⟨-(⌊x⌋ : ℚ), by simp [Int.fract,sub_eq_add_neg]⟩
      simpa [pick,hs] using hs.some_mem
    let V := Set.range (fun x => pick (O x))
    have fixed (x : ℝ) (hx : x ∈ V) : pick (O x) = x := by
      obtain ⟨y,rfl⟩ := hx
      obtain ⟨q,hq⟩ := (pick_mem y).1
      exact congrArg pick ((congrArg O hq.symm).trans (shift y q))
    refine ⟨V, ?_, ?_, ?_⟩
    · rintro _ ⟨x,rfl⟩
      exact (pick_mem x).2
    · intro hn
      have cover : (Set.univ : Set ℝ) ⊆ ⋃ q : ℚ, (fun x : ℝ => x + (q:ℝ)) ⁻¹' V := by
        intro x _
        obtain ⟨q,hq⟩ := (pick_mem x).1
        exact Set.mem_iUnion.mpr ⟨q, show x + q ∈ V from ⟨x,hq.symm⟩⟩
      have hz : volume (Set.univ : Set ℝ) = 0 := measure_mono_null cover
        (measure_iUnion_null fun q => by simpa only [measure_preimage_add_right] using hn)
      simpa using hz
    · intro B hBV hB
      by_contra hpos
      have hnh := Measure.sub_mem_nhds_zero_of_addHaar_pos volume B hB (pos_iff_ne_zero.mpr hpos)
      obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnh
      obtain ⟨q,hq,hqε⟩ := exists_rat_btwn hε
      have hm := hball (show (q : ℝ) ∈ Metric.ball 0 ε by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hq] using hqε)
      obtain ⟨x,hx,y,hy,hxy⟩ := hm
      have he : y + (q : ℝ) = x := by linarith
      have horb : O x = O y := (congrArg O he.symm).trans (shift y q)
      have hEq := (fixed x (hBV hx)).symm.trans ((congrArg pick horb).trans (fixed y (hBV hy)))
      linarith
  have fullComplement {α : Type} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
      (V : Set α) (hV : ∀ B ⊆ V, MeasurableSet B → μ B = 0) :
      μ.restrict Vᶜ = μ := by
    rw [← Measure.restrict_toMeasurable_of_sFinite Vᶜ]
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    apply hV _ _ (measurableSet_toMeasurable μ Vᶜ).compl
    intro x hx
    by_contra hn
    exact hx (subset_toMeasurable μ Vᶜ hn)
  obtain ⟨V,hbound,hpos,hinner⟩ := vitali
  let μ := volume.restrict V
  have hyes : μ.restrict V = μ := Measure.restrict_restrict_of_subset (Set.Subset.refl V)
  have hno : μ.restrict Vᶜ = μ := by
    apply fullComplement
    intro B hB hm
    exact measure_mono_null (Set.Subset.refl B) (by
      change volume.restrict V B = 0
      rw [Measure.restrict_eq_self _ hB]
      exact hinner B hB hm)
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique _ _
  let P := e ⁻¹' V
  have hP : volume P = volume V := he.measure_preimage_emb e.measurableEmbedding V
  let ν := (volume : Measure (Fin 1 → ℝ)).restrict P
  have hPfull : ν.restrict P = ν := Measure.restrict_restrict_of_subset (Set.Subset.refl P)
  have hQfull : ν.restrict Pᶜ = ν := by
    apply fullComplement
    intro B hB hm
    change volume.restrict P B = 0
    rw [Measure.restrict_eq_self _ hB]
    have hi : e '' B ⊆ V := by rintro _ ⟨x,hx,rfl⟩; exact hB hx
    have hv := hinner _ hi (e.measurableEmbedding.measurableSet_image.mpr hm)
    rw [← he.measure_preimage_emb e.measurableEmbedding, e.injective.preimage_image] at hv
    exact hv
  have stripSwap (ρ : Measure (Fin 1 → ℝ)) [SFinite ρ]
      (u v : Latent 1 1 → ENNReal) (hu : Measurable u) (hv : Measurable v) :
      (∫⁻ x, (Prod.snd ⁻¹' P).piecewise u v x ∂ρ.prod ν) =
      ∫⁻ x, (Prod.snd ⁻¹' P).piecewise v u x ∂ρ.prod ν := by
    have liftFull (T : Set (Fin 1 → ℝ)) (hT : ν.restrict T = ν) :
        (ρ.prod ν).restrict (Prod.snd ⁻¹' T) = ρ.prod ν := by
      rw [show (Prod.snd ⁻¹' T : Set (Latent 1 1)) = Set.univ ×ˢ T by ext; simp,
        ← Measure.prod_restrict, Measure.restrict_univ,hT]
    rw [lowerEnvelope _ _ (liftFull _ hPfull) (liftFull _ hQfull) _ _ hu hv,
        lowerEnvelope _ _ (liftFull _ hPfull) (liftFull _ hQfull) _ _ hv hu]
    simp_rw [min_comm (v _) (u _)]
  let C : Set (Fin 1 → ℝ) := Set.Icc 0 1
  let box (A : Finset (Fin 1)) : Set (A → ℝ) := Set.Icc (fun _ => 2) (fun _ => 3)
  let J : Set (Fin 1 → ℝ) := Set.Icc (fun _ => 2) (fun _ => 3)
  let S := P ∪ J
  let L : Set (Latent 1 1) := {z | z.2 0 < 1}
  have hL : MeasurableSet L := measurableSet_lt ((measurable_pi_apply 0).comp measurable_snd) measurable_const
  let a := (volume V).toReal⁻¹
  let N : LatentModel 1 1 :=
    ⟨L.indicator (fun _ => a), fun A => if A = Finset.univ then 1 else 0,
      fun A _ => (box A).indicator (fun _ => 1)⟩
  have hPL (s) (hs : s ∈ P) : s 0 < 1 := (hbound hs).2
  have hJL (s) (hs : s ∈ J) : ¬ s 0 < 1 := by have := hs.1 0; dsimp at this; linarith
  have interL : L ∩ (C ×ˢ S) = C ×ˢ P := by
    ext ⟨c,s⟩
    constructor
    · rintro ⟨hl,hc,hs|hj⟩
      · exact ⟨hc,hs⟩
      · exact False.elim (hJL s hj hl)
    · rintro ⟨hc,hs⟩
      exact ⟨hPL s hs,hc,Or.inl hs⟩
  have hfin : volume V ≠ ⊤ := ne_top_of_le_ne_top (by simp : volume (Set.Ico (0:ℝ) 1) ≠ ⊤) (measure_mono hbound)
  have ha : ENNReal.ofReal a = (volume V)⁻¹ := by
    simp [a,ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hpos hfin),ENNReal.ofReal_toReal hfin]
  have hCvol : volume C = 1 := by simp [C,Real.volume_Icc_pi]
  have hbox A : volume (box A) = 1 := by norm_num [box, Real.volume_Icc_pi]
  have mergeFull (z : Fin 1 → ℝ) (t : ↥(Finset.univ : Finset (Fin 1)) → ℝ) :
      merge Finset.univ z t = fun i => t ⟨i,Finset.mem_univ i⟩ := by funext i; simp only [merge, Finset.mem_univ, dif_pos]
  have hN : IsAugModel C S N := by
    refine ⟨measurable_const.indicator hL, ?_, ?_, ?_, ?_, ?_⟩
    · intro z _; exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr ENNReal.toReal_nonneg) _
    · change (∫⁻ z in C ×ˢ S, ENNReal.ofReal (L.indicator (fun _ => a) z)) = 1
      rw [show (fun z => ENNReal.ofReal (L.indicator (fun _ => a) z)) = L.indicator (fun _ => ENNReal.ofReal a) by funext z; by_cases hz : z ∈ L <;> simp [hz]]
      rw [lintegral_indicator hL, Measure.restrict_restrict hL, interL,lintegral_const]
      simp [Measure.volume_eq_prod,Measure.prod_prod,hCvol,hP,ha, ENNReal.inv_mul_cancel hpos hfin]
    · intro A; change 0 ≤ ite _ _ _; split <;> norm_num
    · change (∑ A : Finset (Fin 1), if A = Finset.univ then (1:ℝ) else 0) = 1
      simp
    · intro A
      refine ⟨(measurable_const.indicator measurableSet_Icc).comp measurable_snd, ?_, ?_, ?_⟩
      · intro _ _ t; apply Set.indicator_nonneg; simp
      · intro _ _
        change (∫⁻ t, ENNReal.ofReal ((box A).indicator (fun _ => 1) t)) = 1
        rw [show (fun t => ENNReal.ofReal ((box A).indicator (fun _ => 1) t)) = (box A).indicator (fun _ => (1:ENNReal)) by funext t; by_cases ht : t ∈ box A <;> simp [ht]]
        rw [lintegral_indicator measurableSet_Icc]
        norm_num [Real.volume_Icc_pi,box]
      · intro s hs t ht
        apply Set.indicator_of_notMem
        intro hb
        apply ht
        by_cases hA : A = ∅
        · subst A; rwa [show merge ∅ s t = s by funext i; simp [merge]]
        · have hall : A = Finset.univ := by
            obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hA
            exact Finset.eq_univ_of_forall (fun j => (Subsingleton.elim i j) ▸ hi)
          subst A
          apply Or.inr
          rw [mergeFull]
          exact ⟨fun i => hb.1 ⟨i,Finset.mem_univ i⟩,fun i => hb.2 ⟨i,Finset.mem_univ i⟩⟩
  let Z := C ×ˢ S
  let pack (b : Bool) (z : Latent 1 1) : Obs 2 :=
    ![if b then 1-z.1 0 else z.1 0, z.2 0]
  let unpack (b : Bool) (x : Obs 2) : Latent 1 1 :=
    (fun _ => if b then 1-x 0 else x 0, fun _ => x 1)
  have left (b z) : unpack b (pack b z) = z := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> cases b <;> simp [pack,unpack]
  have right (b x) : pack b (unpack b x) = x := by
    funext i; fin_cases i <;> cases b <;> simp [pack,unpack]
  have packSmooth (b) : ContDiff ℝ ∞ (pack b) := by
    apply contDiff_pi.mpr
    intro i; fin_cases i <;> cases b <;> simp [pack] <;> fun_prop
  have unpackSmooth (b) : ContDiff ℝ ∞ (unpack b) := by cases b <;> dsimp [unpack] <;> fun_prop
  let X : Set (Obs 2) := {x | x 0 ∈ Set.Icc 0 1 ∧ (fun _ : Fin 1 => x 1) ∈ S}
  have imageTest b z : pack b z ∈ X ↔ z ∈ Z := by
    have eta (s : Fin 1 → ℝ) : (fun _ : Fin 1 => s 0) = s := by funext i; fin_cases i; rfl
    have hc (c : Fin 1 → ℝ) : c ∈ C ↔ c 0 ∈ Set.Icc 0 1 := by
      constructor
      · exact fun h => ⟨h.1 0,h.2 0⟩
      · intro h; exact ⟨fun i => Subsingleton.elim (0:Fin 1) i ▸ h.1,fun i => Subsingleton.elim (0:Fin 1) i ▸ h.2⟩
    change ((_ ∈ Set.Icc 0 1) ∧ (fun _ : Fin 1 => z.2 0) ∈ S) ↔ z.1 ∈ C ∧ z.2 ∈ S
    rw [eta,hc]
    cases b <;> simp [pack,Set.mem_Icc] <;> tauto
  let F (b : Bool) (z : Latent 1 1) : Obs 2 :=
    if z.2 0 < 1 then (if z.2 ∈ P then pack b z else pack (!b) z) else pack false z
  let tag (b : Bool) (s : ℝ) := if s < 1 then b else false
  have onZ (b z) (hz : z ∈ Z) : F b z = pack (tag b (z.2 0)) z := by
    by_cases hp : z.2 ∈ P
    · simp [F,tag,hp,hPL _ hp]
    · have hj := hz.2.resolve_left hp
      simp [F,tag,hJL _ hj]
  have style (b z) : pack b z 1 = z.2 0 := by simp [pack]
  have invZ (b z) (hz : z ∈ Z) :
      unpack (tag b (F b z 1)) (F b z) = z := by rw [onZ b z hz,style,left]
  have imageF b : F b '' Z = X := by
    ext x; constructor
    · rintro ⟨z,hz,rfl⟩
      rw [onZ b z hz]; exact (imageTest _ _).2 hz
    · intro hx
      let k := tag b (x 1)
      let z := unpack k x
      have hpack : pack k z = x := right _ _
      have hz := (imageTest k z).1 (hpack.symm ▸ hx)
      exact ⟨z,hz,(onZ b z hz).trans hpack⟩
  have tagLocal (b : Bool) (s : Fin 1 → ℝ) (hs : s ∈ S) :
      ∃ U : Set ℝ, IsOpen U ∧ s 0 ∈ U ∧ ∀ r ∈ U, tag b r = tag b (s 0) := by
    rcases hs with h|h
    · exact ⟨Set.Iio 1,isOpen_Iio,hPL _ h,fun r hr => by simp [tag,show r < 1 from hr,hPL _ h]⟩
    · have h2 := h.1 0
      refine ⟨Set.Ioi (3/2),isOpen_Ioi,show 3/2 < s 0 by dsimp at h2; linarith,?_⟩
      intro r hr; change 3/2 < r at hr
      simp [tag,hJL _ h,show ¬ r < 1 by linarith]
  have cond b : CondI C S (F b) := by
    have hinj : Set.InjOn (F b) Z := fun z hz y hy heq =>
      (invZ b z hz).symm.trans (heq ▸ invZ b y hy)
    refine ⟨?_,hinj,?_⟩
    · intro z hz
      obtain ⟨U,hU,hzU,hk⟩ := tagLocal b z.2 hz.2
      refine ⟨(fun y : Latent 1 1 => y.2 0) ⁻¹' U,hU.preimage (by fun_prop),hzU,
        pack (tag b (z.2 0)),(packSmooth _).contDiffOn,?_⟩
      intro y hy; rw [onZ _ _ hy.2,hk _ hy.1]
    · rintro _ ⟨z,hz,rfl⟩
      obtain ⟨U,hU,hzU,hk⟩ := tagLocal b z.2 hz.2
      have hstyle y (hy : y ∈ Z) : F b y 1 = y.2 0 := by rw [onZ _ _ hy,style]
      refine ⟨(fun x : Obs 2 => x 1) ⁻¹' U,hU.preimage (by fun_prop),
        show F b z 1 ∈ U by rwa [hstyle _ hz],unpack (tag b (z.2 0)),(unpackSmooth _).contDiffOn,?_⟩
      rintro _ ⟨hu,⟨y,hy,rfl⟩⟩
      rw [hinj.leftInvOn_invFunOn hy,← hk _ hu,invZ _ _ hy]
  let A : Finset (Fin 1) := Finset.univ
  let upd (z : Latent 1 1) (t : A → ℝ) : Latent 1 1 := (z.1,fun i => t ⟨i, Finset.mem_univ i⟩)
  let W := (volume.restrict C).prod ν
  have hW : volume.restrict (C ×ˢ P) = W := by rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  have form (φ : Latent 1 1 × Latent 1 1 → ENNReal) :
      pairLIntegral C S N φ = ENNReal.ofReal a *
        ∫⁻ z, ∫⁻ t in box A, φ (z,upd z t) ∂volume ∂W := by
    unfold pairLIntegral
    rw [Finset.sum_eq_single A]
    · change ENNReal.ofReal (if A = Finset.univ then 1 else 0) * _ = _
      rw [if_pos rfl,ENNReal.ofReal_one,one_mul]
      let g (z : Latent 1 1) := ∫⁻ t in box A, φ (z,upd z t)
      have inner (z : Latent 1 1) :
          (∫⁻ t, ENNReal.ofReal (N.q A (restr A z.2) t) * φ (z,z.1,merge A z.2 t)) = g z := by
        unfold g
        rw [← lintegral_indicator (f := fun t => φ (z,upd z t)) (show MeasurableSet (box A) from measurableSet_Icc)]
        apply lintegral_congr
        intro t; by_cases ht : t ∈ box Finset.univ <;> simp [N,A,upd,mergeFull,ht]
      simp_rw [inner]
      have outer : (fun z => ENNReal.ofReal (N.pz z) * g z) = L.indicator (fun z => ENNReal.ofReal a * g z) := by
        funext z; by_cases hz : z ∈ L <;> simp [N,hz]
      rw [outer,lintegral_indicator hL,Measure.restrict_restrict hL,interL,hW,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · intro B _ hB
      change ENNReal.ofReal (if B = A then 1 else 0) * _ = _
      simp [hB]
    · simp
  have lowAE : ∀ᵐ z ∂W, z.2 0 < 1 := by
    apply Measure.quasiMeasurePreserving_snd.ae (p := fun s : Fin 1 → ℝ => s 0 < 1)
    exact (ae_restrict_iff (measurableSet_lt (measurable_pi_apply 0) measurable_const)).2 (Filter.Eventually.of_forall hPL)
  have updJ (z : Latent 1 1) (t : A → ℝ) (ht : t ∈ box A) : (upd z t).2 ∈ J :=
    ⟨fun i => ht.1 ⟨i,Finset.mem_univ i⟩,fun i => ht.2 ⟨i,Finset.mem_univ i⟩⟩
  have matchF (E : Set (Obs 2 × Obs 2)) (hE : MeasurableSet E) :
      obsPairProb C S N (F true) E = obsPairProb C S N (F false) E := by
    let g (b : Bool) (z : Latent 1 1) := ∫⁻ t in box A,
      E.indicator (fun _ => (1:ENNReal)) (pack b z,pack false (upd z t))
    have mg b : Measurable (g b) := by
      apply Measurable.lintegral_prod_right (f := fun z t => E.indicator (fun _ => (1:ENNReal)) (pack b z,pack false (upd z t)))
      apply (measurable_const.indicator hE).comp
      apply Measurable.prodMk ((packSmooth b).continuous.measurable.comp measurable_fst)
      apply (packSmooth false).continuous.measurable.comp
      dsimp [upd]; fun_prop
    have eval (b : Bool) : obsPairProb C S N (F b) E = ENNReal.ofReal a *
        ∫⁻ z, (Prod.snd ⁻¹' P).piecewise (g b) (g (!b)) z ∂W := by
      unfold obsPairProb; rw [form]; congr 1
      apply lintegral_congr_ae
      filter_upwards [lowAE] with z hz
      by_cases hp : z.2 ∈ P
      all_goals
        simp only [Set.piecewise,Set.mem_preimage,hp,if_true,if_false,g]
        apply setLIntegral_congr_fun (show MeasurableSet (box A) from measurableSet_Icc)
        intro t ht
        simp [F,hz,hp,hJL _ (updJ z t ht)]
    rw [eval true,eval false]
    exact congrArg _ (stripSwap _ _ _ (mg true) (mg false))
  let k (x : Obs 2) := (Function.invFunOn (F false) Z x).1
  let D : Set (Latent 1 1 × Latent 1 1) := {w | k (F true w.1) ≠ k (F true w.2)}
  have fitted (z : Latent 1 1) (hz : z ∈ Z) : F false z = pack false z := by
    rw [onZ _ _ hz]; simp [tag]
  have recover (z : Latent 1 1) (hz : z ∈ Z) : k (pack false z) = z.1 := by
    rw [← fitted z hz]; exact congrArg Prod.fst ((cond false).2.1.leftInvOn_invFunOn hz)
  let dflt := (Classical.choice (inferInstance : Nonempty (Latent 1 1))).1
  have cAE : ∀ᵐ z ∂W, z.1 ∈ C := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have diffAE (c : Fin 1 → ℝ) : ∀ᵐ z ∂W, z.1 ≠ c :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae (volume.ae_ne c))
  have evalD : pairProb C S N D = 1 := by
    unfold pairProb; rw [form]
    have hi : (∫⁻ z, ∫⁻ t in box A, D.indicator (fun _ => (1:ENNReal)) (z,upd z t) ∂volume ∂W) =
        ∫⁻ _ : Latent 1 1, (1:ENNReal) ∂W := by
      apply lintegral_congr_ae
      filter_upwards [lowAE,cAE,diffAE dflt,diffAE (fun _ => 1/2)] with z hl hc hd hh
      conv_rhs => rw [← show (∫⁻ _ in box A, (1:ENNReal)) = 1 by simp [hbox]]
      apply setLIntegral_congr_fun (show MeasurableSet (box A) from measurableSet_Icc)
      intro t ht
      apply Set.indicator_of_mem
      change k (F true z) ≠ k (F true (upd z t))
      have hj := updJ z t ht
      rw [show F true (upd z t) = pack false (upd z t) by simp [F,hJL _ hj],
          recover (upd z t) ⟨hc,Or.inr hj⟩]
      change k (F true z) ≠ z.1
      by_cases hp : z.2 ∈ P
      · let y := unpack false (pack true z)
        have hz : z ∈ Z := ⟨hc,Or.inl hp⟩
        have hy : y ∈ Z := (imageTest false y).1 (by rw [show pack false y = _ from right false (pack true z)]; exact (imageTest true z).2 hz)
        rw [show F true z = pack false y by simp [F,hl,hp,y,right],recover y hy]
        intro heq
        have he0 := congrFun heq 0
        change 1 - z.1 0 = z.1 0 at he0
        apply hh; funext i; fin_cases i; dsimp; linarith
      · have hn : ¬ ∃ y ∈ Z, F false y = F true z := by
          intro hx
          have hx' : F true z ∈ F false '' Z := hx
          rw [imageF,show F true z = pack false z by simp [F,hl,hp]] at hx'
          exact ((imageTest false z).1 hx').2.elim hp (fun hj => hJL _ hj hl)
        rw [show k (F true z) = dflt from congrArg Prod.fst (Function.invFunOn_neg hn)]
        exact Ne.symm hd
    rw [hi,lintegral_const,← hW]
    simp [Measure.volume_eq_prod,Measure.prod_prod,ha,hCvol,hP,ENNReal.inv_mul_cancel hpos hfin]
  intro h
  have hh := h C S N N (F true) (F false) hN hN (cond true) (cond false)
    ((imageF false).trans (imageF true).symm) matchF
  exact one_ne_zero (evalD.symm.trans hh)

end ContentStyle
