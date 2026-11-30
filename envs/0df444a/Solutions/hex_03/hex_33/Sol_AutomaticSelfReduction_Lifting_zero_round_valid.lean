-- Prove2me | solution 1 for AutomaticSelfReduction.Lifting.zero_round_valid
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:07:30.462601+00:00
-- url     : https://prove2.me/submissions/59abf0ab-e515-4f25-874e-ddcdf406b760

import Definitions.hex_b3.hex_49.Def_AutomaticSelfReduction_Lifting_Local
open MeasureTheory AutomaticSelfReduction.Lifting
namespace GLUEzero
theorem exists_tuple {L : Type} (C : Multiset L) {Δ : ℕ} (h : Multiset.card C = Δ) :
    ∃ f : Fin Δ → L, Finset.univ.val.map f = C := by
  subst h
  refine ⟨fun i => C.toList.get (i.cast (by simp)), ?_⟩
  rw [Fin.univ_val_map]
  have : List.ofFn (fun i : Fin (Multiset.card C) => C.toList.get (i.cast (by simp))) = C.toList := by
    apply List.ext_get <;> simp
  rw [this, Multiset.coe_toList]
theorem map_perm {L : Type} {d : ℕ} (f : Fin d → L) (σ : Equiv.Perm (Fin d)) :
    Finset.univ.val.map (fun k => f (σ k)) = Finset.univ.val.map f := by
  have : Finset.univ.val.map (fun k => f (σ k)) = (Finset.univ.val.map σ).map f := by
    rw [Multiset.map_map]; rfl
  rw [this, Multiset.map_univ_val_equiv]
theorem natAbs_sub_even (x : ℤ) : Even ((x.natAbs : ℤ) - x) := by
  rcases Int.natAbs_eq x with h | h
  · rw [← h]; simp
  · refine ⟨-x, ?_⟩
    have : (x.natAbs : ℤ) = -x := by omega
    rw [this]; ring
theorem eq_of_dist_zero {L : Type} [DecidableEq L] {C₁ C₂ : Multiset L}
    (hc : Multiset.card C₁ = Multiset.card C₂) (h : multisetDist C₁ C₂ = 0) : C₁ = C₂ := by
  unfold multisetDist at h
  set s := (C₁ + C₂).toFinset
  set N := ∑ ℓ ∈ s, Int.natAbs ((C₁.count ℓ : ℤ) - (C₂.count ℓ : ℤ)) with hN
  have hev : Even (N : ℤ) := by
    have h1 : ((N : ℕ) : ℤ) = ∑ ℓ ∈ s, ((Int.natAbs ((C₁.count ℓ : ℤ) - (C₂.count ℓ : ℤ)) : ℤ)) := by
      rw [hN]; push_cast; rfl
    have h2 : ∑ ℓ ∈ s, ((C₁.count ℓ : ℤ) - (C₂.count ℓ : ℤ)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have e1 : ∑ ℓ ∈ s, (C₁.count ℓ : ℤ) = (Multiset.card C₁ : ℤ) := by
        rw [← Multiset.sum_count_eq_card (s := s) (m := C₁) (fun a ha => by simp [s, ha])]; push_cast; rfl
      have e2 : ∑ ℓ ∈ s, (C₂.count ℓ : ℤ) = (Multiset.card C₂ : ℤ) := by
        rw [← Multiset.sum_count_eq_card (s := s) (m := C₂) (fun a ha => by simp [s, ha])]; push_cast; rfl
      rw [e1, e2, hc, sub_self]
    have h3 : Even (∑ ℓ ∈ s, (((Int.natAbs ((C₁.count ℓ : ℤ) - (C₂.count ℓ : ℤ)) : ℤ)) -
        ((C₁.count ℓ : ℤ) - (C₂.count ℓ : ℤ)))) :=
      Finset.even_sum _ (fun ℓ _ => natAbs_sub_even _)
    rw [Finset.sum_sub_distrib, h2, sub_zero] at h3
    rw [h1]; exact h3
  have hN0 : N = 0 := by
    have hlt : N < 2 := by omega
    rcases (Int.even_coe_nat N).1 hev with ⟨k, hk⟩
    omega
  have hall := (Finset.sum_eq_zero_iff.1 hN0)
  ext ℓ
  by_cases hℓ : ℓ ∈ s
  · have := hall ℓ hℓ
    omega
  · have h1 : ℓ ∉ C₁ := fun h => hℓ (by simp [s, h])
    have h2 : ℓ ∉ C₂ := fun h => hℓ (by simp [s, h])
    rw [Multiset.count_eq_zero.2 h1, Multiset.count_eq_zero.2 h2]
theorem one_le_dist {L : Type} [DecidableEq L] {Δ : ℕ} (𝒞 : Set (Multiset L))
    (hcard : ∀ C ∈ 𝒞, Multiset.card C = Δ) (hne : 𝒞.Nonempty) {C : Multiset L}
    (hC : Multiset.card C = Δ) (hn : C ∉ 𝒞) : 1 ≤ distToSet C 𝒞 := by
  unfold distToSet
  by_contra hlt
  have h0 : sInf ((fun C₂ => multisetDist C C₂) '' 𝒞) = 0 := by omega
  have hmem := Nat.sInf_mem (hne.image (fun C₂ => multisetDist C C₂))
  rw [h0] at hmem
  obtain ⟨C₂, hC₂, hd⟩ := hmem
  have := eq_of_dist_zero (by rw [hC, hcard C₂ hC₂]) hd
  exact hn (this ▸ hC₂)
end GLUEzero
theorem solution {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    {L : Type} [Fintype L] [DecidableEq L] {Δ δ : ℕ} (P : Problem L Δ δ) (hW : P.CW.Nonempty)
    (A : Algorithm S L Δ δ 0) :
    ∃ A₀ : Algorithm S L Δ δ 0, A₀.WhiteValid P ∧
      ∀ {n : ℕ} (G : Instance n Δ δ), expWhiteError P μ A G = 0 →
        expError P μ A₀ G = expError P μ A G := by
  classical
  obtain ⟨C₀, hC₀⟩ := hW
  obtain ⟨f₀, hf₀⟩ := GLUEzero.exists_tuple C₀ (P.CW_card C₀ hC₀)
  let V : Set (S × State Δ δ 0) := {z | Finset.univ.val.map (A.rule z.1 z.2) ∈ P.CW}
  have hV : MeasurableSet V := by
    have : V = ⋃ f ∈ {f : Fin Δ → L | Finset.univ.val.map f ∈ P.CW},
        ⋂ i : Fin Δ, {z : S × State Δ δ 0 | A.rule z.1 z.2 i = f i} := by
      ext z
      simp only [V, Set.mem_iUnion, Set.mem_iInter, exists_prop]
      constructor
      · intro h; exact ⟨A.rule z.1 z.2, h, fun i => rfl⟩
      · rintro ⟨f, hf, hz⟩
        have : A.rule z.1 z.2 = f := funext hz
        show Finset.univ.val.map (A.rule z.1 z.2) ∈ P.CW
        rw [this]; exact hf
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun f _ =>
      MeasurableSet.iInter fun i => A.measurable_rule i (f i)
  let r₀ : S → State Δ δ 0 → Fin Δ → L := fun s x =>
    if Finset.univ.val.map (A.rule s x) ∈ P.CW then A.rule s x else f₀
  have hr₀ : ∀ (i : Fin Δ) (ℓ : L), MeasurableSet {z : S × State Δ δ 0 | r₀ z.1 z.2 i = ℓ} := by
    intro i ℓ
    have : {z : S × State Δ δ 0 | r₀ z.1 z.2 i = ℓ} =
        (V ∩ {z | A.rule z.1 z.2 i = ℓ}) ∪ (Vᶜ ∩ {_z | f₀ i = ℓ}) := by
      ext z
      by_cases hz : z ∈ V
      · have : r₀ z.1 z.2 = A.rule z.1 z.2 := if_pos hz
        simp [this, hz]
      · have : r₀ z.1 z.2 = f₀ := if_neg hz
        simp [this, hz]
    rw [this]
    exact (hV.inter (A.measurable_rule i ℓ)).union (hV.compl.inter (MeasurableSet.const _))
  refine ⟨⟨r₀, hr₀⟩, ?_, ?_⟩
  · intro s x
    show Finset.univ.val.map (r₀ s x) ∈ P.CW
    by_cases h : Finset.univ.val.map (A.rule s x) ∈ P.CW
    · simp only [r₀, if_pos h]; exact h
    · simp only [r₀, if_neg h]; rw [hf₀]; exact hC₀
  · intro n G hG
    let B : Set (Rand S G) := ⋃ w : Fin G.nW, (fun ω : Rand S G => (ω.1, (ω.2.1 w).2)) ⁻¹' Vᶜ
    have hmw : ∀ w : Fin G.nW, Measurable (fun ω : Rand S G => ((ω.1, (ω.2.1 w).2) : S × State Δ δ 0)) :=
      fun w => measurable_fst.prodMk (measurable_snd.comp ((measurable_pi_apply w).comp
        (measurable_fst.comp measurable_snd)))
    have hB : MeasurableSet B := MeasurableSet.iUnion fun w => hmw w hV.compl
    have hconf : ∀ (ω : Rand S G) (w : Fin G.nW),
        whiteConf G (output A G ω) w = Finset.univ.val.map (A.rule ω.1 (ω.2.1 w).2) := by
      intro ω w
      unfold whiteConf output
      exact GLUEzero.map_perm (A.rule ω.1 ((states G ω 0).1 w)) ((ω.2.1 w).1.perm.symm)
    have hind : B.indicator (fun _ => (1 : ENNReal)) ≤
        fun ω => ((whiteError P G (output A G ω) : ℕ) : ENNReal) := by
      intro ω
      by_cases hω : ω ∈ B
      · rw [Set.indicator_of_mem hω]
        obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hω
        have hn : whiteConf G (output A G ω) w ∉ P.CW := by
          rw [hconf]; exact hw
        have h1 : 1 ≤ distToSet (whiteConf G (output A G ω) w) P.CW :=
          GLUEzero.one_le_dist P.CW P.CW_card ⟨C₀, hC₀⟩
            (by rw [hconf, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]) hn
        have h2 : distToSet (whiteConf G (output A G ω) w) P.CW ≤ whiteError P G (output A G ω) :=
          Finset.single_le_sum (f := fun w => distToSet (whiteConf G (output A G ω) w) P.CW)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
        show (1 : ENNReal) ≤ ((whiteError P G (output A G ω) : ℕ) : ENNReal)
        exact_mod_cast h1.trans h2
      · rw [Set.indicator_of_notMem hω]; exact bot_le
    have hBμ : randMeasure μ G B = 0 := by
      have := lintegral_mono (μ := randMeasure μ G) hind
      rw [show (B.indicator fun _ => (1 : ENNReal)) = B.indicator 1 from rfl, lintegral_indicator_one hB] at this
      unfold expWhiteError at hG
      rw [hG] at this
      exact le_antisymm this bot_le
    have hae : ∀ᵐ ω ∂(randMeasure μ G), output ⟨r₀, hr₀⟩ G ω = output A G ω := by
      have : ∀ᵐ ω ∂(randMeasure μ G), ω ∉ B := measure_eq_zero_iff_ae_notMem.1 hBμ
      filter_upwards [this] with ω hω
      funext e
      have hv : (ω.1, (ω.2.1 e.1).2) ∈ V := by
        by_contra hc
        exact hω (Set.mem_iUnion.2 ⟨e.1, hc⟩)
      show r₀ ω.1 ((states G ω 0).1 e.1) _ = A.rule ω.1 ((states G ω 0).1 e.1) _
      have : r₀ ω.1 ((states G ω 0).1 e.1) = A.rule ω.1 ((states G ω 0).1 e.1) := if_pos hv
      rw [this]
    unfold expError
    exact lintegral_congr_ae (hae.mono fun ω h => by simp only [h])
