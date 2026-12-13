-- Prove2me | solution 1 for MindUploadOpen.CodeWheels.wheel_precludes_open_convexity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T19:04:23.636587+00:00
-- url     : https://prove2.me/submissions/2d92a992-ffeb-461c-8900-3add253cb2fb

import Definitions.hex_64.hex_d5.Def_MOP_CodeWheels

theorem p01_mid_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {A B C : Set E}
    (hA : Convex ℝ A) (hC : Convex ℝ C) (hAB : ∀ x, x ∈ A → x ∈ B → x ∈ C)
    (hBC : ∀ x, x ∈ B → x ∈ C → x ∈ A) {a c b j : E} (ha : a ∈ A) (hc : c ∈ C)
    (hb : b ∈ segment ℝ a c) (hbB : b ∈ B) (hj : j ∈ segment ℝ a c)
    (hjA : j ∈ A) (hjC : j ∈ C) : b ∈ A ∧ b ∈ C := by
  obtain ⟨α, β, hα, hβ, hαβ, hbe⟩ := hb
  obtain ⟨γ, μ, hγ, hμ, hγμ, hje⟩ := hj
  have e1 : b = a + β • (c - a) := by
    rw [← hbe]
    have : α = 1 - β := by linarith
    subst this
    module
  have e2 : j = a + μ • (c - a) := by
    rw [← hje]
    have : γ = 1 - μ := by linarith
    subst this
    module
  rcases le_or_gt β μ with hle | hlt
  · have hbA : b ∈ A := by
      rcases eq_or_lt_of_le hμ with h0 | h0
      · have : β = 0 := by linarith
        rw [e1, this, zero_smul, add_zero]; exact ha
      · have hmem : b ∈ segment ℝ a j := by
          refine ⟨1 - β / μ, β / μ, ?_, by positivity, by ring, ?_⟩
          · rw [sub_nonneg, div_le_one h0]; exact hle
          · rw [e1, e2, smul_add, smul_smul, div_mul_cancel₀ _ h0.ne']
            module
        exact hA.segment_subset ha hjA hmem
    exact ⟨hbA, hAB _ hbA hbB⟩
  · have hμ1 : μ < 1 := by linarith
    have hpos : 0 < 1 - μ := by linarith
    have hmem : b ∈ segment ℝ j c := by
      refine ⟨1 - (β - μ) / (1 - μ), (β - μ) / (1 - μ), ?_, ?_, by ring, ?_⟩
      · rw [sub_nonneg, div_le_one hpos]; linarith
      · apply div_nonneg <;> linarith
      · rw [e1, e2]
        have key : (1 - (β - μ) / (1 - μ)) * μ + (β - μ) / (1 - μ) = β := by
          field_simp; ring
        have key2 : (1 - (β - μ) / (1 - μ)) • (a + μ • (c - a)) + ((β - μ) / (1 - μ)) • c
            = a + ((1 - (β - μ) / (1 - μ)) * μ + (β - μ) / (1 - μ)) • (c - a) := by
          module
        rw [key2, key]
    have hbC : b ∈ C := hC.segment_subset hjC hc hmem
    exact ⟨hBC _ hbB hbC, hbC⟩

theorem p01_key {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {A B C : Set E}
    (hAo : IsOpen A) (hBo : IsOpen B) (hCo : IsOpen C)
    (hA : Convex ℝ A) (hB : Convex ℝ B) (hC : Convex ℝ C)
    (hAB : ∀ x, x ∈ A → x ∈ B → x ∈ C) (hBC : ∀ x, x ∈ B → x ∈ C → x ∈ A)
    {o p q r : E} (hoA : o ∈ A) (hoB : o ∈ B) (hoC : o ∈ C) (hp : p ∈ A) (hq : q ∈ C)
    (hr : r ∈ segment ℝ p q) (hrB : r ∈ B) : r ∈ A ∧ r ∈ C := by
  by_contra hrT
  obtain ⟨α, β, hα, hβ, hαβ, hre⟩ := hr
  set P : ℝ → E := fun δ => p + δ • (o - p) with hPdef
  set Q : ℝ → E := fun δ => q + δ • (o - q) with hQdef
  set R : ℝ → E := fun δ => r + δ • (o - r) with hRdef
  have hRc : Continuous R := by rw [hRdef]; fun_prop
  have segmem : ∀ (x y : E) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → x + δ • (y - x) ∈ segment ℝ x y := by
    intro x y δ h0 h1
    exact ⟨1 - δ, δ, by linarith, h0, by ring, by module⟩
  have hPA : ∀ δ, 0 ≤ δ → δ ≤ 1 → P δ ∈ A := fun δ h0 h1 =>
    hA.segment_subset hp hoA (segmem p o δ h0 h1)
  have hQC : ∀ δ, 0 ≤ δ → δ ≤ 1 → Q δ ∈ C := fun δ h0 h1 =>
    hC.segment_subset hq hoC (segmem q o δ h0 h1)
  have hRB : ∀ δ, 0 ≤ δ → δ ≤ 1 → R δ ∈ B := fun δ h0 h1 =>
    hB.segment_subset hrB hoB (segmem r o δ h0 h1)
  have hRseg : ∀ δ, R δ ∈ segment ℝ (P δ) (Q δ) := by
    intro δ
    refine ⟨α, β, hα, hβ, hαβ, ?_⟩
    simp only [hPdef, hQdef, hRdef]
    rw [← hre]
    have : α = 1 - β := by linarith
    subst this
    module
  set S : Set ℝ := {δ | 0 ≤ δ ∧ δ ≤ 1 ∧ R δ ∈ A ∧ R δ ∈ C} with hSdef
  have hS1 : (1 : ℝ) ∈ S := by
    refine ⟨by norm_num, le_refl _, ?_, ?_⟩ <;> simp [hRdef, hoA, hoC]
  have hSbdd : BddBelow S := ⟨0, fun x hx => hx.1⟩
  set δs := sInf S with hδsdef
  have hδ0 : 0 ≤ δs := le_csInf ⟨1, hS1⟩ (fun x hx => hx.1)
  have hδ1 : δs ≤ 1 := csInf_le hSbdd hS1
  -- Claim 1
  have claim1 : ¬ (R δs ∈ A ∧ R δs ∈ C) := by
    intro h
    obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.1 ((hAo.inter hCo).preimage hRc) δs h
    rcases eq_or_lt_of_le hδ0 with h0 | h0
    · apply hrT
      have : R δs = r := by rw [← h0]; simp [hRdef]
      rw [this] at h; exact h
    · have hmpos : 0 < min δs ε := lt_min h0 hε
      have hmle1 : min δs ε ≤ δs := min_le_left _ _
      have hmle2 : min δs ε ≤ ε := min_le_right _ _
      have hmem : δs - min δs ε / 2 ∈ S := by
        have hin := hball (show δs - min δs ε / 2 ∈ Metric.ball δs ε by
          rw [Metric.mem_ball, Real.dist_eq,
            show δs - min δs ε / 2 - δs = -(min δs ε / 2) by ring, abs_neg,
            abs_of_pos (by positivity)]
          linarith)
        exact ⟨by linarith, by linarith, hin.1, hin.2⟩
      have := csInf_le hSbdd hmem
      linarith
  -- Claim 2
  have claim2 : ∀ h > 0, ∃ δ ∈ S, δs ≤ δ ∧ δ < δs + h := by
    intro h hh
    obtain ⟨δ, hδS, hδlt⟩ := exists_lt_of_csInf_lt ⟨1, hS1⟩ (by linarith : sInf S < δs + h)
    exact ⟨δ, hδS, csInf_le hSbdd hδS, hδlt⟩
  -- Claim 3
  have claim3 : ∀ j ∈ segment ℝ (P δs) (Q δs), ¬ (j ∈ A ∧ j ∈ C) := by
    intro j hj hjT
    exact claim1 (p01_mid_mem hA hC hAB hBC (hPA δs hδ0 hδ1) (hQC δs hδ0 hδ1) (hRseg δs)
      (hRB δs hδ0 hδ1) hj hjT.1 hjT.2)
  -- Final
  set e := R δs with he
  set ps := P δs with hps
  have heB : e ∈ B := hRB δs hδ0 hδ1
  have hpsA : ps ∈ A := hPA δs hδ0 hδ1
  have hgc : Continuous (fun t : ℝ => e + t • (ps - e)) := by fun_prop
  obtain ⟨η, hη, hballB⟩ := Metric.isOpen_iff.1 (hBo.preimage hgc) 0 (by simpa using heB)
  set t : ℝ := min (η / 2) (1 / 2) with htdef
  have htpos : 0 < t := lt_min (by positivity) (by norm_num)
  have ht1 : t ≤ 1 / 2 := min_le_right _ _
  have htη : t ≤ η / 2 := min_le_left _ _
  set κ : ℝ := (1 - t) / t with hκdef
  have hfc : Continuous (fun δ : ℝ => ps + κ • (e - R δ)) := by
    have := hRc; fun_prop
  obtain ⟨ε, hε, hballA⟩ := Metric.isOpen_iff.1 (hAo.preimage hfc) δs (by simpa [he] using hpsA)
  obtain ⟨δ, hδS, hδge, hδlt⟩ := claim2 ε hε
  set w := R δ with hw
  have hwA : w ∈ A := hδS.2.2.1
  set y := ps + κ • (e - w) with hy
  have hyA : y ∈ A := by
    have := hballA (show δ ∈ Metric.ball δs ε by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
    simpa [hy, hw] using this
  set z := (1 - t) • w + t • y with hz
  have hzA : z ∈ A := hA hwA hyA (by linarith) htpos.le (by ring)
  have hz2 : z = e + t • (ps - e) := by
    have hk : t * κ = 1 - t := by rw [hκdef]; field_simp
    calc z = (1 - t) • w + t • (ps + κ • (e - w)) := rfl
      _ = (1 - t) • w + t • ps + (t * κ) • (e - w) := by module
      _ = e + t • (ps - e) := by rw [hk]; module
  have hzseg : z ∈ segment ℝ (P δs) (Q δs) := by
    have h1 : z ∈ segment ℝ ps e :=
      ⟨t, 1 - t, htpos.le, by linarith, by ring, by rw [hz2]; module⟩
    exact (convex_segment _ _).segment_subset (left_mem_segment _ _ _) (hRseg δs) h1
  have hzB : z ∈ B := by
    have := hballB (show t ∈ Metric.ball (0 : ℝ) η by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htpos]; linarith)
    rw [hz2]; exact this
  exact claim3 z hzseg ⟨hzA, hAB z hzA hzB⟩

theorem solution
    (n : ℕ) (C : MindUploadOpen.ConvexCodes.Code n)
    (h : MindUploadOpen.CodeWheels.HasWheel C) :
    ¬ MindUploadOpen.ConvexCodes.OpenConvex n C := by
  rintro ⟨d, hd, U, hU, hcode⟩
  obtain ⟨s₁, s₂, s₃, t, hw⟩ := h
  have hW := hw d hd U (fun i => (hU i).1) hcode
  have hreg_open : ∀ s, IsOpen (MindUploadOpen.GoodCoverPaths.region U s) := by
    intro s
    have : MindUploadOpen.GoodCoverPaths.region U s = ⋂ i ∈ s, U i := by
      ext x; simp [MindUploadOpen.GoodCoverPaths.region]
    rw [this]
    exact isOpen_biInter_finset (fun i _ => (hU i).1)
  have hreg_conv : ∀ s, Convex ℝ (MindUploadOpen.GoodCoverPaths.region U s) := by
    intro s x hx y hy a b ha hb hab i hi
    exact (hU i).2 (hx i hi) (hy i hi) ha hb hab
  dsimp only [MindUploadOpen.CodeWheels.WheelIn] at hW
  obtain ⟨hAB, hAC, hBC, ⟨o, ho⟩, hD, himp⟩ := hW
  obtain ⟨p, hp, q, hq, x, hx⟩ := himp ⟨hreg_conv t, (hreg_conv s₁).inter (hreg_conv t),
    (hreg_conv s₂).inter (hreg_conv t), (hreg_conv s₃).inter (hreg_conv t)⟩
  have key := p01_key (hreg_open s₁) (hreg_open s₂) (hreg_open s₃)
    (hreg_conv s₁) (hreg_conv s₂) (hreg_conv s₃)
    (fun y hyA hyB => by
      have hy : y ∈ MindUploadOpen.GoodCoverPaths.region U s₁ ∩
          MindUploadOpen.GoodCoverPaths.region U s₂ := ⟨hyA, hyB⟩
      rw [hAB] at hy; exact hy.2)
    (fun y hyB hyC => by
      have hy : y ∈ MindUploadOpen.GoodCoverPaths.region U s₂ ∩
          MindUploadOpen.GoodCoverPaths.region U s₃ := ⟨hyB, hyC⟩
      rw [hBC] at hy; exact hy.1.1)
    ho.1.1 ho.1.2 ho.2 hp.1 hq.1 hx.1.1 hx.1.2
  have hmem : x ∈ MindUploadOpen.GoodCoverPaths.region U s₁ ∩
      MindUploadOpen.GoodCoverPaths.region U s₂ ∩
      MindUploadOpen.GoodCoverPaths.region U s₃ ∩
      MindUploadOpen.GoodCoverPaths.region U t := ⟨⟨⟨key.1, hx.1.2⟩, key.2⟩, hx.2⟩
  rw [hD] at hmem
  exact hmem
