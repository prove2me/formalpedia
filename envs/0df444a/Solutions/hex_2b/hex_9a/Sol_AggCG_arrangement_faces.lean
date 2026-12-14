-- Prove2me | solution 1 for AggCG.arrangement_faces
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-14T00:48:30.814407+00:00
-- url     : https://prove2.me/submissions/3a2a3f55-5578-4062-8606-c82dd687a100

import Mathlib

lemma w14_AggCG_arrangement_faces_convex (A B t : ℝ) (h : SignType.sign A = SignType.sign B)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    SignType.sign ((1 - t) * A + t * B) = SignType.sign A := by
  have h1' : 0 ≤ 1 - t := by linarith
  rcases lt_trichotomy A 0 with hA | hA | hA
  · have hB : B < 0 := by rw [sign_neg hA] at h; exact sign_eq_neg_one_iff.mp h.symm
    rw [sign_neg hA, sign_eq_neg_one_iff]
    have := mul_le_mul_of_nonneg_left (le_max_left A B) h1'
    have := mul_le_mul_of_nonneg_left (le_max_right A B) h0
    have : max A B < 0 := max_lt hA hB
    nlinarith
  · subst hA
    have hB : B = 0 := by rw [sign_zero] at h; exact sign_eq_zero_iff.mp h.symm
    subst hB; simp
  · have hB : 0 < B := by rw [sign_pos hA] at h; exact sign_eq_one_iff.mp h.symm
    rw [sign_pos hA, sign_eq_one_iff]
    have := mul_le_mul_of_nonneg_left (min_le_left A B) h1'
    have := mul_le_mul_of_nonneg_left (min_le_right A B) h0
    have : 0 < min A B := lt_min hA hB
    nlinarith

lemma w14_AggCG_arrangement_faces_cross (u v : ℝ) (h : SignType.sign u ≠ SignType.sign v) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) * u + t * v = 0 := by
  rcases lt_trichotomy u 0 with hu | hu | hu
  · rcases lt_trichotomy v 0 with hv | hv | hv
    · exact absurd (by rw [sign_neg hu, sign_neg hv]) h
    · exact ⟨1, by norm_num, le_rfl, by simp [hv]⟩
    · have hd : u - v < 0 := by linarith
      refine ⟨u / (u - v), div_nonneg_of_nonpos hu.le hd.le, ?_, ?_⟩
      · rw [div_le_one_of_neg hd]; linarith
      · have hne : u - v ≠ 0 := hd.ne
        field_simp
        ring
  · exact ⟨0, le_rfl, by norm_num, by simp [hu]⟩
  · rcases lt_trichotomy v 0 with hv | hv | hv
    · have hd : 0 < u - v := by linarith
      refine ⟨u / (u - v), div_nonneg hu.le hd.le, ?_, ?_⟩
      · rw [div_le_one hd]; linarith
      · have hne : u - v ≠ 0 := hd.ne'
        field_simp
        ring
    · exact ⟨1, by norm_num, le_rfl, by simp [hv]⟩
    · exact absurd (by rw [sign_pos hu, sign_pos hv]) h

theorem w14_AggCG_arrangement_faces_aux (H : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (φ : ℕ → V →ₗ[ℝ] ℝ) (c : ℕ → ℝ),
    ({s : Fin H → SignType | ∃ x : V, ∀ i : Fin H, s i = SignType.sign (φ i x + c i)}).ncard
      ≤ (3 * H + 1) ^ (Module.finrank ℝ V) := by
  induction H with
  | zero =>
    intro V _ _ _ φ c
    calc _ ≤ 1 := Set.ncard_le_one_of_subsingleton _
      _ ≤ _ := Nat.one_le_pow _ _ (by norm_num)
  | succ H ih =>
    intro V _ _ _ φ c
    classical
    have ihS := ih V φ c
    by_cases hf : φ H = 0
    · have hsub : {s : Fin (H + 1) → SignType | ∃ x : V, ∀ i : Fin (H + 1),
            s i = SignType.sign (φ i x + c i)} ⊆
          (fun s : Fin H → SignType => Fin.snoc (α := fun _ => SignType) s (SignType.sign (c H))) ''
            {s : Fin H → SignType | ∃ x : V, ∀ i : Fin H, s i = SignType.sign (φ i x + c i)} := by
        rintro s' ⟨x, hx⟩
        refine ⟨fun i => s' i.castSucc, ⟨x, fun i => by simpa using hx i.castSucc⟩, ?_⟩
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [hx (Fin.last H), hf]
        · simp
      calc _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ _ := Set.ncard_image_le (Set.toFinite _)
        _ ≤ (3 * H + 1) ^ (Module.finrank ℝ V) := ihS
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
    · have hsurj : Function.Surjective (φ H) := LinearMap.surjective_of_ne_zero hf
      obtain ⟨x0, hx0⟩ := hsurj (-c H)
      have hrank : Module.finrank ℝ (LinearMap.ker (φ H)) + 1 = Module.finrank ℝ V := by
        have h1 := LinearMap.finrank_range_add_finrank_ker (φ H)
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at h1
        omega
      have ihK := ih (LinearMap.ker (φ H)) (fun i => (φ i).comp (LinearMap.ker (φ H)).subtype)
        (fun i => φ i x0 + c i)
      set S : Set (Fin H → SignType) :=
        {s : Fin H → SignType | ∃ x : V, ∀ i : Fin H, s i = SignType.sign (φ i x + c i)} with hS
      set SK : Set (Fin H → SignType) :=
        {s : Fin H → SignType | ∃ x : LinearMap.ker (φ H), ∀ i : Fin H,
          s i = SignType.sign (((φ i).comp (LinearMap.ker (φ H)).subtype) x + (φ i x0 + c i))}
        with hSK
      let g : (Fin H → SignType) → SignType := fun s =>
        if h : ∃ x : V, ∀ i : Fin H, s i = SignType.sign (φ i x + c i) then
          SignType.sign (φ H (Classical.choose h) + c H) else 0
      have hsub : {s : Fin (H + 1) → SignType | ∃ x : V, ∀ i : Fin (H + 1),
            s i = SignType.sign (φ i x + c i)} ⊆
          (fun s : Fin H → SignType => Fin.snoc (α := fun _ => SignType) s (g s)) '' S ∪
          ((fun s : Fin H → SignType => Fin.snoc (α := fun _ => SignType) s 0) '' SK ∪
          ((fun s : Fin H → SignType => Fin.snoc (α := fun _ => SignType) s 1) '' SK ∪
           (fun s : Fin H → SignType => Fin.snoc (α := fun _ => SignType) s (-1)) '' SK)) := by
        rintro s' ⟨x, hx⟩
        have hs : ∃ x : V, ∀ i : Fin H, s' i.castSucc = SignType.sign (φ i x + c i) :=
          ⟨x, fun i => by simpa using hx i.castSucc⟩
        have hsnoc : ∀ e : SignType, e = s' (Fin.last H) →
            Fin.snoc (α := fun _ => SignType) (fun i : Fin H => s' i.castSucc) e = s' := by
          intro e he
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [he]
          · simp
        by_cases hg : g (fun i : Fin H => s' i.castSucc) = s' (Fin.last H)
        · exact Or.inl ⟨_, hs, hsnoc _ hg⟩
        · right
          have hmem : (fun i : Fin H => s' i.castSucc) ∈ SK := by
            have hy := Classical.choose_spec hs
            set y := Classical.choose hs with hydef
            have hgy : g (fun i : Fin H => s' i.castSucc) = SignType.sign (φ H y + c H) := by
              simp only [g]; rw [dif_pos hs]
            have hxl : s' (Fin.last H) = SignType.sign (φ H x + c H) := by
              simpa using hx (Fin.last H)
            have hne : SignType.sign (φ H x + c H) ≠ SignType.sign (φ H y + c H) := by
              intro heq; apply hg; rw [hgy, hxl, heq]
            obtain ⟨t, ht0, ht1, htz⟩ := w14_AggCG_arrangement_faces_cross _ _ hne
            have hz : ∀ k : ℕ, φ k ((1 - t) • x + t • y - x0) + (φ k x0 + c k) =
                (1 - t) * (φ k x + c k) + t * (φ k y + c k) := by
              intro k; simp only [map_sub, map_add, map_smul, smul_eq_mul]; ring
            have hker : (1 - t) • x + t • y - x0 ∈ LinearMap.ker (φ H) := by
              rw [LinearMap.mem_ker]
              have := hz H
              rw [htz, hx0] at this
              linarith
            refine ⟨⟨_, hker⟩, fun i => ?_⟩
            show s' i.castSucc = SignType.sign (φ i ((1 - t) • x + t • y - x0) + (φ i x0 + c i))
            rw [hz i, w14_AggCG_arrangement_faces_convex _ _ t ?_ ht0 ht1]
            · simpa using hx i.castSucc
            · have h1 : s' i.castSucc = SignType.sign (φ i x + c i) := by simpa using hx i.castSucc
              rw [← h1, ← hy i]
          rcases hl : s' (Fin.last H) with _ | _ | _
          · exact Or.inl ⟨_, hmem, hsnoc _ hl.symm⟩
          · exact Or.inr (Or.inr ⟨_, hmem, hsnoc _ hl.symm⟩)
          · exact Or.inr (Or.inl ⟨_, hmem, hsnoc _ hl.symm⟩)
      have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
      have e0 := Set.ncard_union_le
        ((fun s : Fin H → SignType => Fin.snoc (α := fun _ => SignType) s (g s)) '' S)
        ((fun s : Fin H → SignType => Fin.snoc (α := fun _ => SignType) s 0) '' SK ∪
          ((fun s : Fin H → SignType => Fin.snoc (α := fun _ => SignType) s 1) '' SK ∪
           (fun s : Fin H → SignType => Fin.snoc (α := fun _ => SignType) s (-1)) '' SK))
      have e1 := Set.ncard_union_le
        ((fun s : Fin H → SignType => Fin.snoc (α := fun _ => SignType) s 0) '' SK)
          ((fun s : Fin H → SignType => Fin.snoc (α := fun _ => SignType) s 1) '' SK ∪
           (fun s : Fin H → SignType => Fin.snoc (α := fun _ => SignType) s (-1)) '' SK)
      have e2 := Set.ncard_union_le
          ((fun s : Fin H → SignType => Fin.snoc (α := fun _ => SignType) s 1) '' SK)
          ((fun s : Fin H → SignType => Fin.snoc (α := fun _ => SignType) s (-1)) '' SK)
      have i0 := Set.ncard_image_le (f := fun s : Fin H → SignType =>
        Fin.snoc (α := fun _ => SignType) s (g s)) (Set.toFinite S)
      have i1 := Set.ncard_image_le (f := fun s : Fin H → SignType =>
        Fin.snoc (α := fun _ => SignType) s 0) (Set.toFinite SK)
      have i2 := Set.ncard_image_le (f := fun s : Fin H → SignType =>
        Fin.snoc (α := fun _ => SignType) s 1) (Set.toFinite SK)
      have i3 := Set.ncard_image_le (f := fun s : Fin H → SignType =>
        Fin.snoc (α := fun _ => SignType) s (-1)) (Set.toFinite SK)
      rw [← hrank] at ihS ⊢
      have hp : (3 * H + 1) ^ Module.finrank ℝ (LinearMap.ker (φ H)) ≤
          (3 * (H + 1) + 1) ^ Module.finrank ℝ (LinearMap.ker (φ H)) :=
        Nat.pow_le_pow_left (by omega) _
      have hfin : (3 * H + 1) ^ (Module.finrank ℝ (LinearMap.ker (φ H)) + 1) +
          3 * (3 * H + 1) ^ Module.finrank ℝ (LinearMap.ker (φ H)) ≤
          (3 * (H + 1) + 1) ^ (Module.finrank ℝ (LinearMap.ker (φ H)) + 1) := by
        rw [pow_succ, pow_succ]
        nlinarith
      omega

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (m H : ℕ), 1 ≤ m → 1 ≤ H →
      ∀ (a : Fin H → Fin m → ℝ) (b : Fin H → ℝ),
        (({s : Fin H → SignType | ∃ x : Fin m → ℝ, ∀ i, s i = SignType.sign (∑ j, a i j * x j + b i)}).ncard : ℝ)
          ≤ (C * H) ^ m := by
  refine ⟨4, by norm_num, ?_⟩
  intro m H _ hH a b
  have key := w14_AggCG_arrangement_faces_aux H (Fin m → ℝ)
    (fun i => if h : i < H then ∑ j, a ⟨i, h⟩ j • LinearMap.proj j else 0)
    (fun i => if h : i < H then b ⟨i, h⟩ else 0)
  have hset : {s : Fin H → SignType | ∃ x : Fin m → ℝ, ∀ i, s i = SignType.sign (∑ j, a i j * x j + b i)}
      = {s : Fin H → SignType | ∃ x : Fin m → ℝ, ∀ i : Fin H, s i = SignType.sign
        ((fun i : ℕ => if h : i < H then ∑ j, a ⟨i, h⟩ j • (LinearMap.proj j : (Fin m → ℝ) →ₗ[ℝ] ℝ) else 0) i x +
          (fun i : ℕ => if h : i < H then b ⟨i, h⟩ else 0) i)} := by
    ext s
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun x => forall_congr' fun i => ?_
    simp [i.2]
  rw [hset]
  rw [Module.finrank_fin_fun] at key
  calc (_ : ℝ) ≤ ((3 * H + 1 : ℕ) : ℝ) ^ m := by exact_mod_cast key
    _ ≤ (4 * H) ^ m := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      have : (1 : ℝ) ≤ H := by exact_mod_cast hH
      linarith
