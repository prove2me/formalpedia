-- Prove2me | solution 2 for GroupIsoDepth.LowerBounds.lemma_5_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:34:07.58354+00:00
-- url     : https://prove2.me/submissions/853390f1-2563-4b60-a614-614566f2d9eb

import Mathlib
import Definitions.hex_d4.hex_60.Def_GroupIsoDepth_LowerBounds_RowCubes

set_option autoImplicit false

open GroupIsoDepth.LowerBounds

namespace P2M_07a7e320

open Module Submodule

lemma finrank_span_image_eq' {ι V K : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v : ι → V} {I : Finset ι} (hI : LinearIndepOn K v (I : Set ι)) :
    finrank K (span K (v '' (I : Set ι))) = I.card := by
  have := finrank_span_eq_card hI
  rw [← Set.image_eq_range] at this
  simpa using this

variable {F : Type*} [Field F] {k : ℕ}

lemma rank_eq_span (N : Matrix (Fin k) (Fin k) F) :
    N.rank = finrank F (span F (Set.range N)) := N.rank_eq_finrank_span_row

lemma rank_update_le (N : Matrix (Fin k) (Fin k) F) (j : Fin k) (v : Fin k → F) :
    (N.updateRow j v).rank ≤ N.rank + 1 := by
  rw [rank_eq_span, rank_eq_span]
  have h1 : span F (Set.range (N.updateRow j v)) ≤ span F (insert v (Set.range N)) := by
    apply span_mono
    rintro _ ⟨i, rfl⟩
    by_cases h : i = j
    · subst h; rw [Matrix.updateRow_self]; exact Set.mem_insert _ _
    · rw [Matrix.updateRow_ne h]
      exact Set.mem_insert_of_mem _ (Set.mem_range_self i)
  rw [span_insert] at h1
  have h2 : finrank F (span F ({v} : Set (Fin k → F))) ≤ 1 := by
    have := finrank_span_le_card (R := F) ({v} : Set (Fin k → F))
    simpa using this
  calc finrank F (span F (Set.range (N.updateRow j v)))
      ≤ finrank F (span F {v} ⊔ span F (Set.range N) : Submodule F (Fin k → F)) :=
        Submodule.finrank_mono h1
    _ ≤ finrank F (span F ({v} : Set (Fin k → F))) + finrank F (span F (Set.range N)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ finrank F (span F (Set.range N)) + 1 := by omega

omit [Field F] in
/-- the path from `X` to `Y`, replacing rows one at a time -/
def path (X Y : Matrix (Fin k) (Fin k) F) (t : ℕ) : Matrix (Fin k) (Fin k) F :=
  Matrix.of (fun i => if (i : ℕ) < t then Y i else X i)

omit [Field F] in
lemma path_apply (X Y : Matrix (Fin k) (Fin k) F) (t : ℕ) (i : Fin k) :
    path X Y t i = if (i : ℕ) < t then Y i else X i := rfl

omit [Field F] in
lemma path_zero (X Y : Matrix (Fin k) (Fin k) F) : path X Y 0 = X := by
  funext i; simp [path_apply]

omit [Field F] in
lemma path_k (X Y : Matrix (Fin k) (Fin k) F) : path X Y k = Y := by
  funext i; simp [path_apply, i.isLt]

omit [Field F] in
lemma path_succ (X Y : Matrix (Fin k) (Fin k) F) (t : ℕ) (ht : t < k) :
    path X Y (t + 1) = (path X Y t).updateRow ⟨t, ht⟩ (Y ⟨t, ht⟩) := by
  funext i
  by_cases h : i = ⟨t, ht⟩
  · subst h; rw [Matrix.updateRow_self, path_apply, if_pos (by simp)]
  · rw [Matrix.updateRow_ne h]
    have : (i : ℕ) ≠ t := fun h' => h (Fin.ext h')
    rw [path_apply, path_apply]
    by_cases h2 : (i : ℕ) < t
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

lemma path_mem {A : Fin k → AffineSubspace F (Fin k → F)} {X Y : Matrix (Fin k) (Fin k) F}
    (hX : X ∈ rowCube A) (hY : Y ∈ rowCube A) (t : ℕ) : path X Y t ∈ rowCube A := by
  intro i
  rw [path_apply]
  split_ifs
  · exact hY i
  · exact hX i

lemma ivt (f : ℕ → ℕ) (n r : ℕ) (hstep : ∀ t < n, f (t + 1) ≤ f t + 1) (h0 : f 0 ≤ r)
    (hn : r ≤ f n) : ∃ t ≤ n, f t = r := by
  induction n with
  | zero => exact ⟨0, le_refl _, le_antisymm h0 hn⟩
  | succ m ih =>
    by_cases hm : r ≤ f m
    · obtain ⟨t, ht, hft⟩ := ih (fun t ht => hstep t (by omega)) hm
      exact ⟨t, by omega, hft⟩
    · have := hstep m (by omega)
      exact ⟨m + 1, le_refl _, by omega⟩

lemma part1 (A : Fin k → AffineSubspace F (Fin k → F)) :
    ∀ X ∈ rowCube A, ∀ Y ∈ rowCube A, ∀ r : ℕ, X.rank ≤ r → r ≤ Y.rank →
      ∃ Z ∈ rowCube A, Z.rank = r := by
  intro X hX Y hY r h1 h2
  obtain ⟨t, -, ht⟩ := ivt (fun t => (path X Y t).rank) k r (fun t ht => by
      show (path X Y (t + 1)).rank ≤ (path X Y t).rank + 1
      rw [path_succ X Y t ht]
      exact rank_update_le _ _ _) (by simpa [path_zero] using h1) (by simpa [path_k] using h2)
  exact ⟨path X Y t, path_mem hX hY t, ht⟩

lemma mem_update {A : Fin k → AffineSubspace F (Fin k → F)} {N : Matrix (Fin k) (Fin k) F}
    (hN : N ∈ rowCube A) (j : Fin k) {d : Fin k → F} (hd : d ∈ (A j).direction) :
    N.updateRow j (N j + d) ∈ rowCube A := by
  intro i
  by_cases h : i = j
  · subst h
    rw [Matrix.updateRow_self]
    have := AffineSubspace.vadd_mem_of_mem_direction hd (hN i)
    rwa [vadd_eq_add, add_comm] at this
  · rw [Matrix.updateRow_ne h]; exact hN i

lemma finrank_span_image_eq {N : Matrix (Fin k) (Fin k) F} {I : Finset (Fin k)}
    (hI : LinearIndepOn F N (I : Set (Fin k))) :
    finrank F (span F (N '' (I : Set (Fin k)))) = I.card :=
  finrank_span_image_eq' (v := (N : Fin k → Fin k → F)) hI

lemma SE {A : Fin k → AffineSubspace F (Fin k → F)} {s : ℕ}
    (hmax : ∀ X ∈ rowCube A, X.rank ≤ s) {N : Matrix (Fin k) (Fin k) F} (hN : N ∈ rowCube A)
    {I : Finset (Fin k)} (hI : LinearIndepOn F N (I : Set (Fin k))) (hcard : I.card = s)
    {j : Fin k} (hj : j ∉ I) {d : Fin k → F} (hd : d ∈ (A j).direction) :
    N j + d ∈ span F (N '' (I : Set (Fin k))) := by
  have hN'mem : N.updateRow j (N j + d) ∈ rowCube A := mem_update hN j hd
  have himg : (N.updateRow j (N j + d) : Fin k → Fin k → F) '' (I : Set (Fin k)) =
      (N : Fin k → Fin k → F) '' (I : Set (Fin k)) := by
    apply Set.image_congr
    intro i hi
    rw [Matrix.updateRow_ne]
    rintro rfl; exact hj hi
  have hle : span F ((N : Fin k → Fin k → F) '' (I : Set (Fin k))) ≤
      span F (Set.range (N.updateRow j (N j + d))) := by
    rw [← himg]; exact span_mono (Set.image_subset_range _ _)
  have heq : span F ((N : Fin k → Fin k → F) '' (I : Set (Fin k))) =
      span F (Set.range (N.updateRow j (N j + d))) := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [finrank_span_image_eq hI, hcard, ← rank_eq_span]
    exact hmax _ hN'mem
  show N j + d ∈ span F ((N : Fin k → Fin k → F) '' (I : Set (Fin k)))
  rw [heq]
  have hmem : N.updateRow j (N j + d) j ∈ span F (Set.range (N.updateRow j (N j + d))) :=
    subset_span ⟨j, rfl⟩
  rwa [Matrix.updateRow_self] at hmem

lemma SE' {A : Fin k → AffineSubspace F (Fin k → F)} {s : ℕ}
    (hmax : ∀ X ∈ rowCube A, X.rank ≤ s) {N : Matrix (Fin k) (Fin k) F} (hN : N ∈ rowCube A)
    {I : Finset (Fin k)} (hI : LinearIndepOn F N (I : Set (Fin k))) (hcard : I.card = s)
    {j : Fin k} (hj : j ∉ I) : (A j).direction ≤ span F (N '' (I : Set (Fin k))) := by
  intro d hd
  have h1 := SE hmax hN hI hcard hj hd
  have h0 := SE hmax hN hI hcard hj (zero_mem _)
  rw [add_zero] at h0
  have := sub_mem h1 h0
  simpa using this


lemma dir_le (A : Fin k → AffineSubspace F (Fin k → F)) :
    finrank F (affineSpan F (rowCube A)).direction ≤ ∑ i, finrank F (A i).direction := by
  let W : Submodule F (Matrix (Fin k) (Fin k) F) :=
    { carrier := {Δ | ∀ i, Δ i ∈ (A i).direction}
      add_mem' := fun ha hb i => add_mem (ha i) (hb i)
      zero_mem' := fun i => zero_mem _
      smul_mem' := fun c Δ h i => smul_mem _ c (h i) }
  have h1 : (affineSpan F (rowCube A)).direction ≤ W := by
    rw [direction_affineSpan, vectorSpan_def, span_le]
    rintro _ ⟨M, hM, N, hN, rfl⟩
    intro i
    exact AffineSubspace.vsub_mem_direction (hM i) (hN i)
  have h2 : finrank F W ≤ ∑ i, finrank F (A i).direction := by
    let φ : W →ₗ[F] ((i : Fin k) → (A i).direction) :=
      LinearMap.pi (fun i => LinearMap.codRestrict (A i).direction
        ((LinearMap.proj i : (Fin k → Fin k → F) →ₗ[F] (Fin k → F)).comp
          (W.subtype : W →ₗ[F] (Fin k → Fin k → F))) (fun Δ => Δ.2 i))
    have hφ : Function.Injective φ := by
      intro a b hab
      apply Subtype.ext
      funext i
      have := congrFun hab i
      exact congrArg Subtype.val this
    have := LinearMap.finrank_le_finrank_of_injective hφ
    rwa [Module.finrank_pi_fintype] at this
  exact (Submodule.finrank_mono h1).trans h2


lemma arith (g e c t s k : ℕ) (h1 : g + e = c) (h2 : c = s) (h3 : k = c + t) :
    g * s + e * k + (k - c) * g ≤ k * s := by
  subst h3; subst h2; subst h1
  rw [Nat.add_sub_cancel_left]
  nlinarith

lemma dim_bound (A : Fin k → AffineSubspace F (Fin k → F)) (s : ℕ)
    (hmax : ∀ X ∈ rowCube A, X.rank ≤ s) (M : Matrix (Fin k) (Fin k) F) (hM : M ∈ rowCube A)
    (hMs : M.rank = s) :
    ∑ i, finrank F (A i).direction ≤ k * s := by
  classical
  obtain ⟨b, -, -, hspan, hli⟩ := exists_linearIndepOn_extension (K := F)
    (v := (M : Fin k → Fin k → F)) (linearIndepOn_empty F _) (Set.empty_subset Set.univ)
  set I : Finset (Fin k) := b.toFinset with hIdef
  have hIb : (I : Set (Fin k)) = b := Set.coe_toFinset b
  rw [← hIb] at hspan hli
  set R := span F ((M : Fin k → Fin k → F) '' (I : Set (Fin k))) with hRdef
  have hR : R = span F (Set.range M) := by
    apply le_antisymm
    · exact span_mono (Set.image_subset_range _ _)
    · rw [span_le]
      rintro _ ⟨i, rfl⟩
      exact hspan ⟨i, Set.mem_univ i, rfl⟩
  have hcard : I.card = s := by
    rw [← finrank_span_image_eq hli, ← hMs, rank_eq_span, ← hR]
  have hIk : I.card ≤ k := by
    have := Finset.card_le_univ I; simpa using this
  set E := I.filter (fun i => ¬ (A i).direction ≤ R) with hEdef
  set G := I.filter (fun i => (A i).direction ≤ R) with hGdef
  have hEG : G.card + E.card = I.card := Finset.card_filter_add_card_filter_not _
  -- key claim for rows outside `I`
  have hJ : ∀ j ∉ I, (A j).direction ≤ span F ((M : Fin k → Fin k → F) '' (G : Set (Fin k))) := by
    intro j hj x hx
    have hxR : x ∈ R := SE' hmax hM hli hcard hj hx
    have hxE : ∀ i ∈ E, x ∈ span F ((M : Fin k → Fin k → F) ''
        ((I.erase i : Finset (Fin k)) : Set (Fin k))) := by
      intro i hiE
      obtain ⟨hiI, hiR⟩ := Finset.mem_filter.mp hiE
      obtain ⟨d, hdD, hdR⟩ := SetLike.not_le_iff_exists.mp hiR
      have hNmem : M.updateRow i (M i + d) ∈ rowCube A := mem_update hM i hdD
      have hNI' : (M.updateRow i (M i + d) : Fin k → Fin k → F) ''
          ((I.erase i : Finset (Fin k)) : Set (Fin k)) =
          (M : Fin k → Fin k → F) '' ((I.erase i : Finset (Fin k)) : Set (Fin k)) := by
        apply Set.image_congr
        intro l hl
        rw [Matrix.updateRow_ne]
        rintro rfl
        simp at hl
      have hIins : (I : Set (Fin k)) = insert i ((I.erase i : Finset (Fin k)) : Set (Fin k)) := by
        rw [Finset.coe_erase, Set.insert_diff_singleton,
          Set.insert_eq_of_mem (Finset.mem_coe.mpr hiI)]
      have hMiR : M i ∈ R := subset_span ⟨i, Finset.mem_coe.mpr hiI, rfl⟩
      have hsub : span F ((M : Fin k → Fin k → F) ''
          ((I.erase i : Finset (Fin k)) : Set (Fin k))) ≤ R := by
        apply span_mono
        apply Set.image_mono
        rw [Finset.coe_erase]
        exact Set.diff_subset
      have hNi_notin : M i + d ∉ R := fun h => hdR (by simpa using sub_mem h hMiR)
      have hliN : LinearIndepOn F (M.updateRow i (M i + d) : Fin k → Fin k → F)
          (I : Set (Fin k)) := by
        have key : LinearIndepOn F (M.updateRow i (M i + d) : Fin k → Fin k → F)
            (insert i ((I.erase i : Finset (Fin k)) : Set (Fin k))) := by
          refine (linearIndepOn_insert (by simp)).mpr ⟨?_, ?_⟩
          · have h' : LinearIndepOn F (M : Fin k → Fin k → F)
                ((I.erase i : Finset (Fin k)) : Set (Fin k)) := by
              apply hli.mono
              rw [Finset.coe_erase]
              exact Set.diff_subset
            refine h'.congr ?_
            intro l hl
            show M l = M.updateRow i (M i + d) l
            rw [Matrix.updateRow_ne]
            rintro rfl; simp at hl
          · rw [hNI']
            show M.updateRow i (M i + d) i ∉ _
            rw [Matrix.updateRow_self]
            exact fun h => hNi_notin (hsub h)
        rwa [← hIins] at key
      have hxN : x ∈ span F ((M.updateRow i (M i + d) : Fin k → Fin k → F) '' (I : Set (Fin k))) :=
        SE' hmax hNmem hliN hcard hj hx
      have himg_ins : (M.updateRow i (M i + d) : Fin k → Fin k → F) ''
          insert i ((I.erase i : Finset (Fin k)) : Set (Fin k)) =
          insert ((M.updateRow i (M i + d) : Fin k → Fin k → F) i)
            ((M.updateRow i (M i + d) : Fin k → Fin k → F) ''
              ((I.erase i : Finset (Fin k)) : Set (Fin k))) := Set.image_insert_eq
      rw [hIins, himg_ins, hNI', Submodule.mem_span_insert] at hxN
      obtain ⟨a, z, hz, hxz⟩ := hxN
      have hNi : (M.updateRow i (M i + d) : Fin k → Fin k → F) i = M i + d :=
        Matrix.updateRow_self
      rw [hNi] at hxz
      by_cases ha : a = 0
      · rw [hxz, ha, zero_smul, zero_add]; exact hz
      · exfalso
        have h3 : a • (M i + d) ∈ R := by
          have h4 : a • (M i + d) = x - z := by rw [hxz]; abel
          rw [h4]
          exact sub_mem hxR (hsub hz)
        apply hNi_notin
        have := smul_mem R a⁻¹ h3
        rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
    -- coefficient argument
    obtain ⟨l, hl, hlx⟩ := (Finsupp.mem_span_image_iff_linearCombination F).mp hxR
    refine (Finsupp.mem_span_image_iff_linearCombination F).mpr ⟨l, ?_, hlx⟩
    rw [Finsupp.mem_supported]
    intro m hm
    have hmI : m ∈ (I : Set (Fin k)) := (Finsupp.mem_supported F l).mp hl hm
    have hmI' : m ∈ I := Finset.mem_coe.mp hmI
    by_contra hmG
    have hmE : m ∈ E := Finset.mem_filter.mpr ⟨hmI', fun h =>
      hmG (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmI', h⟩))⟩
    obtain ⟨l', hl', hl'x⟩ := (Finsupp.mem_span_image_iff_linearCombination F).mp (hxE m hmE)
    have hll' : l = l' := by
      have hsupp : l' ∈ Finsupp.supported F F (I : Set (Fin k)) := by
        refine Finsupp.supported_mono ?_ hl'
        rw [Finset.coe_erase]
        exact Set.diff_subset
      have h0 := (linearIndepOn_iff.mp hli) (l - l') (sub_mem hl hsupp)
        (by rw [map_sub, hlx, hl'x, sub_self])
      exact sub_eq_zero.mp h0
    have : l' m = 0 := by
      by_contra h
      have := (Finsupp.mem_supported F l').mp hl'
        (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr h))
      simp at this
    exact (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hm)) (by rw [hll']; exact this)
  have hGcard : ∀ j ∉ I, finrank F (A j).direction ≤ G.card := by
    intro j hj
    calc finrank F (A j).direction
        ≤ finrank F (span F ((M : Fin k → Fin k → F) '' (G : Set (Fin k)))) :=
          Submodule.finrank_mono (hJ j hj)
      _ ≤ G.card := (finrank_span_image_eq (hli.mono (Finset.coe_subset.mpr
          (Finset.filter_subset (fun i => (A i).direction ≤ R) I)))).le
  have hGb : ∀ i ∈ G, finrank F (A i).direction ≤ s := by
    intro i hi
    calc _ ≤ finrank F R := Submodule.finrank_mono (Finset.mem_filter.mp hi).2
      _ = s := by rw [hRdef, finrank_span_image_eq hli, hcard]
  have hEb : ∀ i, finrank F (A i).direction ≤ k := fun i =>
    (Submodule.finrank_le _).trans (by simp)
  have hs1 : ∑ i ∈ G, finrank F (A i).direction ≤ G.card * s := by
    have := Finset.sum_le_card_nsmul G _ s hGb; simpa using this
  have hs2 : ∑ i ∈ E, finrank F (A i).direction ≤ E.card * k := by
    have := Finset.sum_le_card_nsmul E _ k (fun i _ => hEb i); simpa using this
  have hs3 : ∑ i ∈ Iᶜ, finrank F (A i).direction ≤ (k - I.card) * G.card := by
    have := Finset.sum_le_card_nsmul Iᶜ _ G.card (fun i hi => hGcard i (Finset.mem_compl.mp hi))
    simpa [Finset.card_compl] using this
  have hsplit : ∑ i, finrank F (A i).direction =
      ∑ i ∈ G, finrank F (A i).direction + ∑ i ∈ E, finrank F (A i).direction +
        ∑ i ∈ Iᶜ, finrank F (A i).direction := by
    rw [← Finset.sum_add_sum_compl I, hGdef, hEdef,
      Finset.sum_filter_add_sum_filter_not I (fun i => (A i).direction ≤ R)]
  rw [hsplit]
  calc _ ≤ G.card * s + E.card * k + (k - I.card) * G.card :=
        add_le_add (add_le_add hs1 hs2) hs3
    _ ≤ k * s := arith G.card E.card I.card (k - I.card) s k hEG hcard (by omega)

end P2M_07a7e320

open P2M_07a7e320 in
theorem solution {F : Type*} [Field F] (k : ℕ) (A : Fin k → AffineSubspace F (Fin k → F)) :
    (∀ X ∈ rowCube A, ∀ Y ∈ rowCube A, ∀ r : ℕ, X.rank ≤ r → r ≤ Y.rank →
      ∃ Z ∈ rowCube A, Z.rank = r) ∧
    (∀ s : ℕ, (∃ X ∈ rowCube A, X.rank = s) → (∀ X ∈ rowCube A, X.rank ≠ s + 1) →
      (∀ X ∈ rowCube A, X.rank ≤ s) ∧
        Module.finrank F (affineSpan F (rowCube A)).direction ≤ k * s) := by
  refine ⟨part1 A, ?_⟩
  rintro s ⟨X₀, hX₀, hX₀s⟩ hno
  have hmax : ∀ X ∈ rowCube A, X.rank ≤ s := by
    intro X hX
    by_contra h
    push Not at h
    obtain ⟨Z, hZ, hZr⟩ := part1 A X₀ hX₀ X hX (s + 1) (by omega) h
    exact hno Z hZ hZr
  exact ⟨hmax, (dir_le A).trans (dim_bound A s hmax X₀ hX₀ hX₀s)⟩
