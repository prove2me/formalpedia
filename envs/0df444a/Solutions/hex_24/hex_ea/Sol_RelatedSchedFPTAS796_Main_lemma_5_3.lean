-- Prove2me | solution 1 for RelatedSchedFPTAS796.Main.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T09:16:41.180157+00:00
-- url     : https://prove2.me/submissions/2d913a6c-4a5f-4e79-bca1-57106c676746

import Definitions.hex_f4.hex_20.Def_RelatedSchedFPTAS796_Main_Problems

namespace RelatedSchedFPTAS796.Main

private theorem prefix_reaches_threshold {α : Type*} (weight : α → ℝ) (step : ℝ)
    (hstep : 0 ≤ step) (jobs : List α) (hjobs : ∀ j ∈ jobs, 0 ≤ weight j ∧ weight j ≤ step)
    (threshold : ℝ) (hthreshold : 0 ≤ threshold) (hmass : threshold ≤ (jobs.map weight).sum) :
    ∃ taken rest : List α,
      jobs = taken ++ rest ∧ threshold ≤ (taken.map weight).sum ∧ (taken.map weight).sum ≤ threshold + step := by
  induction jobs generalizing threshold with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hmass
    exact ⟨[], [], rfl, by simpa using hmass, by simpa using add_nonneg hthreshold hstep⟩
  | cons j tail ih =>
    have hj := hjobs j (by simp)
    by_cases h : threshold ≤ weight j
    · refine ⟨[j], tail, rfl, by simpa using h, ?_⟩
      simpa using hj.2.trans (le_add_of_nonneg_left hthreshold)
    · have ht : 0 ≤ threshold - weight j := by linarith
      have hm : threshold - weight j ≤ (tail.map weight).sum := by
        simp only [List.map_cons, List.sum_cons] at hmass
        linarith
      obtain ⟨taken, rest, hr, hlo, hhi⟩ :=
        ih (fun x hx => hjobs x (List.mem_cons_of_mem j hx)) (threshold - weight j) ht hm
      refine ⟨j :: taken, rest, congrArg (List.cons j) hr, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        linarith
      · simp only [List.map_cons, List.sum_cons]
        linarith

private theorem prefix_within_upper {α : Type*} (weight : α → ℝ) (step : ℝ)
    (hstep : 0 ≤ step) (jobs : List α) (hjobs : ∀ j ∈ jobs, 0 ≤ weight j ∧ weight j ≤ step)
    (upper : ℝ) (hupper : 0 ≤ upper) (hmass : upper ≤ (jobs.map weight).sum) :
    ∃ taken rest : List α,
      jobs = taken ++ rest ∧ upper - step ≤ (taken.map weight).sum ∧ (taken.map weight).sum ≤ upper := by
  by_cases h : upper ≤ step
  · exact ⟨[], jobs, rfl, by simpa using sub_nonpos.mpr h, by simpa using hupper⟩
  · obtain ⟨taken, rest, he, hlo, hhi⟩ := prefix_reaches_threshold weight step hstep jobs hjobs
      (upper - step) (by linarith) (by linarith)
    exact ⟨taken, rest, he, hlo, hhi.trans_eq (by ring)⟩

private theorem prefixes_cover_interval {α : Type*} (weight : α → ℝ)
    (jobs : List α) (origin width : ℝ)
    (hjobs : ∀ j ∈ jobs, 0 ≤ weight j ∧ weight j ≤ width)
    (x : ℝ) (hx : origin ≤ x) (hx' : x ≤ origin + width + (jobs.map weight).sum) :
    ∃ n ≤ jobs.length,
      origin + ((jobs.take n).map weight).sum ≤ x ∧
        x ≤ origin + ((jobs.take n).map weight).sum + width := by
  induction jobs generalizing origin with
  | nil =>
    exact ⟨0, by simp, by simpa using hx, by simpa using hx'⟩
  | cons j tail ih =>
    by_cases h : x ≤ origin + width
    · exact ⟨0, Nat.zero_le _, by simpa using hx, by simpa using h⟩
    · have hj := hjobs j (by simp)
      have hx₁ : origin + weight j ≤ x := by linarith
      have hx₂ : x ≤ (origin + weight j) + width + (tail.map weight).sum := by
        simp only [List.map_cons, List.sum_cons] at hx'
        linarith
      obtain ⟨n, hn, hlo, hhi⟩ := ih (origin + weight j)
        (fun k hk => hjobs k (List.mem_cons_of_mem j hk)) hx₁ hx₂
      refine ⟨n + 1, by simpa only [List.length_cons] using Nat.succ_le_succ hn, ?_, ?_⟩
      · simpa only [List.take_succ_cons, List.map_cons, List.sum_cons, add_assoc] using hlo
      · simpa only [List.take_succ_cons, List.map_cons, List.sum_cons, add_assoc] using hhi

private theorem round_down_in_grid (origin step x : ℝ) (length : ℕ)
    (hstep : 0 < step) (hx₀ : origin ≤ x) (hx₁ : x ≤ origin + length * step) :
    ∃ n ≤ length, origin + n * step ≤ x ∧ x < origin + n * step + step := by
  let y := (x - origin) / step
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hx₀) hstep.le
  have hyle : y ≤ (length : ℝ) := (div_le_iff₀ hstep).mpr (by linarith)
  let n := ⌊y⌋₊
  have hn : (n : ℝ) ≤ y := Nat.floor_le hy
  have hn' : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
  refine ⟨n, by exact_mod_cast hn.trans hyle, ?_, ?_⟩
  · have h := (le_div_iff₀ hstep).mp hn
    linarith
  · have h := (div_lt_iff₀ hstep).mp hn'
    linarith


private theorem split_groups_by_upper {α : Type*} (weight : α → ℝ) (step : ℝ)
    (hstep : 0 ≤ step) (jobs : List α) (hjobs : ∀ j ∈ jobs, 0 ≤ weight j ∧ weight j ≤ step)
    (targets : List ℝ) (htargets : ∀ u ∈ targets, 0 ≤ u)
    (hmass : targets.sum ≤ (jobs.map weight).sum) :
    ∃ groups : List (List α), ∃ rest : List α, jobs = groups.flatten ++ rest ∧
      List.Forall₂ (fun u g => u - step ≤ (g.map weight).sum ∧ (g.map weight).sum ≤ u) targets groups := by
  induction targets generalizing jobs with
  | nil => exact ⟨[], jobs, rfl, List.Forall₂.nil⟩
  | cons u tail ih =>
    have hu : 0 ≤ u := htargets u (by simp)
    have hnonneg : 0 ≤ tail.sum :=
      List.sum_nonneg fun y hy => htargets y (List.mem_cons_of_mem u hy)
    have hstart : u ≤ (jobs.map weight).sum := by
      simp only [List.sum_cons] at hmass
      linarith
    obtain ⟨g, jobs', he, hg₁, hg₂⟩ := prefix_within_upper weight step hstep jobs hjobs u hu hstart
    have hmass' : tail.sum ≤ (jobs'.map weight).sum := by
      rw [he, List.map_append, List.sum_append, List.sum_cons] at hmass
      linarith
    have hjobs' : ∀ j ∈ jobs', 0 ≤ weight j ∧ weight j ≤ step := by
      intro j hj
      exact hjobs j (he.symm ▸ List.mem_append_right g hj)
    obtain ⟨groups, rest, hr, hgroups⟩ :=
      ih jobs' hjobs' (fun t ht => htargets t (List.mem_cons_of_mem u ht)) hmass'
    refine ⟨g :: groups, rest, ?_, List.Forall₂.cons ⟨hg₁, hg₂⟩ hgroups⟩
    simp only [List.flatten_cons, List.append_assoc]
    exact he.trans (congrArg (g ++ ·) hr)

private theorem grid_with_prefixes_covers {d : ℕ} (ε : ℝ) (κ : Fin d → ℝ)
    (G : Set (Fin d → ℝ)) (hG : IsKappaGrid ε κ G)
    (groups : Fin d → List ℝ) (jobMax : ℝ) (hjMax : jobMax ≤ 2 / ε - 1)
    (hjobs : ∀ i x, x ∈ groups i → 0 ≤ x ∧ x ≤ jobMax)
    (upper x : Fin d → ℝ) (hgroups : ∀ i, upper i - jobMax ≤ (groups i).sum)
    (hx₀ : ∀ i, κ i / ε ≤ x i) (hx₁ : ∀ i, x i ≤ upper i) :
    ∃ g ∈ G, ∃ count : Fin d → ℕ, (∀ i, count i ≤ (groups i).length) ∧
      ∀ i, 0 ≤ x i - (g i + ((groups i).take (count i)).sum) ∧
        x i - (g i + ((groups i).take (count i)).sum) < κ i := by
  obtain ⟨s, δ, N, hgrid, rfl⟩ := hG
  have hprefix (i : Fin d) : ∃ n ≤ (groups i).length,
      s i + ((groups i).take n).sum ≤ x i ∧
        x i ≤ s i + ((groups i).take n).sum + N i * δ i := by
    have h := hgrid i
    have hwidth : 0 ≤ (N i : ℝ) * δ i := mul_nonneg (Nat.cast_nonneg _) h.1.le
    have hlo : s i ≤ x i := by linarith [hx₀ i, h.2.2.2.1]
    have hhi : x i ≤ s i + (N i : ℝ) * δ i + (groups i).sum := by
      linarith [hx₁ i, hgroups i, h.2.2.1, h.2.2.2.2]
    have hj (t : ℝ) (ht : t ∈ groups i) : 0 ≤ id t ∧ id t ≤ (N i : ℝ) * δ i :=
      ⟨(hjobs i t ht).1, ((hjobs i t ht).2.trans hjMax).trans h.2.2.2.2⟩
    simpa only [List.map_id] using prefixes_cover_interval id (groups i) (s i)
      ((N i : ℝ) * δ i) hj (x i) hlo (by simpa only [List.map_id] using hhi)
  choose count hcount hleft hright using hprefix
  have hrnd (i : Fin d) : ∃ z ≤ N i,
      s i + z * δ i ≤ x i - ((groups i).take (count i)).sum ∧
      x i - ((groups i).take (count i)).sum < s i + z * δ i + δ i := by
    exact round_down_in_grid (s i) (δ i) _ (N i) (hgrid i).1
      (by linarith [hleft i]) (by linarith [hright i])
  choose z hz hbelow habove using hrnd
  refine ⟨fun i => s i + z i * δ i, ⟨z, hz, rfl⟩, count, hcount, ?_⟩
  intro i
  constructor
  · linarith [hbelow i]
  · linarith [habove i, (hgrid i).2.1]

private theorem disjoint_partial_profiles_add {n d : ℕ} (w : Fin n → ℝ)
    (T U : Finset (Fin n)) (hdisj : Disjoint T U) (x y : Fin d → ℝ)
    (hx : x ∈ partialProfilesOn d w T) (hy : y ∈ partialProfilesOn d w U) :
    x + y ∈ partialProfilesOn d w (T ∪ U) := by
  classical
  obtain ⟨σ, hσ, rfl⟩ := hx
  obtain ⟨τ, hτ, rfl⟩ := hy
  let ρ (j : Fin n) := if j ∈ T then σ j else τ j
  refine ⟨ρ, ?_, ?_⟩
  · intro j hj
    have hT : j ∉ T := fun h => hj (Finset.mem_union_left _ h)
    have hU : j ∉ U := fun h => hj (Finset.mem_union_right _ h)
    simp [ρ, hT, hτ j hU]
  · ext i
    simp only [Pi.add_apply, partialProfile, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ T
    · have hjU : j ∉ U := fun h => Finset.disjoint_left.mp hdisj hj h
      simp [ρ, hj, hτ j hjU]
    · simp [ρ, hj, hσ j hj]


private def prefixLoad {n d : ℕ} (w : Fin n → ℝ) (groups : Fin d → List (Fin n))
    (count : Fin d → ℕ) (i : Fin d) : ℝ := (((groups i).take (count i)).map w).sum

private theorem prefixLoad_feasible {n d : ℕ} (w : Fin n → ℝ)
    (groups : Fin d → List (Fin n)) (count : Fin d → ℕ) (U : Finset (Fin n))
    (hU : ∀ i j, j ∈ groups i → j ∈ U)
    (hnodup : ∀ i, (groups i).Nodup)
    (hdisj : ∀ i k, i ≠ k → (groups i).Disjoint (groups k)) :
    prefixLoad w groups count ∈ partialProfilesOn d w U := by
  classical
  let chosen (i : Fin d) := (groups i).take (count i)
  let has (j : Fin n) := ∃ i : Fin d, j ∈ chosen i
  let assign (j : Fin n) : Option (Fin d) := if hj : has j then some hj.choose else none
  have hsub (i : Fin d) {j : Fin n} (hj : j ∈ chosen i) : j ∈ groups i :=
    List.mem_of_mem_take hj
  have he (i : Fin d) (j : Fin n) : assign j = some i ↔ j ∈ chosen i := by
    change (if h : has j then some h.choose else none) = some i ↔ j ∈ chosen i
    by_cases hj : has j
    · rw [dif_pos hj, Option.some.injEq]
      constructor
      · intro h
        exact h ▸ hj.choose_spec
      · intro hi
        by_contra hne
        exact hdisj hj.choose i hne (hsub hj.choose hj.choose_spec) (hsub i hi)
    · rw [dif_neg hj]
      constructor
      · intro hh
        cases hh
      · intro hh
        exact (hj ⟨i, hh⟩).elim
  refine ⟨assign, ?_, ?_⟩
  · intro j hj
    apply dif_neg
    rintro ⟨i, hi⟩
    exact hj (hU i j (hsub i hi))
  · funext i
    have hfilter : Finset.univ.filter (fun j => assign j = some i) = (chosen i).toFinset := by
      ext j
      simp [he]
    rw [partialProfile, hfilter]
    exact (List.sum_toFinset w ((hnodup i).sublist (List.take_sublist _ _))).symm

private theorem mass_left_after_certificate (d total used target : ℝ)
    (hd : 0 < d) (hmass : (d + 1) / d * target ≤ total)
    (hused : used ≤ total / (2 * d + 2)) :
    (2 * d + 1) / (2 * d) * target ≤ total - used := by
  have hfac : 0 ≤ (2 * d + 1) / (2 * d + 2) := by positivity
  calc
    _ = ((2 * d + 1) / (2 * d + 2)) * ((d + 1) / d * target) := by field_simp
    _ ≤ ((2 * d + 1) / (2 * d + 2)) * total := mul_le_mul_of_nonneg_left hmass hfac
    _ = total - total / (2 * d + 2) := by
      field_simp
      ring
    _ ≤ _ := sub_le_sub_left hused total

private theorem greedy_groups {n d : ℕ} (w : Fin n → ℝ) (U : Finset (Fin n))
    (step : ℝ) (hstep : 0 ≤ step) (hjobs : ∀ j ∈ U, 0 ≤ w j ∧ w j ≤ step)
    (upper : Fin d → ℝ) (hupper : ∀ i, 0 ≤ upper i)
    (hmass : (∑ i, upper i) ≤ totalOn w U) :
    ∃ groups : Fin d → List (Fin n),
      (∀ i j, j ∈ groups i → j ∈ U) ∧ (∀ i, (groups i).Nodup) ∧
      (∀ i k, i ≠ k → (groups i).Disjoint (groups k)) ∧
      ∀ i, upper i - step ≤ ((groups i).map w).sum ∧ ((groups i).map w).sum ≤ upper i := by
  classical
  let targets := List.ofFn upper
  let jobs := U.toList
  have htgt : ∀ t ∈ targets, 0 ≤ t := by
    intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact hupper i
  have hmass' : targets.sum ≤ (jobs.map w).sum := by
    have hsum : (jobs.map w).sum = totalOn w U := by
      simpa only [jobs, Finset.toList_toFinset, totalOn] using
        (List.sum_toFinset w U.nodup_toList).symm
    rw [hsum]
    simpa only [targets, List.sum_ofFn] using hmass
  obtain ⟨blocks, rest, heq, hrel⟩ := split_groups_by_upper w step hstep jobs
    (fun j hj => hjobs j (Finset.mem_toList.mp hj)) targets htgt hmass'
  have hlength : blocks.length = d := by
    have hh := hrel.length_eq.symm
    simpa only [targets, List.length_ofFn] using hh
  let ib (i : Fin d) : Fin blocks.length := ⟨i.val, hlength.symm ▸ i.isLt⟩
  let group (i : Fin d) := blocks.get (ib i)
  have hindex (i : Fin d) : group i ∈ blocks := List.get_mem blocks _
  have hf : blocks.flatten.Nodup := by
    have h := U.nodup_toList
    change jobs.Nodup at h
    rw [heq] at h
    exact h.of_append_left
  obtain ⟨hn, hp⟩ := List.nodup_flatten.mp hf
  refine ⟨group, ?_, fun i => hn _ (hindex i), ?_, ?_⟩
  · intro i j hj
    have hm : j ∈ blocks.flatten := List.mem_flatten.mpr ⟨group i, hindex i, hj⟩
    apply Finset.mem_toList.mp
    change j ∈ jobs
    rw [heq]
    exact List.mem_append_left _ hm
  · intro i k hne
    have hidx : i.val ≠ k.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hidx with hik | hki
    · exact List.pairwise_iff_getElem.mp hp i.val k.val (ib i).isLt (ib k).isLt hik
    · exact (List.pairwise_iff_getElem.mp hp k.val i.val (ib k).isLt (ib i).isLt hki).symm
  · intro i
    have hi : i.val < targets.length := by simpa only [targets, List.length_ofFn] using i.isLt
    have h := hrel.get hi (ib i).isLt
    simpa only [targets, group, List.get_eq_getElem, List.getElem_ofFn] using h


private theorem sum_jobsOf (J : List ℕ) : totalOn (jobsOf J) Finset.univ = (J.sum : ℝ) := by
  induction J with
  | nil => simp [totalOn]
  | cons j J ih =>
    have h := congrArg (fun x : ℝ => (j : ℝ) + x) ih
    simp [totalOn, jobsOf, Fin.sum_univ_succ] at h ⊢

private noncomputable def certificateUpper {d : ℕ} (ℓ : ℕ) (κ : Fin d → ℚ) (i : Fin d) : ℝ :=
  (2 * (d : ℝ) + 1) * (κ i : ℝ) / (2 * (d : ℝ) * epsOf ℓ)

private theorem certificate_remaining_mass {d ℓ : ℕ} (hd : 1 ≤ d) (J : List ℕ)
    (κ : Fin d → ℚ) (T : Finset (Fin J.length))
    (hJ : ((d : ℚ) + 1) / d * ((∑ i, κ i) * 2 ^ ℓ) ≤ (J.sum : ℚ))
    (hT : totalOn (jobsOf J) T ≤ totalOn (jobsOf J) Finset.univ / (2 * d + 2)) :
    (∑ i, certificateUpper ℓ κ i) ≤ totalOn (jobsOf J) (Finset.univ \ T) := by
  classical
  let W := totalOn (jobsOf J) Finset.univ
  let R := totalOn (jobsOf J) T
  let V : ℝ := (∑ i, (κ i : ℝ)) * 2 ^ ℓ
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hJr : ((d : ℝ) + 1) / d * V ≤ W := by
    rw [show W = (J.sum : ℝ) from sum_jobsOf J]
    dsimp [V]
    have h := Rat.cast_mono (K := ℝ) hJ
    rw [Rat.cast_natCast] at h
    push_cast at h ⊢
    exact h
  have hmass := mass_left_after_certificate d W R V hd₀ hJr hT
  have hsum : (∑ i, certificateUpper ℓ κ i) = (2 * (d : ℝ) + 1) / (2 * d) * V := by
    dsimp [V]
    calc
      _ = ∑ i, ((2 * (d : ℝ) + 1) / (2 * d) * (κ i : ℝ)) * 2 ^ ℓ := by
        apply Finset.sum_congr rfl
        intro i _
        unfold certificateUpper epsOf
        field_simp
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
  have hL : totalOn (jobsOf J) (Finset.univ \ T) + R = W :=
    Finset.sum_sdiff (s₁ := T) (s₂ := Finset.univ) (Finset.subset_univ T)
  rw [hsum]
  linarith

private theorem certificate_group_inputs {d a ℓ : ℕ} (hd : 1 ≤ d) (J : List ℕ)
    (κ : Fin d → ℚ) (T : Finset (Fin J.length))
    (hJobs : JobsInRange ℓ J)
    (hJ : ((d : ℚ) + 1) / d * ((∑ i, κ i) * 2 ^ ℓ) ≤ (J.sum : ℚ))
    (hκ : KappaAdmissible a ℓ κ)
    (hT : totalOn (jobsOf J) T ≤ totalOn (jobsOf J) Finset.univ / (2 * d + 2)) :
    let U := Finset.univ \ T
    let M := (2 / epsOf ℓ - 1 : ℝ)
    let upper := certificateUpper ℓ κ
    ∃ groups : Fin d → List (Fin J.length),
      (∀ i j, j ∈ groups i → j ∈ U) ∧ (∀ i, (groups i).Nodup) ∧
      (∀ i k, i ≠ k → (groups i).Disjoint (groups k)) ∧
      ∀ i, upper i - M ≤ ((groups i).map (jobsOf J)).sum ∧
        ((groups i).map (jobsOf J)).sum ≤ upper i := by
  classical
  intro U M upper
  have hM : M = ((2 : ℝ) ^ (ℓ + 1)) - 1 := by
    dsimp [M, epsOf]
    rw [div_inv_eq_mul, pow_succ, mul_comm]
  have hM₀ : 0 ≤ M := by
    rw [hM]
    exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hjob (j : Fin J.length) (_ : j ∈ U) : 0 ≤ jobsOf J j ∧ jobsOf J j ≤ M := by
    refine ⟨by unfold jobsOf; positivity, ?_⟩
    rw [hM, le_sub_iff_add_le]
    unfold jobsOf
    exact_mod_cast Nat.succ_le_of_lt (hJobs _ (List.get_mem J j)).2
  have hupper (i : Fin d) : 0 ≤ upper i := by
    have h : (0 : ℝ) ≤ κ i := by
      exact_mod_cast ((show (0 : ℚ) ≤ 1 by norm_num).trans (hκ.2 i).1)
    dsimp [upper, certificateUpper, epsOf]
    positivity
  exact greedy_groups (jobsOf J) U M hM₀ hjob upper hupper (certificate_remaining_mass hd J κ T hJ hT)


private theorem closed_box_near_profile {d a ℓ : ℕ} (hd : 1 ≤ d) (J : List ℕ)
    (κ : Fin d → ℚ) (T : Finset (Fin J.length)) (δ : Fin d → ℝ)
    (hJ : JobsInRange ℓ J)
    (hmass : ((d : ℚ) + 1) / d * ((∑ i, κ i) * 2 ^ ℓ) ≤ (J.sum : ℚ))
    (hκ : KappaAdmissible a ℓ κ) (S : Set (Fin d → ℝ))
    (hcert : IsDenseCertificate (epsOf ℓ) (fun i => (κ i : ℝ)) δ (jobsOf J) Finset.univ T S)
    (x : Fin d → ℝ) (hx₀ : ∀ i, (κ i : ℝ) / epsOf ℓ ≤ x i)
    (hx₁ : ∀ i, x i ≤ certificateUpper ℓ κ i) :
    ∃ y ∈ partialProfiles d (jobsOf J),
      x - (fun i => 2 * δ i + (κ i : ℝ)) ≤ y ∧
        y ≤ x + (fun i => 2 * δ i + (κ i : ℝ)) := by
  classical
  obtain ⟨_, hused, G, hgrid, hfor, hback⟩ := hcert
  obtain ⟨groups, hU, hnd, hdisj, hbounds⟩ :=
    certificate_group_inputs hd J κ T hJ hmass hκ hused
  let U := Finset.univ \ T
  let M : ℝ := 2 / epsOf ℓ - 1
  have hM : M = (2 : ℝ) ^ (ℓ + 1) - 1 := by
    dsimp [M, epsOf]
    rw [div_inv_eq_mul, pow_succ, mul_comm]
  have hjmax (j : Fin J.length) : 0 ≤ jobsOf J j ∧ jobsOf J j ≤ M := by
    refine ⟨by unfold jobsOf; positivity, ?_⟩
    rw [hM, le_sub_iff_add_le]
    unfold jobsOf
    exact_mod_cast Nat.succ_le_of_lt (hJ _ (List.get_mem J j)).2
  have hTU : Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro j hj ht
    exact (Finset.mem_sdiff.mp ht).2 hj
  have hweights (i : Fin d) (p : ℝ) (hp : p ∈ (groups i).map (jobsOf J)) : 0 ≤ p ∧ p ≤ M := by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    exact hjmax j
  obtain ⟨g, hg, count, _, hnear⟩ := grid_with_prefixes_covers (epsOf ℓ) (fun i => (κ i : ℝ)) G hgrid
    (fun i => (groups i).map (jobsOf J)) M le_rfl hweights (certificateUpper ℓ κ) x
    (fun i => (hbounds i).1) hx₀ hx₁
  let p := prefixLoad (jobsOf J) groups count
  have hnear' (i : Fin d) :
      0 ≤ x i - (g i + p i) ∧ x i - (g i + p i) < (κ i : ℝ) := by
    simpa only [p, prefixLoad, ← List.map_take] using hnear i
  obtain ⟨s, hs, hgs₁, hgs₂⟩ := hfor g hg
  obtain ⟨v, hv, hsv₁, hsv₂⟩ := hback s hs
  have hp := prefixLoad_feasible (jobsOf J) groups count U hU hnd hdisj
  obtain ⟨σ, _, hσ⟩ := disjoint_partial_profiles_add (jobsOf J) T U hTU v p hv hp
  refine ⟨v + p, ⟨σ, hσ.symm⟩, ?_⟩
  constructor <;> intro i
  all_goals
    have h1 := (hnear' i).1
    have h2 := (hnear' i).2
    have h3 : g i - δ i ≤ s i := hgs₁ i
    have h4 : s i ≤ g i + δ i := hgs₂ i
    have h5 : s i - δ i ≤ v i := hsv₁ i
    have h6 : v i ≤ s i + δ i := hsv₂ i
    first
    | change x i - (2 * δ i + (κ i : ℝ)) ≤ v i + p i
      linarith
    | change v i + p i ≤ x i + (2 * δ i + (κ i : ℝ))
      linarith

private def canonicalGridRadix (ℓ d : ℕ) : ℕ := 2 ^ ℓ / (2 * d) + 1

private noncomputable def canonicalGridPoint {d : ℕ} (ℓ : ℕ) (κ : Fin d → ℚ)
    (k : Fin d → Fin (canonicalGridRadix ℓ d)) (i : Fin d) : ℝ :=
  ((2 ^ ℓ + (k i).val : ℕ) : ℝ) * (κ i : ℝ)

private theorem canonicalGrid_bounds {d ℓ : ℕ} (hd : 1 ≤ d) (κ : Fin d → ℚ)
    (hκ : ∀ i, 0 < (κ i : ℝ)) (k : Fin d → Fin (canonicalGridRadix ℓ d)) (i : Fin d) :
    (κ i : ℝ) / epsOf ℓ ≤ canonicalGridPoint ℓ κ k i ∧
      canonicalGridPoint ℓ κ k i ≤ certificateUpper ℓ κ i := by
  have hK : (k i).val ≤ 2 ^ ℓ / (2 * d) := Nat.le_of_lt_succ (k i).isLt
  have hD : (0 : ℝ) < 2 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  have hmul : ((k i).val : ℝ) * (2 * (d : ℝ)) ≤ (2 : ℝ) ^ ℓ := by
    have h := Nat.mul_le_mul_right (2 * d) hK
    exact_mod_cast h.trans (Nat.div_mul_le_self _ _)
  have hd' := (le_div_iff₀ hD).mpr hmul
  have he : certificateUpper ℓ κ i = ((2 : ℝ) ^ ℓ + (2 : ℝ) ^ ℓ / (2 * d)) * (κ i : ℝ) := by
    unfold certificateUpper epsOf
    field_simp
  rw [he, canonicalGridPoint]
  push_cast
  constructor
  · rw [epsOf, div_inv_eq_mul, mul_comm (κ i : ℝ)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (hκ i).le
  · exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hd') (hκ i).le

private theorem canonicalGrid_rounds {d ℓ : ℕ} (hd : 1 ≤ d) (κ : Fin d → ℚ)
    (hκ : ∀ i, 0 < (κ i : ℝ)) (x : Fin d → ℝ)
    (hx₀ : ∀ i, (κ i : ℝ) / epsOf ℓ ≤ x i) (hx₁ : ∀ i, x i ≤ certificateUpper ℓ κ i) :
    ∃ k : Fin d → Fin (canonicalGridRadix ℓ d),
      ∀ i, 0 ≤ x i - canonicalGridPoint ℓ κ k i ∧ x i - canonicalGridPoint ℓ κ k i < (κ i : ℝ) := by
  have hD : (0 : ℝ) < 2 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  let L : ℝ := (2 : ℝ) ^ ℓ
  let z (i : Fin d) := x i / (κ i : ℝ) - L
  have hzl (i : Fin d) : 0 ≤ z i := by
    have h := hx₀ i
    rw [epsOf, div_inv_eq_mul, mul_comm (κ i : ℝ)] at h
    exact sub_nonneg.mpr ((le_div_iff₀ (hκ i)).mpr h)
  have hzu (i : Fin d) : z i ≤ L / (2 * d) := by
    have he : certificateUpper ℓ κ i = (L + L / (2 * d)) * (κ i : ℝ) := by
      dsimp [L, certificateUpper, epsOf]
      field_simp
    have h := (div_le_iff₀ (hκ i)).mpr ((hx₁ i).trans_eq he)
    dsimp [z]
    linarith
  let j (i : Fin d) := ⌊z i⌋₊
  have hj (i : Fin d) : j i ≤ 2 ^ ℓ / (2 * d) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2 * d)).mpr
    have hm := (le_div_iff₀ hD).mp ((Nat.floor_le (hzl i)).trans (hzu i))
    change ((j i : ℕ) : ℝ) * (2 * (d : ℝ)) ≤ (2 : ℝ) ^ ℓ at hm
    exact_mod_cast hm
  let k (i : Fin d) : Fin (canonicalGridRadix ℓ d) := ⟨j i, Nat.lt_succ_of_le (hj i)⟩
  refine ⟨k, fun i => ?_⟩
  have hf := Nat.floor_le (hzl i)
  have ht := Nat.lt_floor_add_one (z i)
  have h1 : (j i : ℝ) + L ≤ x i / (κ i : ℝ) := by
    change (j i : ℝ) ≤ z i at hf
    dsimp [z] at hf
    linarith
  have h2 : x i / (κ i : ℝ) < (j i : ℝ) + L + 1 := by
    change z i < (j i : ℝ) + 1 at ht
    dsimp [z] at ht
    linarith
  have h3 := (le_div_iff₀ (hκ i)).mp h1
  have h4 := (div_lt_iff₀ (hκ i)).mp h2
  change 0 ≤ x i - ((2 ^ ℓ + j i : ℕ) : ℝ) * (κ i : ℝ) ∧
    x i - ((2 ^ ℓ + j i : ℕ) : ℝ) * (κ i : ℝ) < (κ i : ℝ)
  push_cast
  dsimp [L] at h3 h4
  constructor <;> linarith


private theorem canonicalGrid_approximates {d a ℓ : ℕ} (hd : 1 ≤ d) (J : List ℕ)
    (κ : Fin d → ℚ) (T : Finset (Fin J.length)) (δ : Fin d → ℝ)
    (hJ : JobsInRange ℓ J)
    (hmass : ((d : ℚ) + 1) / d * ((∑ i, κ i) * 2 ^ ℓ) ≤ (J.sum : ℚ))
    (hκ : KappaAdmissible a ℓ κ) (S : Set (Fin d → ℝ))
    (hδ : ∀ i, 0 ≤ δ i)
    (hcert : IsDenseCertificate (epsOf ℓ) (fun i => (κ i : ℝ)) δ (jobsOf J) Finset.univ T S) :
    ApproxAdd (partialProfiles d (jobsOf J)) (Set.range (canonicalGridPoint ℓ κ))
      (partialBox ℓ κ) (fun i => 2 * δ i + (κ i : ℝ)) := by
  have hpos (i : Fin d) : 0 < (κ i : ℝ) := by exact_mod_cast (zero_lt_one.trans_le (hκ.2 i).1)
  refine ⟨Set.finite_range _, ?_, Set.finite_range _, ?_, ?_, ?_⟩
  · rintro x ⟨σ, rfl⟩ i
    exact Finset.sum_nonneg (fun _ _ => by unfold jobsOf; positivity)
  · rintro x ⟨v, rfl⟩ i
    exact mul_nonneg (Nat.cast_nonneg _) (hpos i).le
  · intro x hx
    obtain ⟨k, hk⟩ := canonicalGrid_rounds hd κ hpos x (fun i => (hx.2 i).1)
      (fun i => (hx.2 i).2.le)
    refine ⟨canonicalGridPoint ℓ κ k, ⟨k, rfl⟩, fun i => ?_, fun i => ?_⟩
    · change x i - (2 * δ i + (κ i : ℝ)) ≤ canonicalGridPoint ℓ κ k i
      linarith [(hk i).2, hδ i]
    · change canonicalGridPoint ℓ κ k i ≤ x i + (2 * δ i + (κ i : ℝ))
      linarith [(hk i).1, hδ i, hpos i]
  · rintro _ ⟨k, rfl⟩
    exact closed_box_near_profile hd J κ T δ hJ hmass hκ S hcert (canonicalGridPoint ℓ κ k)
      (fun i => (canonicalGrid_bounds hd κ hpos k i).1) (fun i => (canonicalGrid_bounds hd κ hpos k i).2)


private def radixDigits (radix : ℕ) (hR : 0 < radix) : (d : ℕ) → ℕ → Fin d → Fin radix
  | 0, _, i => i.elim0
  | d + 1, row, i => Fin.cases ⟨row % radix, Nat.mod_lt _ hR⟩
      (radixDigits radix hR d (row / radix)) i

private theorem radixDigits_surjective (radix : ℕ) (hR : 0 < radix) (d : ℕ)
    (v : Fin d → Fin radix) : ∃ row < radix ^ d, radixDigits radix hR d row = v := by
  induction d with
  | zero =>
    exact ⟨0, by simp, funext fun i => i.elim0⟩
  | succ d ih =>
    obtain ⟨t, ht, he⟩ := ih (fun i => v i.succ)
    let low := (v 0).val
    let row := low + radix * t
    have hlo : low < radix := (v 0).isLt
    have hrow : row < radix ^ (d + 1) := by
      calc
        _ < radix + radix * t := Nat.add_lt_add_right hlo _
        _ = radix * (t + 1) := by ring
        _ ≤ radix * radix ^ d := Nat.mul_le_mul_left radix ht
        _ = _ := by rw [pow_succ']
    have hmod : row % radix = low := by simp [row, Nat.mod_eq_of_lt hlo]
    have hdiv : row / radix = t := by
      change (low + radix * t) / radix = t
      rw [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt hlo, zero_add]
    refine ⟨row, hrow, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Fin.ext hmod
    · exact congrFun (show radixDigits radix hR d (row / radix) = fun i => v i.succ by rw [hdiv, he]) j

open MatroidSensOracle

private def gridNumCell (i : ℕ) : ℤ := -20 - 2 * (i : ℤ)

private def gridDenCell (i : ℕ) : ℤ := gridNumCell i - 1

private def gridBoot : List Instr :=
  [.one (-1), .sub (-2) (-1) (-1), .sub (-3) (-2) (-1),
    .add (-4) 0 (-2), .add (-5) (-1) (-2)]

private def gridReadPointer : List Instr :=
  [.add (-7) (-6) (-6), .add (-9) 1 (-1), .add (-9) (-9) (-1)]

private def gridReadPair (i : ℕ) : List Instr :=
  [.load (gridNumCell i) (-9), .add (-9) (-9) (-1),
    .load (gridDenCell i) (-9), .add (-9) (-9) (-1)]

private def gridSetup (d : ℕ) : List Instr :=
  gridBoot ++ List.replicate d (.add (-6) (-6) (-1)) ++ gridReadPointer ++
    (List.range d).flatMap gridReadPair

private def gridPowerLoop (start : ℕ) : List Instr :=
  [.sub (-8) (-2) (-4), .bltz (-8) (start + 3), .bltz (-3) (start + 6),
    .add (-5) (-5) (-5), .sub (-4) (-4) (-1), .bltz (-3) start]

private def gridCountBoot : List Instr :=
  [.udiv (-10) (-5) (-7), .add (-10) (-10) (-1), .add (-11) (-1) (-2),
    .add (-12) (-2) (-2), .add (-13) (-1) (-2)]

private def gridCountSetup (d : ℕ) : List Instr :=
  gridCountBoot ++ List.replicate d (.mul (-11) (-11) (-10))

private def gridWriteCoordinate (i : ℕ) : List Instr :=
  [.umod (-15) (-14) (-10), .udiv (-14) (-14) (-10), .add (-16) (-5) (-15),
    .mul (-17) (-16) (gridNumCell i), .store (-13) (-17), .add (-13) (-13) (-1),
    .store (-13) (gridDenCell i), .add (-13) (-13) (-1)]

private def gridRowPrefix (start : ℕ) : List Instr :=
  [.sub (-8) (-12) (-11), .bltz (-8) (start + 4), .add 0 (-11) (-2), .halt,
    .add (-14) (-12) (-2)]

private def gridRowTail (start : ℕ) : List Instr :=
  [.add (-12) (-12) (-1), .bltz (-3) start]

private def gridWriteLoop (d start : ℕ) : List Instr :=
  gridRowPrefix start ++ (List.range d).flatMap gridWriteCoordinate ++ gridRowTail start

private def gridProgram (d : ℕ) : List Instr :=
  let setup := gridSetup d
  let power := gridPowerLoop setup.length
  let counts := gridCountSetup d
  setup ++ power ++ counts ++ gridWriteLoop d (setup.length + power.length + counts.length)


private theorem gridWord_sub {w : ℕ} (a b : ℤ) :
    BitVec.ofInt w a - BitVec.ofInt w b = BitVec.ofInt w (a - b) := by
  simp [sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg]

private theorem gridIntWord {w : ℕ} (hw : 0 < w) {z : ℤ}
    (hlo : -((2 : ℤ) ^ (w - 1)) ≤ z) (hhi : z < (2 : ℤ) ^ (w - 1)) :
    (BitVec.ofInt w z).toInt = z :=
  BitVec.toInt_ofInt_eq_self hw hlo hhi

private def gridPowerResult {w : ℕ} (m : ℤ → BitVec w) (acc : ℤ) : ℤ → BitVec w :=
  fun j => if j = -4 then BitVec.ofInt w 0 else
    if j = -5 then BitVec.ofInt w acc else
    if j = -8 then BitVec.ofInt w 0 else m j

private theorem gridPowerLoop_exec {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (start fuel coins n : ℕ) (acc : ℤ) (m : ℤ → BitVec w)
    (hcode : ∀ i < 6, P.getD (start + i) .halt = (gridPowerLoop start).getD i .halt)
    (hsize : (n : ℤ) < (2 : ℤ) ^ (w - 1))
    (hone : m (-1) = BitVec.ofInt w 1) (hzero : m (-2) = BitVec.ofInt w 0)
    (hneg : m (-3) = BitVec.ofInt w (-1)) (hleft : m (-4) = BitVec.ofInt w n)
    (hacc : m (-5) = BitVec.ofInt w acc) :
    exec P ω (fuel + (5 * n + 3)) start coins m =
      exec P ω fuel (start + 6) coins (gridPowerResult m (acc * 2 ^ n)) := by
  have hp : (1 : ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by norm_num)
  have c0 : P.getD start .halt = .sub (-8) (-2) (-4) := by simpa [gridPowerLoop] using hcode 0 (by decide)
  have c1 : P.getD (start + 1) .halt = .bltz (-8) (start + 3) := by simpa [gridPowerLoop] using hcode 1 (by decide)
  have c2 : P.getD (start + 2) .halt = .bltz (-3) (start + 6) := by simpa [gridPowerLoop] using hcode 2 (by decide)
  have c3 : P.getD (start + 3) .halt = .add (-5) (-5) (-5) := by simpa [gridPowerLoop] using hcode 3 (by decide)
  have c4 : P.getD (start + 4) .halt = .sub (-4) (-4) (-1) := by simpa [gridPowerLoop] using hcode 4 (by decide)
  have c5 : P.getD (start + 5) .halt = .bltz (-3) start := by simpa [gridPowerLoop] using hcode 5 (by decide)
  induction n generalizing m acc with
  | zero =>
    have hminus : (m (-3)).toInt = -1 := by rw [hneg, gridIntWord hw] <;> omega
    have h0 : (0 : BitVec w).toInt = 0 := by simp
    let m' : ℤ → BitVec w := fun j => if j = -8 then BitVec.ofInt w 0 else m j
    have he : m' = gridPowerResult m (acc * 2 ^ 0) := by
      funext j
      by_cases h4 : j = -4
      · subst j
        simp [m', gridPowerResult, hleft]
      by_cases h5 : j = -5
      · subst j
        simp [m', gridPowerResult, hacc]
      simp [m', gridPowerResult, h4, h5]
    have hstep : exec P ω (fuel + 3) start coins m = exec P ω fuel (start + 6) coins m' := by
      conv_lhs =>
        rw [exec]
        simp only [c0, hzero, hleft, Nat.cast_zero, gridWord_sub, sub_self]
        rw [exec]
        simp (config := { decide := true }) only [c1, if_true, if_false, h0, lt_self_iff_false, Nat.add_assoc]
        rw [exec]
        simp (config := { decide := true }) only [c2, if_true, if_false, hminus,
          Int.reduceLT, Nat.add_assoc]
      rfl
    simpa only [Nat.mul_zero, Nat.zero_add] using hstep.trans (congrArg (exec P ω fuel (start + 6) coins) he)
  | succ n ih =>
    have hsize' : (n : ℤ) < (2 : ℤ) ^ (w - 1) := by omega
    have hminus : (m (-3)).toInt = -1 := by rw [hneg, gridIntWord hw] <;> omega
    have htest : (BitVec.ofInt w ((0 : ℤ) - ((n + 1 : ℕ) : ℤ))).toInt < 0 := by
      rw [gridIntWord hw] <;> omega
    let m' : ℤ → BitVec w := fun j => if j = -4 then BitVec.ofInt w n else
      if j = -5 then BitVec.ofInt w (acc + acc) else
      if j = -8 then BitVec.ofInt w ((0 : ℤ) - ((n + 1 : ℕ) : ℤ)) else m j
    have hstep : exec P ω (fuel + (5 * (n + 1) + 3)) start coins m =
        exec P ω (fuel + (5 * n + 3)) start coins m' := by
      have hcnt : BitVec.ofInt w (n + 1 : ℕ) - BitVec.ofInt w 1 = BitVec.ofInt w n := by
        rw [gridWord_sub]
        congr 1
        omega
      have hdouble : BitVec.ofInt w acc + BitVec.ofInt w acc = BitVec.ofInt w (acc + acc) :=
        (BitVec.ofInt_add _ _).symm
      have hfuel : fuel + (5 * (n + 1) + 3) = (((((fuel + (5 * n + 3)) + 1) + 1) + 1) + 1) + 1 := by omega
      rw [hfuel]
      conv_lhs =>
        rw [exec.eq_def]
        simp only [c0, hzero, hleft, gridWord_sub]
        rw [exec.eq_def]
        simp (config := { decide := true }) only [c1, if_true, if_false, htest]
        rw [exec.eq_def]
        simp (config := { decide := true }) only [c3, if_true, if_false, hacc, hdouble, Nat.add_assoc]
        rw [exec.eq_def]
        simp (config := { decide := true }) only [c4, if_true, if_false, hleft, hone, hcnt, Nat.add_assoc]
        rw [exec.eq_def]
        simp (config := { decide := true }) only [c5, if_true, if_false, hminus, Int.reduceLT, Nat.add_assoc]
      rfl
    have hr := ih (acc + acc) m' hsize' (by simp [m', hone]) (by simp [m', hzero])
      (by simp [m', hneg]) (by simp [m']) (by simp [m'])
    refine hstep.trans (hr.trans ?_)
    congr 1
    funext j
    by_cases h4 : j = -4
    · simp [gridPowerResult, h4]
    by_cases h5 : j = -5
    · have he : (acc + acc) * (2 : ℤ) ^ n = acc * 2 ^ (n + 1) := by
        rw [pow_succ']
        ring
      simp [gridPowerResult, h5, he]
    by_cases h8 : j = -8 <;> simp [gridPowerResult, m', h4, h5, h8]


private theorem gridMaxWord_ge_of_mem {ws : List ℤ} {x : ℤ} (h : x ∈ ws) :
    x.natAbs ≤ maxWord ws := by
  induction ws with
  | nil => simp at h
  | cons y rest ih =>
    simp only [List.mem_cons] at h
    simp only [maxWord, List.map_cons, List.foldr_cons]
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem grid_signed_width {n M k w : ℕ} (hw : widthMin (k + 2) n M ≤ w) :
    (n + M + 2) ^ k < 2 ^ (w - 1) := by
  let base := n + M + 2
  let bits := base.log2 + 1
  have hb : base ≤ 2 ^ bits := Nat.lt_log2_self.le
  have hbits : 1 ≤ bits := by dsimp [bits]; omega
  have hwidth : k * bits + 2 * bits ≤ w := by
    change (k + 2) * bits ≤ w at hw
    rwa [Nat.add_mul] at hw
  have hk : bits * k < w - 1 := by
    have hmul : k * bits = bits * k := Nat.mul_comm _ _
    omega
  calc
    _ ≤ (2 ^ bits) ^ k := Nat.pow_le_pow_left hb _
    _ = 2 ^ (bits * k) := (pow_mul _ _ _).symm
    _ < _ := Nat.pow_lt_pow_right (by norm_num) hk


private def GridCodeAt (P : List Instr) (pc : ℕ) (body : List Instr) : Prop :=
  ∀ j < body.length, P.getD (pc + j) .halt = body.getD j .halt

private theorem GridCodeAt.split {P : List Instr} {pc : ℕ} {a b : List Instr}
    (h : GridCodeAt P pc (a ++ b)) :
    GridCodeAt P pc a ∧ GridCodeAt P (pc + a.length) b := by
  constructor
  · intro j hj
    rw [h j (by simp only [List.length_append]; omega), List.getD_append _ _ _ _ hj]
  · intro j hj
    have hidx : a.length + j < (a ++ b).length := by simpa
    rw [Nat.add_assoc, h _ hidx, List.getD_append_right _ _ _ _ (by omega)]
    simp

private theorem gridUnsignedFit {w n : ℕ} (h : n < 2 ^ (w - 1)) : n < 2 ^ w :=
  h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

private theorem gridNatInt {w n : ℕ} (hw : 0 < w) (h : n < 2 ^ (w - 1)) :
    (BitVec.ofNat w n).toInt = (n : ℤ) := by
  rw [← BitVec.ofInt_natCast w n]
  apply gridIntWord hw
  · have hpow : (0 : ℤ) ≤ 2 ^ (w - 1) := by positivity
    omega
  · exact_mod_cast h

private theorem gridWord_div {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    BitVec.ofNat w x / BitVec.ofNat w y = BitVec.ofNat w (x / y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self x y) hx)]

private theorem gridWord_mod {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) (hy₀ : 0 < y) :
    BitVec.ofNat w x % BitVec.ofNat w y = BitVec.ofNat w (x % y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    Nat.mod_eq_of_lt ((Nat.mod_lt x hy₀).trans hy)]

private def gridCoordinateMemory {w : ℕ} (m : ℤ → BitVec w)
    (place code radix scale numerator denominator : ℕ) : ℤ → BitVec w :=
  fun j =>
    if j = -13 then BitVec.ofNat w (place + 2)
    else if j = (place : ℤ) + 1 then BitVec.ofNat w denominator
    else if j = (place : ℤ) then BitVec.ofNat w ((scale + code % radix) * numerator)
    else if j = -17 then BitVec.ofNat w ((scale + code % radix) * numerator)
    else if j = -16 then BitVec.ofNat w (scale + code % radix)
    else if j = -14 then BitVec.ofNat w (code / radix)
    else if j = -15 then BitVec.ofNat w (code % radix)
    else m j

set_option maxHeartbeats 1500000 in
private theorem gridWriteCoordinate_exec {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (pc fuel coins i place code radix scale numerator denominator : ℕ)
    (m : ℤ → BitVec w)
    (hbody : GridCodeAt P pc (gridWriteCoordinate i))
    (hplace : place + 1 < 2 ^ (w - 1))
    (hcode : code < 2 ^ w) (hrad : radix < 2 ^ w) (hrad₀ : 0 < radix)
    (h1 : m (-1) = BitVec.ofNat w 1)
    (h5 : m (-5) = BitVec.ofNat w scale)
    (h10 : m (-10) = BitVec.ofNat w radix)
    (h13 : m (-13) = BitVec.ofNat w place)
    (h14 : m (-14) = BitVec.ofNat w code)
    (hnum : m (gridNumCell i) = BitVec.ofNat w numerator)
    (hden : m (gridDenCell i) = BitVec.ofNat w denominator) :
    exec P ω (fuel + 8) pc coins m =
      exec P ω fuel (pc + 8) coins (gridCoordinateMemory m place code radix scale numerator denominator) := by
  have c0 : P.getD pc .halt = .umod (-15) (-14) (-10) := by simpa [gridWriteCoordinate] using hbody 0 (by simp [gridWriteCoordinate])
  have c1 : P.getD (pc + 1) .halt = .udiv (-14) (-14) (-10) := by simpa [gridWriteCoordinate] using hbody 1 (by simp [gridWriteCoordinate])
  have c2 : P.getD (pc + 2) .halt = .add (-16) (-5) (-15) := by simpa [gridWriteCoordinate] using hbody 2 (by simp [gridWriteCoordinate])
  have c3 : P.getD (pc + 3) .halt = .mul (-17) (-16) (gridNumCell i) := by simpa [gridWriteCoordinate] using hbody 3 (by simp [gridWriteCoordinate])
  have c4 : P.getD (pc + 4) .halt = .store (-13) (-17) := by simpa [gridWriteCoordinate] using hbody 4 (by simp [gridWriteCoordinate])
  have c5 : P.getD (pc + 5) .halt = .add (-13) (-13) (-1) := by simpa [gridWriteCoordinate] using hbody 5 (by simp [gridWriteCoordinate])
  have c6 : P.getD (pc + 6) .halt = .store (-13) (gridDenCell i) := by simpa [gridWriteCoordinate] using hbody 6 (by simp [gridWriteCoordinate])
  have c7 : P.getD (pc + 7) .halt = .add (-13) (-13) (-1) := by simpa [gridWriteCoordinate] using hbody 7 (by simp [gridWriteCoordinate])
  have addr0 : (BitVec.ofNat w place).toInt = (place : ℤ) := gridNatInt hw (by omega)
  have addr1 : (BitVec.ofNat w (place + 1)).toInt = (place : ℤ) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using gridNatInt hw hplace
  have hn : gridNumCell i ≤ -20 := by unfold gridNumCell; omega
  have hd : gridDenCell i ≤ -20 := by unfold gridDenCell gridNumCell; omega
  conv_lhs =>
    rw [exec]
    simp only [c0, h14, h10, gridWord_mod hcode hrad hrad₀]
    rw [exec]
    simp (disch := omega) only [c1, if_pos, if_neg, if_true, if_false, h14, h10, gridWord_div hcode hrad, Nat.add_assoc]
    rw [exec]
    simp (disch := omega) only [c2, if_pos, if_neg, if_true, if_false, h5, BitVec.ofNat_add_ofNat, Nat.add_assoc]
    rw [exec]
    simp (disch := omega) only [c3, if_pos, if_neg, if_true, if_false, hnum, BitVec.ofNat_mul_ofNat, Nat.add_assoc]
    rw [exec]
    simp (disch := omega) only [c4, if_pos, if_neg, if_true, if_false, h13, addr0, Nat.add_assoc]
    rw [exec]
    simp (disch := omega) only [c5, if_pos, if_neg, if_true, if_false, h1, h13, BitVec.ofNat_add_ofNat, Nat.add_assoc]
    rw [exec]
    simp (disch := omega) only [c6, if_pos, if_neg, if_true, if_false, hden, addr1, Nat.add_assoc]
    rw [exec]
    simp (disch := omega) only [c7, if_pos, if_neg, if_true, if_false, h1, BitVec.ofNat_add_ofNat, Nat.add_assoc]
  congr 1


private theorem gridCoordinateMemory_frame {w : ℕ} (m : ℤ → BitVec w)
    (p code r scale numerator denominator : ℕ) (a : ℤ)
    (hreg : a < -17 ∨ -13 < a) (hout : a < (p : ℤ) ∨ (p : ℤ) + 2 ≤ a) :
    gridCoordinateMemory m p code r scale numerator denominator a = m a := by
  unfold gridCoordinateMemory
  simp (disch := omega) only [if_neg]

private theorem gridCoordinateListLength (i n : ℕ) :
    ((List.range' i n).flatMap gridWriteCoordinate).length = 8 * n := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    simp only [List.range'_succ, List.flatMap_cons, List.length_append, ih, gridWriteCoordinate,
      List.length_cons, List.length_nil, Nat.mul_succ]
    omega

private theorem radixDigits_val (radix : ℕ) (hR : 0 < radix) (n code : ℕ) (i : Fin n) :
    (radixDigits radix hR n code i).val = (code / radix ^ i.val) % radix := by
  induction n generalizing code with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [radixDigits]
    · change (radixDigits radix hR n (code / radix) j).val =
        (code / radix ^ (j.val + 1)) % radix
      rw [ih, Nat.div_div_eq_div_mul, pow_succ']

private theorem gridWriteCoordinates_exec {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (pc fuel coins start n place code radix scale : ℕ) (num den : ℕ → ℕ)
    (m : ℤ → BitVec w)
    (hbody : GridCodeAt P pc ((List.range' start n).flatMap gridWriteCoordinate))
    (hplace : place + 2 * n ≤ 2 ^ (w - 1))
    (hcode : code < 2 ^ w) (hrad : radix < 2 ^ w) (hrad₀ : 0 < radix)
    (h1 : m (-1) = BitVec.ofNat w 1)
    (h5 : m (-5) = BitVec.ofNat w scale)
    (h10 : m (-10) = BitVec.ofNat w radix)
    (h13 : m (-13) = BitVec.ofNat w place)
    (h14 : m (-14) = BitVec.ofNat w code)
    (hnum : ∀ i, m (gridNumCell i) = BitVec.ofNat w (num i))
    (hden : ∀ i, m (gridDenCell i) = BitVec.ofNat w (den i)) :
    ∃ m',
      exec P ω (fuel + 8 * n) pc coins m = exec P ω fuel (pc + 8 * n) coins m' ∧
      m' (-13) = BitVec.ofNat w (place + 2 * n) ∧
      (∀ j < n,
        m' ((place : ℤ) + 2 * (j : ℤ)) =
            BitVec.ofNat w ((scale + (code / radix ^ j) % radix) * num (start + j)) ∧
        m' ((place : ℤ) + 2 * (j : ℤ) + 1) = BitVec.ofNat w (den (start + j))) ∧
      (∀ a : ℤ, (a < -17 ∨ -13 < a) → (a < (place : ℤ) ∨ (place : ℤ) + 2 * (n : ℤ) ≤ a) →
        m' a = m a) := by
  induction n generalizing pc start place code m with
  | zero => exact ⟨m, by simp, by simpa using h13, by simp, by simp⟩
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons] at hbody
    obtain ⟨hhead, htail⟩ := hbody.split
    let m₀ := gridCoordinateMemory m place code radix scale (num start) (den start)
    have hframe (a : ℤ) (hreg : a < -17 ∨ -13 < a) (hout : a < (place : ℤ) ∨ (place : ℤ) + 2 ≤ a) :
        m₀ a = m a := gridCoordinateMemory_frame _ _ _ _ _ _ _ _ hreg hout
    have hneg (a : ℤ) (ha : a < -17 ∨ (-13 < a ∧ a < 0)) : m₀ a = m a := by
      rcases ha with h | ⟨h, hneg⟩
      · exact hframe a (Or.inl h) (Or.inl (by omega))
      · exact hframe a (Or.inr h) (Or.inl (by omega))
    have hstep := gridWriteCoordinate_exec hw P ω pc (fuel + 8 * n) coins start place code radix
      scale (num start) (den start) m hhead (by omega) hcode hrad hrad₀ h1 h5 h10 h13 h14
      (hnum start) (hden start)
    have htail' : GridCodeAt P (pc + 8) ((List.range' (start + 1) n).flatMap gridWriteCoordinate) := htail
    have hx : m₀ (-13) = BitVec.ofNat w (place + 2) := by simp [m₀, gridCoordinateMemory]
    have hy : m₀ (-14) = BitVec.ofNat w (code / radix) := by
      simp (disch := omega) only [m₀, gridCoordinateMemory, if_neg, if_true]
    obtain ⟨m', hrest, hptr, hcells, hframe'⟩ := ih (pc + 8) (start + 1) (place + 2)
      (code / radix) m₀ htail' (by omega) ((Nat.div_le_self ..).trans_lt hcode)
      ((hneg (-1) (Or.inr (by decide))).trans h1) ((hneg (-5) (Or.inr (by decide))).trans h5)
      ((hneg (-10) (Or.inr (by decide))).trans h10) hx hy
      (fun j => (hneg (gridNumCell j) (Or.inl (by unfold gridNumCell; omega))).trans (hnum j))
      (fun j => (hneg (gridDenCell j) (Or.inl (by unfold gridDenCell gridNumCell; omega))).trans (hden j))
    refine ⟨m', ?_, ?_, ?_, ?_⟩
    · convert (show exec P ω ((fuel + 8 * n) + 8) pc coins m =
          exec P ω fuel ((pc + 8) + 8 * n) coins m' from hstep.trans hrest) using 2 <;> omega
    · convert hptr using 2 <;> omega
    · intro j hj
      cases j with
      | zero =>
        have hleft : m' (place : ℤ) = m₀ (place : ℤ) := hframe' _ (Or.inr (by omega)) (Or.inl (by omega))
        have hright : m' ((place : ℤ) + 1) = m₀ ((place : ℤ) + 1) :=
          hframe' _ (Or.inr (by omega)) (Or.inl (by omega))
        simp (disch := omega) only [Nat.cast_zero, mul_zero, add_zero, pow_zero, Nat.div_one, hleft, hright,
          m₀, gridCoordinateMemory, if_neg, if_true, and_self]
      | succ j =>
        have ht := hcells j (by omega)
        have hp : (place : ℤ) + 2 * (j + 1 : ℕ) = ((place + 2 : ℕ) : ℤ) + 2 * (j : ℤ) := by
          push_cast
          omega
        have hi : start + (j + 1) = start + 1 + j := by omega
        rw [hp, hi, pow_succ', ← Nat.div_div_eq_div_mul]
        exact ht
    · intro a hreg ha
      have htailout : a < ((place + 2 : ℕ) : ℤ) ∨ ((place + 2 : ℕ) : ℤ) + 2 * (n : ℤ) ≤ a := by
        push_cast
        omega
      exact (hframe' a hreg htailout).trans (hframe a hreg (by push_cast at ha; omega))


private def gridUpdate {w : ℕ} (m : ℤ → BitVec w) (a : ℤ) (x : BitVec w) : ℤ → BitVec w :=
  fun b => if b = a then x else m b

private def gridRowEntryMemory {w : ℕ} (m : ℤ → BitVec w) (row : ℕ) : ℤ → BitVec w :=
  fun a => if a = -14 then BitVec.ofNat w row else
    if a = -8 then m (-12) - m (-11) else m a

private theorem gridRowPrefix_exec {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (start fuel coins row total : ℕ) (m : ℤ → BitVec w)
    (hbody : GridCodeAt P start (gridRowPrefix start))
    (hrow : row < total) (htotal : total < 2 ^ (w - 1))
    (hzero : m (-2) = 0)
    (h12 : m (-12) = BitVec.ofNat w row) (h11 : m (-11) = BitVec.ofNat w total) :
    exec P ω (fuel + 3) start coins m =
      exec P ω fuel (start + 5) coins (gridRowEntryMemory m row) := by
  have c0 : P.getD start .halt = .sub (-8) (-12) (-11) := by simpa [gridRowPrefix] using hbody 0 (by simp [gridRowPrefix])
  have c1 : P.getD (start + 1) .halt = .bltz (-8) (start + 4) := by simpa [gridRowPrefix] using hbody 1 (by simp [gridRowPrefix])
  have c4 : P.getD (start + 4) .halt = .add (-14) (-12) (-2) := by simpa [gridRowPrefix] using hbody 4 (by simp [gridRowPrefix])
  have hs : (m (-12) - m (-11)).toInt < 0 := by
    rw [h12, h11, ← BitVec.ofInt_natCast w row, ← BitVec.ofInt_natCast w total, gridWord_sub, gridIntWord hw]
    · omega
    · have ht : (total : ℤ) < 2 ^ (w - 1) := by exact_mod_cast htotal
      omega
    · have ht : (total : ℤ) < 2 ^ (w - 1) := by exact_mod_cast htotal
      omega
  let mid := gridUpdate m (-8) (m (-12) - m (-11))
  have hmid : (mid (-8)).toInt < 0 := by simpa [mid, gridUpdate] using hs
  change exec P ω (((fuel + 1) + 1) + 1) start coins m = _
  conv_lhs =>
    rw [exec.eq_def]
    simp only [c0, ← show (fun a => if a = -8 then m (-12) - m (-11) else m a) = mid from rfl]
  change exec P ω ((fuel + 1) + 1) (start + 1) coins mid = _
  rw [exec.eq_def]
  simp only [c1, if_pos hmid]
  rw [exec.eq_def]
  have hAdd : BitVec.ofNat w row + (0 : BitVec w) = BitVec.ofNat w row := BitVec.add_zero _
  simp (disch := omega) only [c4, mid, gridUpdate, if_neg, h12, hzero, hAdd, Nat.add_assoc]
  apply congrArg (exec P ω fuel (start + 5) coins)
  unfold gridRowEntryMemory
  rw [h12]

private theorem gridRowHalt_exec {w : ℕ} (P : List Instr) (ω : Coins)
    (start coins total : ℕ) (m : ℤ → BitVec w)
    (hbody : GridCodeAt P start (gridRowPrefix start))
    (hzero : m (-2) = 0)
    (h12 : m (-12) = BitVec.ofNat w total) (h11 : m (-11) = BitVec.ofNat w total) :
    exec P ω 4 start coins m =
      some (fun a => if a = 0 then BitVec.ofNat w total else if a = -8 then 0 else m a) := by
  have c0 : P.getD start .halt = .sub (-8) (-12) (-11) := by simpa [gridRowPrefix] using hbody 0 (by simp [gridRowPrefix])
  have c1 : P.getD (start + 1) .halt = .bltz (-8) (start + 4) := by simpa [gridRowPrefix] using hbody 1 (by simp [gridRowPrefix])
  have c2 : P.getD (start + 2) .halt = .add 0 (-11) (-2) := by simpa [gridRowPrefix] using hbody 2 (by simp [gridRowPrefix])
  have c3 : P.getD (start + 3) .halt = .halt := by simpa [gridRowPrefix] using hbody 3 (by simp [gridRowPrefix])
  have hAdd : BitVec.ofNat w total + (0 : BitVec w) = BitVec.ofNat w total := BitVec.add_zero _
  conv_lhs =>
    rw [exec]
    simp only [c0, h12, h11, BitVec.sub_self]
    rw [exec]
    simp (disch := omega) only [c1, if_pos, if_neg, if_true, if_false, BitVec.toInt_zero, Nat.add_assoc]
    rw [exec]
    simp (disch := omega) only [c2, if_neg, if_false, h11, hzero, hAdd, Nat.add_assoc]
    rw [exec]
    simp only [c3]
  rfl

private def gridRowNextMemory {w : ℕ} (m : ℤ → BitVec w) (row : ℕ) : ℤ → BitVec w :=
  fun a => if a = -12 then BitVec.ofNat w (row + 1) else m a

private theorem gridRowTail_exec {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (start pc fuel coins row : ℕ) (m : ℤ → BitVec w)
    (hbody : GridCodeAt P pc (gridRowTail start))
    (h1 : m (-1) = BitVec.ofNat w 1) (hneg : m (-3) = BitVec.ofInt w (-1))
    (h12 : m (-12) = BitVec.ofNat w row) :
    exec P ω (fuel + 2) pc coins m =
      exec P ω fuel start coins (gridRowNextMemory m row) := by
  have c0 : P.getD pc .halt = .add (-12) (-12) (-1) := by simpa [gridRowTail] using hbody 0 (by simp [gridRowTail])
  have c1 : P.getD (pc + 1) .halt = .bltz (-3) start := by simpa [gridRowTail] using hbody 1 (by simp [gridRowTail])
  have hnegInt : (m (-3)).toInt < 0 := by
    have hp : (1 : ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by norm_num)
    rw [hneg, gridIntWord hw] <;> omega
  conv_lhs =>
    rw [exec]
    simp only [c0, h12, h1, BitVec.ofNat_add_ofNat]
    rw [exec]
    simp (disch := omega) only [c1, if_neg, if_pos, if_true, if_false, hnegInt]
  rfl


private def gridRowAddress (d row : ℕ) : ℕ := 1 + 2 * (row * d)

private theorem gridWriteRows_exec {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (start coins d row remaining radix scale : ℕ) (num den : ℕ → ℕ) (m : ℤ → BitVec w)
    (hbody : GridCodeAt P start (gridWriteLoop d start))
    (haddr : gridRowAddress d (row + remaining) ≤ 2 ^ (w - 1))
    (hrows : row + remaining < 2 ^ (w - 1))
    (hrad : radix < 2 ^ w) (hrad₀ : 0 < radix)
    (h1 : m (-1) = BitVec.ofNat w 1) (hzero : m (-2) = 0)
    (hneg : m (-3) = BitVec.ofInt w (-1)) (h5 : m (-5) = BitVec.ofNat w scale)
    (h10 : m (-10) = BitVec.ofNat w radix) (h11 : m (-11) = BitVec.ofNat w (row + remaining))
    (h12 : m (-12) = BitVec.ofNat w row) (h13 : m (-13) = BitVec.ofNat w (gridRowAddress d row))
    (hnum : ∀ i, m (gridNumCell i) = BitVec.ofNat w (num i))
    (hden : ∀ i, m (gridDenCell i) = BitVec.ofNat w (den i)) :
    ∃ out,
      exec P ω ((8 * d + 5) * remaining + 4) start coins m = some out ∧
      out 0 = BitVec.ofNat w (row + remaining) ∧
      (∀ r, row ≤ r → r < row + remaining → ∀ i < d,
        out (1 + 2 * ((r * d + i : ℕ) : ℤ)) =
            BitVec.ofNat w ((scale + (r / radix ^ i) % radix) * num i) ∧
        out (2 + 2 * ((r * d + i : ℕ) : ℤ)) = BitVec.ofNat w (den i)) ∧
      (∀ a : ℤ, 0 < a → a < (gridRowAddress d row : ℤ) → out a = m a) := by
  have hparts : GridCodeAt P start (gridRowPrefix start ++
      ((List.range' 0 d).flatMap gridWriteCoordinate ++ gridRowTail start)) := by
    simpa only [gridWriteLoop, List.range_eq_range', List.append_assoc] using hbody
  obtain ⟨hpre, ht⟩ := hparts.split
  obtain ⟨hcols, htail⟩ := ht.split
  have hcols' : GridCodeAt P (start + 5) ((List.range' 0 d).flatMap gridWriteCoordinate) := hcols
  have htail' : GridCodeAt P (start + 5 + 8 * d) (gridRowTail start) := by
    simpa only [gridCoordinateListLength, gridRowPrefix, List.length_cons, List.length_nil] using htail
  induction remaining generalizing row m with
  | zero =>
    have hs := gridRowHalt_exec P ω start coins row m hpre hzero h12 (by simpa using h11)
    refine ⟨_, by simpa using hs, by simp, ?_, ?_⟩
    · intro r hr hr'
      omega
    · intro a hp _
      simp (disch := omega) only [if_neg]
  | succ remaining ih =>
    let N := row + (remaining + 1)
    let fuel := (8 * d + 5) * remaining + 4
    let place := gridRowAddress d row
    let m₀ := gridRowEntryMemory m row
    have hprestep := gridRowPrefix_exec hw P ω start (fuel + 2 + 8 * d) coins row N m hpre
      (by omega) hrows hzero h12 h11
    have hrowStep : gridRowAddress d (row + 1) = place + 2 * d := by
      dsimp [gridRowAddress, place]
      ring
    have hfits : place + 2 * d ≤ 2 ^ (w - 1) := by
      rw [← hrowStep]
      apply le_trans _ haddr
      unfold gridRowAddress
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))) _
    have hpreFrame (a : ℤ) (ha : a ≠ -14) (hb : a ≠ -8) : m₀ a = m a := by
      simp only [m₀, gridRowEntryMemory, if_neg ha, if_neg hb]
    have hcode : row < 2 ^ w := gridUnsignedFit (by omega)
    obtain ⟨m₁, hcolsStep, hptr, hcells, hcolsFrame⟩ :=
      gridWriteCoordinates_exec hw P ω (start + 5) (fuel + 2) coins 0 d place row radix scale
        num den m₀ hcols' hfits hcode hrad hrad₀
        ((hpreFrame (-1) (by decide) (by decide)).trans h1)
        ((hpreFrame (-5) (by decide) (by decide)).trans h5)
        ((hpreFrame (-10) (by decide) (by decide)).trans h10)
        ((hpreFrame (-13) (by decide) (by decide)).trans h13)
        (by simp [m₀, gridRowEntryMemory])
        (fun j => (hpreFrame (gridNumCell j) (by unfold gridNumCell; omega)
          (by unfold gridNumCell; omega)).trans (hnum j))
        (fun j => (hpreFrame (gridDenCell j) (by unfold gridDenCell gridNumCell; omega)
          (by unfold gridDenCell gridNumCell; omega)).trans (hden j))
    have hregs (a : ℤ) (ha : a < -17 ∨ (-12 ≤ a ∧ a < 0)) (h8 : a ≠ -8) : m₁ a = m a := by
      refine (hcolsFrame a (by omega) (Or.inl (by omega))).trans (hpreFrame a (by omega) h8)
    let m₂ := gridRowNextMemory m₁ row
    have htailStep := gridRowTail_exec hw P ω start (start + 5 + 8 * d) fuel coins row m₁ htail'
      ((hregs (-1) (Or.inr (by decide)) (by decide)).trans h1)
      ((hregs (-3) (Or.inr (by decide)) (by decide)).trans hneg)
      ((hregs (-12) (Or.inr (by decide)) (by decide)).trans h12)
    have hN : row + 1 + remaining = N := by omega
    have hregs' (a : ℤ) (ha : a < -17 ∨ (-12 ≤ a ∧ a < 0)) (h8 : a ≠ -8)
        (h12a : a ≠ -12) : m₂ a = m a :=
      (if_neg h12a : m₂ a = m₁ a).trans (hregs a ha h8)
    obtain ⟨out, hrest, hfinal, hmore, hpreserve⟩ := ih (row + 1) m₂
      (by rw [hN]; exact haddr) (by rw [hN]; exact hrows)
      ((hregs' (-1) (Or.inr (by decide)) (by decide) (by decide)).trans h1)
      ((hregs' (-2) (Or.inr (by decide)) (by decide) (by decide)).trans hzero)
      ((hregs' (-3) (Or.inr (by decide)) (by decide) (by decide)).trans hneg)
      ((hregs' (-5) (Or.inr (by decide)) (by decide) (by decide)).trans h5)
      ((hregs' (-10) (Or.inr (by decide)) (by decide) (by decide)).trans h10)
      (by rw [hregs' (-11) (Or.inr (by decide)) (by decide) (by decide), hN]; exact h11)
      (by simp [m₂, gridRowNextMemory])
      (by rw [show m₂ (-13) = m₁ (-13) by simp [m₂, gridRowNextMemory], hrowStep]; exact hptr)
      (fun j => (hregs' (gridNumCell j) (Or.inl (by unfold gridNumCell; omega))
        (by unfold gridNumCell; omega) (by unfold gridNumCell; omega)).trans (hnum j))
      (fun j => (hregs' (gridDenCell j) (Or.inl (by unfold gridDenCell gridNumCell; omega))
        (by unfold gridDenCell gridNumCell; omega) (by unfold gridDenCell gridNumCell; omega)).trans (hden j))
    refine ⟨out, ?_, ?_, ?_, ?_⟩
    · have steps : (8 * d + 5) * (remaining + 1) + 4 = fuel + 2 + 8 * d + 3 := by
        dsimp [fuel]
        ring
      rw [steps]
      exact hprestep.trans (hcolsStep.trans (htailStep.trans hrest))
    · simpa only [hN] using hfinal
    · intro r hr hlt i hi
      by_cases h : r = row
      · subst r
        have ha : (1 : ℤ) + 2 * ((row * d + i : ℕ) : ℤ) = (place : ℤ) + 2 * (i : ℤ) := by
          unfold place gridRowAddress
          push_cast
          ring
        have hb : (2 : ℤ) + 2 * ((row * d + i : ℕ) : ℤ) = (place : ℤ) + 2 * (i : ℤ) + 1 := by
          linarith
        have hout (a : ℤ) (ha₀ : 0 < a) (ha₁ : a < (place : ℤ) + 2 * (d : ℤ)) : out a = m₁ a := by
          have hlim : a < (gridRowAddress d (row + 1) : ℤ) := by rw [hrowStep]; push_cast; exact ha₁
          simpa only [m₂, gridRowNextMemory, if_neg (show a ≠ -12 by omega)] using hpreserve a ha₀ hlim
        rw [ha, hb, hout _ (by omega) (by omega), hout _ (by omega) (by omega)]
        simpa only [Nat.zero_add] using hcells i hi
      · exact hmore r (by omega) (by rw [hN]; exact hlt) i hi
    · intro a hp ha
      have ha' : a < (gridRowAddress d (row + 1) : ℤ) := by
        rw [hrowStep]
        push_cast
        omega
      rw [hpreserve a hp ha', show m₂ a = m₁ a by simp [m₂, gridRowNextMemory, show a ≠ -12 by omega]]
      exact (hcolsFrame a (Or.inr (by omega)) (Or.inl ha)).trans (hpreFrame a (by omega) (by omega))


private theorem canonicalGridRadix_le_scale {d ℓ : ℕ} (hd : 1 ≤ d) :
    canonicalGridRadix ℓ d ≤ 2 ^ ℓ := by
  have hpos : 0 < (2 : ℕ) ^ ℓ := by positivity
  exact Nat.succ_le_of_lt (Nat.div_lt_self hpos (by omega : 1 < 2 * d))

private theorem gridJobWords_eq (J : List ℕ) :
    J.map (fun x : ℤ => x) = J.map (fun x : ℕ => (x : ℤ)) := by
  induction J with
  | nil => rfl
  | cons j rest ih =>
    change (j : ℤ) :: (rest.map fun x : ℤ => x) = (j : ℤ) :: (rest.map fun x : ℕ => (x : ℤ))
    rw [ih]

private theorem grid_scale_le_maxWord {d ℓ a : ℕ} (hd : 1 ≤ d) (J : List ℕ)
    (κ : Fin d → ℚ) (J' : Finset (Fin J.length)) (S' : List (Fin d → ℚ))
    (hjobs : JobsInRange ℓ J) (hκ : KappaAdmissible a ℓ κ)
    (htotal : ((d : ℚ) + 1) / d * ((∑ i, κ i) * 2 ^ ℓ) ≤ (J.sum : ℚ)) :
    2 ^ ℓ ≤ maxWord (certInput ℓ J κ J' S') := by
  classical
  have hn : J ≠ [] := by
    intro hj
    have h : (0 : ℚ) < ∑ i, κ i := by
      apply Finset.sum_pos'
      · intro i _
        exact zero_le_one.trans (hκ.2 i).1
      · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, zero_lt_one.trans_le (hκ.2 ⟨0, by omega⟩).1⟩
    have hdq : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
    have hp : (0 : ℚ) < ((d : ℚ) + 1) / d * ((∑ i, κ i) * 2 ^ ℓ) := by positivity
    simp [hj] at htotal
    linarith
  obtain ⟨x, hx⟩ : ∃ x ∈ J, True := by
    cases J with
    | nil => exact (hn rfl).elim
    | cons x rest => exact ⟨x, by simp, trivial⟩
  have hw : (x : ℤ) ∈ certInput ℓ J κ J' S' := by
    have hm := List.mem_map_of_mem (f := fun x : ℕ => (x : ℤ)) hx.1
    simp only [certInput, gridJobWords_eq, List.append_assoc, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr (Or.inl hm))
  exact (hjobs x hx.1).1.trans (by simpa using gridMaxWord_ge_of_mem hw)

private theorem grid_size_bounds {d ℓ n M w : ℕ} (hd : 1 ≤ d) (hM : 2 ^ ℓ ≤ M)
    (hw : widthMin (3 * d + 4) n M ≤ w) :
    let R := canonicalGridRadix ℓ d
    let B := 2 ^ (w - 1)
    0 < w ∧ ℓ < B ∧ 2 * d < B ∧ n + 2 + 2 * d < B ∧
    R < B ∧ R ^ d < B ∧ gridRowAddress d (R ^ d) < B ∧
    0 < R ∧ M < B ∧ (∀ i < R, (2 ^ ℓ + i) * M < B) := by
  dsimp only
  let X := n + M + 2
  let R := canonicalGridRadix ℓ d
  let B := 2 ^ (w - 1)
  have hX : 2 ≤ X := by unfold X; omega
  have hXB : X ^ (3 * d + 2) < B := grid_signed_width (k := 3 * d + 2) hw
  have hW : 0 < w := by
    have h := (show (3 * d + 4) * (Nat.log2 (n + M + 2) + 1) ≤ w from hw)
    exact (Nat.mul_pos (by omega) (by omega)).trans_le h
  have hRX : R ≤ X := (canonicalGridRadix_le_scale hd).trans (hM.trans (by unfold X; omega))
  have hN : R ^ d ≤ X ^ d := Nat.pow_le_pow_left hRX d
  have hpow {e : ℕ} (he : e ≤ 3 * d + 2) : X ^ e < B :=
    (Nat.pow_le_pow_right (by omega : 0 < X) he).trans_lt hXB
  have hX' : X < B := by simpa using hpow (e := 1) (by omega)
  have hDX : 2 * d + 1 ≤ X ^ (2 * d + 1) := (Nat.lt_pow_self (n := 2 * d + 1) (by omega : 1 < X)).le
  have hN₀ : 1 ≤ X ^ d := one_le_pow₀ (by omega)
  have hA : gridRowAddress d (R ^ d) < B := by
    apply lt_of_le_of_lt _ (hpow (e := 3 * d + 1) (by omega))
    calc
      _ ≤ 1 + 2 * (X ^ d * d) := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hN)) _
      _ ≤ X ^ d + 2 * (X ^ d * d) := Nat.add_le_add_right hN₀ _
      _ = X ^ d * (2 * d + 1) := by ring
      _ ≤ X ^ d * X ^ (2 * d + 1) := Nat.mul_le_mul_left _ hDX
      _ = X ^ (3 * d + 1) := by rw [← pow_add]; congr 1; omega
  have hinput : n + 2 + 2 * d < B := by
    apply lt_of_le_of_lt _ (hpow (e := 2 * d + 2) (by omega))
    calc
      _ ≤ X + X * (2 * d) := by
        apply Nat.add_le_add (by unfold X; omega)
        exact Nat.le_mul_of_pos_left _ (by omega)
      _ = X * (2 * d + 1) := by ring
      _ ≤ X * X ^ (2 * d + 1) := Nat.mul_le_mul_left _ hDX
      _ = X ^ (2 * d + 2) := (pow_succ' X (2 * d + 1)).symm
  have hMX : M ≤ X := by unfold X; omega
  have hℓ : ℓ < B := ((Nat.lt_pow_self (n := ℓ) (by decide : 1 < 2)).trans_le (hM.trans hMX)).trans hX'
  refine ⟨hW, hℓ, by omega, hinput, hRX.trans_lt hX', hN.trans_lt (hpow (by omega)), hA, by
    unfold canonicalGridRadix
    exact Nat.succ_pos _, ?_, ?_⟩
  · exact lt_of_le_of_lt (by unfold X; omega) hX'
  · intro i hi
    have ht : 2 ^ ℓ + i ≤ X * X := by
      have hs : 2 ^ ℓ ≤ X := hM.trans (by unfold X; omega)
      have hm := Nat.mul_le_mul_right X hX
      omega
    apply lt_of_le_of_lt _ (hpow (e := 3) (by omega))
    calc
      _ ≤ (X * X) * X := Nat.mul_le_mul ht (by unfold X; omega)
      _ = X ^ 3 := by ring

private theorem grid_outRat_exact {d ℓ w : ℕ} (κ : Fin d → ℚ) (mem : ℤ → BitVec w)
    (num den : ℕ → ℕ)
    (hnum : ∀ i : Fin d, (num i.val : ℤ) = (κ i).num)
    (hden : ∀ i : Fin d, den i.val = (κ i).den)
    (hrad : 0 < canonicalGridRadix ℓ d)
    (hcount : outCount mem = canonicalGridRadix ℓ d ^ d)
    (hcells : ∀ r < outCount mem, ∀ i : Fin d,
        (mem (1 + 2 * ((r * d + i.val : ℕ) : ℤ))).toNat =
          (2 ^ ℓ + (r / canonicalGridRadix ℓ d ^ i.val) % canonicalGridRadix ℓ d) * num i.val ∧
        (mem (2 + 2 * ((r * d + i.val : ℕ) : ℤ))).toNat = den i.val) :
    outRatSet d mem = Set.range (canonicalGridPoint ℓ κ) := by
  let R := canonicalGridRadix ℓ d
  have hvec (r : ℕ) (hr : r < outCount mem) :
      outRatVec d mem r = canonicalGridPoint ℓ κ (radixDigits R hrad d r) := by
    funext i
    have hc := hcells r hr i
    simp only [outRatVec, hc.1, hc.2, canonicalGridPoint, radixDigits_val, hden, Nat.cast_mul]
    rw [mul_div_assoc, Rat.cast_def]
    have hn : (num i.val : ℝ) = ((κ i).num : ℝ) := by exact_mod_cast hnum i
    rw [hn]
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨radixDigits R hrad d r, (hvec r hr).symm⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨r, hr, he⟩ := radixDigits_surjective R hrad d g
    have hr' : r < outCount mem := by rw [hcount]; exact hr
    exact ⟨r, hr', by rw [hvec r hr', he]⟩


private theorem grid_flatRatWords_length (qs : List ℚ) :
    (qs.flatMap ratWords).length = 2 * qs.length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.flatMap_cons, List.length_append, ratWords, List.length_cons, List.length_nil, ih]
    omega

private theorem grid_flatRatWords_index (qs : List ℚ) (j : ℕ) (hj : j < qs.length) :
    (qs.flatMap ratWords).getD (2 * j) 0 = (qs.getD j 0).num ∧
      (qs.flatMap ratWords).getD (2 * j + 1) 0 = ((qs.getD j 0).den : ℤ) := by
  induction qs generalizing j with
  | nil => simp at hj
  | cons q qs ih =>
    cases j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j =>
      have hn : j < qs.length := by simp only [List.length_cons] at hj; omega
      have he₀ : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
      have he₁ : 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 := by omega
      simpa only [List.flatMap_cons, ratWords, List.cons_append, List.nil_append, he₀, he₁,
        List.getD_cons_succ] using ih j hn

private theorem grid_ratVec_length {d : ℕ} (κ : Fin d → ℚ) : (ratVecWords κ).length = 2 * d := by
  simp only [ratVecWords, ← List.flatMap_map, grid_flatRatWords_length, List.length_map, List.length_finRange]

private theorem grid_ratVec_index {d : ℕ} (κ : Fin d → ℚ) (i : Fin d) :
    (ratVecWords κ).getD (2 * i.val) 0 = (κ i).num ∧
      (ratVecWords κ).getD (2 * i.val + 1) 0 = ((κ i).den : ℤ) := by
  let qs := (List.finRange d).map κ
  have hlen : i.val < qs.length := by simp [qs]
  have hq : qs.getD i.val 0 = κ i := by
    simp [qs]
  simpa only [qs, List.flatMap_map, Function.comp_def, ratVecWords, ← hq] using
    grid_flatRatWords_index qs i.val hlen

private theorem grid_certWords_index {d : ℕ} (ℓ : ℕ) (J : List ℕ) (κ : Fin d → ℚ)
    (J' : Finset (Fin J.length)) (S' : List (Fin d → ℚ)) (i : Fin d) :
    (certInput ℓ J κ J' S').getD (J.length + 2 + 2 * i.val) 0 = (κ i).num ∧
    (certInput ℓ J κ J' S').getD (J.length + 2 + 2 * i.val + 1) 0 = ((κ i).den : ℤ) := by
  have h (j : ℕ) (hj : j < 2 * d) :
      (certInput ℓ J κ J' S').getD (J.length + 2 + j) 0 = (ratVecWords κ).getD j 0 := by
    rw [show J.length + 2 + j = (J.length + j) + 1 + 1 by omega]
    simp only [certInput, gridJobWords_eq, List.append_assoc, List.getD_cons_succ]
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_map, Nat.add_sub_cancel_left]
    rw [List.getD_append _ _ _ _ (by rwa [grid_ratVec_length])]
  constructor
  · exact (h _ (by have := i.isLt; omega)).trans (grid_ratVec_index κ i).1
  · rw [show J.length + 2 + 2 * i.val + 1 = J.length + 2 + (2 * i.val + 1) by omega]
    exact (h _ (by have := i.isLt; omega)).trans (grid_ratVec_index κ i).2

private theorem grid_certWords_ratBounds {d : ℕ} (ℓ : ℕ) (J : List ℕ) (κ : Fin d → ℚ)
    (J' : Finset (Fin J.length)) (S' : List (Fin d → ℚ)) (i : Fin d) :
    (κ i).num.natAbs ≤ maxWord (certInput ℓ J κ J' S') ∧
      (κ i).den ≤ maxWord (certInput ℓ J κ J' S') := by
  have hf (j : ℕ) (hj : j < 2 * d) : J.length + 2 + j < (certInput ℓ J κ J' S').length := by
    simp only [certInput, gridJobWords_eq, List.length_cons, List.length_append, List.length_map,
      grid_ratVec_length, List.length_finRange]
    omega
  have hf₁ := hf (2 * i.val) (by have := i.isLt; omega)
  have hf₂ : J.length + 2 + 2 * i.val + 1 < (certInput ℓ J κ J' S').length := by
    have h := hf (2 * i.val + 1) (by have := i.isLt; omega)
    omega
  have hi₁ := (grid_certWords_index ℓ J κ J' S' i).1
  have hi₂ := (grid_certWords_index ℓ J κ J' S' i).2
  rw [List.getD_eq_getElem _ _ hf₁] at hi₁
  rw [List.getD_eq_getElem _ _ hf₂] at hi₂
  constructor
  · rw [← hi₁]
    exact gridMaxWord_ge_of_mem (List.getElem_mem hf₁)
  · have h := gridMaxWord_ge_of_mem (List.getElem_mem hf₂)
    rw [hi₂, Int.natAbs_natCast] at h
    exact h


private def gridBootMemory {w : ℕ} (m : ℤ → BitVec w) (ℓ : ℕ) : ℤ → BitVec w :=
  fun a => if a = -5 then BitVec.ofNat w 1 else
    if a = -4 then BitVec.ofNat w ℓ else
    if a = -3 then BitVec.ofInt w (-1) else
    if a = -2 then 0 else if a = -1 then BitVec.ofNat w 1 else m a

private theorem gridBoot_exec {w : ℕ} (P : List Instr) (ω : Coins)
    (pc fuel coins ℓ : ℕ) (m : ℤ → BitVec w)
    (hbody : GridCodeAt P pc gridBoot) (h0 : m 0 = BitVec.ofNat w ℓ) :
    exec P ω (fuel + gridBoot.length) pc coins m =
      exec P ω fuel (pc + gridBoot.length) coins (gridBootMemory m ℓ) := by
  have c0 : P.getD pc .halt = .one (-1) := by simpa [gridBoot] using hbody 0 (by decide)
  have c1 : P.getD (pc + 1) .halt = .sub (-2) (-1) (-1) := by simpa [gridBoot] using hbody 1 (by decide)
  have c2 : P.getD (pc + 2) .halt = .sub (-3) (-2) (-1) := by simpa [gridBoot] using hbody 2 (by decide)
  have c3 : P.getD (pc + 3) .halt = .add (-4) 0 (-2) := by simpa [gridBoot] using hbody 3 (by decide)
  have c4 : P.getD (pc + 4) .halt = .add (-5) (-1) (-2) := by simpa [gridBoot] using hbody 4 (by decide)
  have hneg : (0#w : BitVec w) - 1 = BitVec.ofInt w (-1) := by
    simpa using (gridWord_sub (w := w) 0 1)
  change exec P ω (fuel + 5) pc coins m = exec P ω fuel (pc + 5) coins _
  conv_lhs =>
    rw [exec]
    simp only [c0]
    rw [exec]
    simp (config := { decide := true }) only [c1, if_true, BitVec.sub_self, Nat.add_assoc]
    rw [exec]
    simp (config := { decide := true }) only [c2, if_true, if_false, hneg, Nat.add_assoc]
    rw [exec]
    simp (config := { decide := true }) only [c3, if_false, h0, BitVec.add_zero, Nat.add_assoc]
    rw [exec]
    simp (config := { decide := true }) only [c4, if_true, if_false, BitVec.add_zero, Nat.add_assoc]
  rfl

private def gridRepeatInstruction (mult : Bool) (dst src : ℤ) : Instr :=
  if mult then .mul dst dst src else .add dst dst src

private theorem gridRepeat_exec {w : ℕ} (P : List Instr) (ω : Coins)
    (pc fuel coins length a b : ℕ) (dst src : ℤ) (hds : dst ≠ src) (mult : Bool)
    (m : ℤ → BitVec w)
    (hbody : GridCodeAt P pc (List.replicate length (gridRepeatInstruction mult dst src)))
    (ha : m dst = BitVec.ofNat w a) (hb : m src = BitVec.ofNat w b) :
    exec P ω (fuel + length) pc coins m =
      exec P ω fuel (pc + length) coins
        (gridUpdate m dst (BitVec.ofNat w (if mult then a * b ^ length else a + length * b))) := by
  induction length generalizing pc a m with
  | zero =>
    have hm : gridUpdate m dst (BitVec.ofNat w (if mult then a * b ^ 0 else a + 0 * b)) = m := by
      funext j
      by_cases h : j = dst <;> cases mult <;> simp [gridUpdate, h, ha]
    rw [hm]
    simp
  | succ length ih =>
    have hb' : GridCodeAt P pc ([gridRepeatInstruction mult dst src] ++
        List.replicate length (gridRepeatInstruction mult dst src)) := hbody
    obtain ⟨hhead, htail⟩ := hb'.split
    have hhead' : P.getD pc .halt = gridRepeatInstruction mult dst src := by
      simpa using hhead 0 (by simp)
    let nxt := if mult then a * b else a + b
    let m₀ := gridUpdate m dst (BitVec.ofNat w nxt)
    have hstep : exec P ω (fuel + (length + 1)) pc coins m =
        exec P ω (fuel + length) (pc + 1) coins m₀ := by
      rw [Nat.add_succ fuel length, exec]
      rw [hhead']
      cases mult <;>
        simp [gridRepeatInstruction, ha, hb, m₀, nxt,
          BitVec.ofNat_add_ofNat, BitVec.ofNat_mul_ofNat] <;> rfl
    have hr := ih (pc + 1) nxt m₀ htail (by simp [m₀, gridUpdate])
      (by simpa [m₀, gridUpdate, Ne.symm hds] using hb)
    rw [hstep, hr]
    have hp : pc + 1 + length = pc + (length + 1) := by omega
    rw [hp]
    congr 1
    funext j
    have hv : (if mult then nxt * b ^ length else nxt + length * b) =
        (if mult then a * b ^ (length + 1) else a + (length + 1) * b) := by
      cases mult <;> simp only [Bool.false_eq_true, if_false, if_true, nxt, pow_succ'] <;> ring
    by_cases hj : j = dst <;> simp [gridUpdate, m₀, hj, hv]

private def gridReadPointerMemory {w : ℕ} (m : ℤ → BitVec w) (d n : ℕ) : ℤ → BitVec w :=
  gridUpdate (gridUpdate m (-7) (BitVec.ofNat w (2 * d))) (-9) (BitVec.ofNat w (n + 2))

private theorem gridReadPointer_exec {w : ℕ} (P : List Instr) (ω : Coins)
    (pc fuel coins d n : ℕ) (m : ℤ → BitVec w)
    (hbody : GridCodeAt P pc gridReadPointer)
    (h1 : m (-1) = BitVec.ofNat w 1) (h6 : m (-6) = BitVec.ofNat w d)
    (hn : m 1 = BitVec.ofNat w n) :
    exec P ω (fuel + 3) pc coins m =
      exec P ω fuel (pc + 3) coins (gridReadPointerMemory m d n) := by
  have c0 : P.getD pc .halt = .add (-7) (-6) (-6) := by simpa [gridReadPointer] using hbody 0 (by decide)
  have c1 : P.getD (pc + 1) .halt = .add (-9) 1 (-1) := by simpa [gridReadPointer] using hbody 1 (by decide)
  have c2 : P.getD (pc + 2) .halt = .add (-9) (-9) (-1) := by simpa [gridReadPointer] using hbody 2 (by decide)
  have ht : m (-6) + m (-6) = BitVec.ofNat w (2 * d) := by
    rw [h6, ← BitVec.ofNat_add, two_mul]
  conv_lhs =>
    rw [exec]
    simp only [c0, ht]
    rw [exec]
    simp (config := { decide := true }) only [c1, if_false, hn, h1, BitVec.ofNat_add_ofNat, Nat.add_assoc]
    rw [exec]
    simp (config := { decide := true }) only [c2, if_true, if_false, h1, BitVec.ofNat_add_ofNat, Nat.add_assoc]
  rw [show pc + (1 + (1 + 1)) = pc + 3 by rfl]
  congr 1
  funext j
  by_cases hj : j = -9 <;> simp [gridReadPointerMemory, gridUpdate, hj]


private def gridReadPairMemory {w : ℕ} (m : ℤ → BitVec w) (i place num den : ℕ) :
    ℤ → BitVec w :=
  gridUpdate (gridUpdate (gridUpdate m (gridNumCell i) (BitVec.ofNat w num))
    (gridDenCell i) (BitVec.ofNat w den)) (-9) (BitVec.ofNat w (place + 2))

private theorem gridReadPair_exec {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (pc fuel coins i place num den : ℕ) (m : ℤ → BitVec w)
    (hbody : GridCodeAt P pc (gridReadPair i)) (hp : place + 1 < 2 ^ (w - 1))
    (h1 : m (-1) = BitVec.ofNat w 1) (h9 : m (-9) = BitVec.ofNat w place)
    (hn : m (place : ℤ) = BitVec.ofNat w num) (hd : m ((place : ℤ) + 1) = BitVec.ofNat w den) :
    exec P ω (fuel + 4) pc coins m =
      exec P ω fuel (pc + 4) coins (gridReadPairMemory m i place num den) := by
  have c0 : P.getD pc .halt = .load (gridNumCell i) (-9) := by simpa [gridReadPair] using hbody 0 (by simp [gridReadPair])
  have c1 : P.getD (pc + 1) .halt = .add (-9) (-9) (-1) := by simpa [gridReadPair] using hbody 1 (by simp [gridReadPair])
  have c2 : P.getD (pc + 2) .halt = .load (gridDenCell i) (-9) := by simpa [gridReadPair] using hbody 2 (by simp [gridReadPair])
  have c3 : P.getD (pc + 3) .halt = .add (-9) (-9) (-1) := by simpa [gridReadPair] using hbody 3 (by simp [gridReadPair])
  have hn' : gridNumCell i ≤ -20 := by unfold gridNumCell; omega
  have hd' : gridDenCell i ≤ -20 := by unfold gridDenCell gridNumCell; omega
  have ha : (BitVec.ofNat w place).toInt = (place : ℤ) := gridNatInt hw (by omega)
  have hb : (BitVec.ofNat w (place + 1)).toInt = (place : ℤ) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using gridNatInt hw hp
  conv_lhs =>
    rw [exec]
    simp only [c0, h9, ha, hn]
    rw [exec]
    simp (disch := omega) only [c1, if_true, if_false, if_neg, h1, h9, BitVec.ofNat_add_ofNat, Nat.add_assoc]
    rw [exec]
    simp (disch := omega) only [c2, if_true, if_false, if_pos, if_neg, hb, hd, Nat.add_assoc]
    rw [exec]
    simp (disch := omega) only [c3, if_true, if_false, if_pos, if_neg, h1, BitVec.ofNat_add_ofNat, Nat.add_assoc]
  congr 1

private theorem gridReadListLength (i n : ℕ) :
    ((List.range' i n).flatMap gridReadPair).length = 4 * n := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    simp only [List.range'_succ, List.flatMap_cons, List.length_append, ih, gridReadPair,
      List.length_cons, List.length_nil, Nat.mul_succ]
    omega

private theorem gridReadPairs_exec {w : ℕ} (hw : 0 < w) (P : List Instr) (ω : Coins)
    (pc fuel coins start n place : ℕ) (num den : ℕ → ℕ) (m : ℤ → BitVec w)
    (hbody : GridCodeAt P pc ((List.range' start n).flatMap gridReadPair))
    (hp : place + 2 * n ≤ 2 ^ (w - 1))
    (h1 : m (-1) = BitVec.ofNat w 1) (h9 : m (-9) = BitVec.ofNat w place)
    (hdata : ∀ j < n,
      m ((place : ℤ) + 2 * (j : ℤ)) = BitVec.ofNat w (num (start + j)) ∧
      m ((place : ℤ) + 2 * (j : ℤ) + 1) = BitVec.ofNat w (den (start + j))) :
    ∃ out,
      exec P ω (fuel + 4 * n) pc coins m = exec P ω fuel (pc + 4 * n) coins out ∧
      (∀ j < n,
        out (gridNumCell (start + j)) = BitVec.ofNat w (num (start + j)) ∧
        out (gridDenCell (start + j)) = BitVec.ofNat w (den (start + j))) ∧
      (∀ a : ℤ, a ≠ -9 → (∀ j < n, a ≠ gridNumCell (start + j) ∧ a ≠ gridDenCell (start + j)) →
        out a = m a) := by
  induction n generalizing pc start place m with
  | zero => exact ⟨m, by simp, by simp, by simp⟩
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons] at hbody
    obtain ⟨hhead, htail⟩ := hbody.split
    let mid := gridReadPairMemory m start place (num start) (den start)
    have hd₀ := hdata 0 (by omega)
    have hstep := gridReadPair_exec hw P ω pc (fuel + 4 * n) coins start place (num start) (den start)
      m hhead (by omega) h1 h9
      (by simpa only [Nat.cast_zero, mul_zero, add_zero, Nat.add_zero] using hd₀.1)
      (by simpa only [Nat.cast_zero, mul_zero, add_zero, Nat.add_zero] using hd₀.2)
    have hframe (a : ℤ) (h9a : a ≠ -9) (hn : a ≠ gridNumCell start) (hd : a ≠ gridDenCell start) :
        mid a = m a := by simp only [mid, gridReadPairMemory, gridUpdate, if_neg h9a, if_neg hn, if_neg hd]
    have htail' : GridCodeAt P (pc + 4) ((List.range' (start + 1) n).flatMap gridReadPair) := htail
    have hnext (j : ℕ) (hj : j < n) :
        mid (((place + 2 : ℕ) : ℤ) + 2 * (j : ℤ)) = BitVec.ofNat w (num (start + 1 + j)) ∧
        mid (((place + 2 : ℕ) : ℤ) + 2 * (j : ℤ) + 1) = BitVec.ofNat w (den (start + 1 + j)) := by
      have h := hdata (j + 1) (by omega)
      have hbase : ((place + 2 : ℕ) : ℤ) + 2 * (j : ℤ) = (place : ℤ) + 2 * (j + 1 : ℕ) := by push_cast; omega
      have hn := hframe (((place + 2 : ℕ) : ℤ) + 2 * (j : ℤ)) (by omega)
        (by unfold gridNumCell; omega) (by unfold gridDenCell gridNumCell; omega)
      have hd := hframe (((place + 2 : ℕ) : ℤ) + 2 * (j : ℤ) + 1) (by omega)
        (by unfold gridNumCell; omega) (by unfold gridDenCell gridNumCell; omega)
      have hs : start + (j + 1) = start + 1 + j := by omega
      rw [hn, hd, hbase, ← hs]
      exact h
    obtain ⟨out, hrun, hvals, hpres⟩ := ih (pc + 4) (start + 1) (place + 2) mid htail' (by omega)
      ((hframe (-1) (by decide) (by unfold gridNumCell; omega)
        (by unfold gridDenCell gridNumCell; omega)).trans h1)
      (by simp [mid, gridReadPairMemory, gridUpdate]) hnext
    refine ⟨out, ?_, ?_, ?_⟩
    · convert (show exec P ω ((fuel + 4 * n) + 4) pc coins m =
          exec P ω fuel (pc + 4 + 4 * n) coins out from hstep.trans hrun) using 2 <;> omega
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero]
        rw [hpres _ (by unfold gridNumCell; omega) (by
          intro j hj; unfold gridDenCell gridNumCell; omega),
          hpres _ (by unfold gridDenCell gridNumCell; omega) (by
            intro j hj; unfold gridDenCell gridNumCell; omega)]
        simp (disch := omega) only [mid, gridReadPairMemory, gridUpdate, gridNumCell, gridDenCell,
          if_neg, if_true, and_self]
      | succ j =>
        have hs : start + (j + 1) = start + 1 + j := by omega
        rw [hs]
        exact hvals j (by omega)
    · intro a h9a ha
      exact (hpres a h9a (by
        intro j hj
        have h := ha (j + 1) (by omega)
        simpa only [show start + (j + 1) = start + 1 + j by omega] using h)).trans
        (hframe a h9a (by simpa using (ha 0 (by omega)).1) (by simpa using (ha 0 (by omega)).2))


private def gridCountBootMemory {w : ℕ} (m : ℤ → BitVec w) (radix : ℕ) : ℤ → BitVec w :=
  fun a => if a = -13 then BitVec.ofNat w 1 else
    if a = -12 then 0 else if a = -11 then BitVec.ofNat w 1 else
    if a = -10 then BitVec.ofNat w radix else m a

private theorem gridCountBoot_exec {w : ℕ} (P : List Instr) (ω : Coins)
    (pc fuel coins scale d : ℕ) (m : ℤ → BitVec w)
    (hbody : GridCodeAt P pc gridCountBoot)
    (hscale : scale < 2 ^ w) (hd : 2 * d < 2 ^ w)
    (h1 : m (-1) = BitVec.ofNat w 1) (hz : m (-2) = 0)
    (h5 : m (-5) = BitVec.ofNat w scale) (h7 : m (-7) = BitVec.ofNat w (2 * d)) :
    exec P ω (fuel + 5) pc coins m =
      exec P ω fuel (pc + 5) coins (gridCountBootMemory m (scale / (2 * d) + 1)) := by
  have c0 : P.getD pc .halt = .udiv (-10) (-5) (-7) := by simpa [gridCountBoot] using hbody 0 (by decide)
  have c1 : P.getD (pc + 1) .halt = .add (-10) (-10) (-1) := by simpa [gridCountBoot] using hbody 1 (by decide)
  have c2 : P.getD (pc + 2) .halt = .add (-11) (-1) (-2) := by simpa [gridCountBoot] using hbody 2 (by decide)
  have c3 : P.getD (pc + 3) .halt = .add (-12) (-2) (-2) := by simpa [gridCountBoot] using hbody 3 (by decide)
  have c4 : P.getD (pc + 4) .halt = .add (-13) (-1) (-2) := by simpa [gridCountBoot] using hbody 4 (by decide)
  conv_lhs =>
    rw [exec]
    simp only [c0, h5, h7, gridWord_div hscale hd]
    rw [exec]
    simp (config := { decide := true }) only [c1, if_true, if_false, h1,
      BitVec.ofNat_add_ofNat, Nat.add_assoc]
    rw [exec]
    simp (config := { decide := true }) only [c2, if_true, if_false, h1, hz, BitVec.add_zero, Nat.add_assoc]
    rw [exec]
    simp (config := { decide := true }) only [c3, if_true, if_false, hz, BitVec.add_zero, Nat.add_assoc]
    rw [exec]
    simp (config := { decide := true }) only [c4, if_true, if_false, h1, hz, BitVec.add_zero, Nat.add_assoc]
  congr 1
  funext j
  by_cases h : j = -10 <;> simp [gridCountBootMemory, h]

private def gridProgramFuel (ℓ d : ℕ) : ℕ :=
  20 + 6 * d + 5 * ℓ + (8 * d + 5) * (canonicalGridRadix ℓ d) ^ d


private theorem gridSetup_length (d : ℕ) : (gridSetup d).length = 8 + 5 * d := by
  simp only [gridSetup, List.length_append, List.length_replicate, gridBoot, gridReadPointer,
    List.length_cons, List.length_nil, List.range_eq_range', gridReadListLength]
  omega

set_option maxHeartbeats 1800000 in
private theorem gridProgram_exec {w : ℕ} (hw : 0 < w) (ω : Coins)
    (ℓ d n : ℕ) (num den : ℕ → ℕ) (input : ℤ → BitVec w)
    (hℓ : ℓ < 2 ^ (w - 1)) (hscale : 2 ^ ℓ < 2 ^ w) (hd : 2 * d < 2 ^ w)
    (hinput : n + 2 + 2 * d ≤ 2 ^ (w - 1))
    (hr : 0 < canonicalGridRadix ℓ d) (hrw : canonicalGridRadix ℓ d < 2 ^ w)
    (hrows : canonicalGridRadix ℓ d ^ d < 2 ^ (w - 1))
    (haddr : gridRowAddress d (canonicalGridRadix ℓ d ^ d) ≤ 2 ^ (w - 1))
    (h0 : input 0 = BitVec.ofNat w ℓ) (h1 : input 1 = BitVec.ofNat w n) (h6 : input (-6) = 0)
    (hdata : ∀ i < d,
      input ((n + 2 : ℕ) + 2 * (i : ℤ)) = BitVec.ofNat w (num i) ∧
      input ((n + 2 : ℕ) + 2 * (i : ℤ) + 1) = BitVec.ofNat w (den i))
    (hnum : ∀ i < d, num i < 2 ^ w) (hden : ∀ i < d, den i < 2 ^ w) :
    ∃ out,
      exec (gridProgram d) ω (gridProgramFuel ℓ d) 0 0 input = some out ∧
      out 0 = BitVec.ofNat w (canonicalGridRadix ℓ d ^ d) ∧
      (∀ r < canonicalGridRadix ℓ d ^ d, ∀ i < d,
        out (1 + 2 * ((r * d + i : ℕ) : ℤ)) =
          BitVec.ofNat w ((2 ^ ℓ + (r / canonicalGridRadix ℓ d ^ i) % canonicalGridRadix ℓ d) * num i) ∧
        out (2 + 2 * ((r * d + i : ℕ) : ℤ)) = BitVec.ofNat w (den i)) := by
  let P := gridProgram d
  let R := canonicalGridRadix ℓ d
  let N := R ^ d
  let sp := (gridSetup d).length
  let rowsPc := sp + 6 + (gridCountSetup d).length
  have hP : GridCodeAt P 0 (gridSetup d ++ (gridPowerLoop sp ++
      (gridCountSetup d ++ gridWriteLoop d rowsPc))) := by
    intro j _
    simp only [Nat.zero_add, P, gridProgram, sp, rowsPc, List.append_assoc]
    rfl
  obtain ⟨hs, hrem⟩ := hP.split
  obtain ⟨hpowerCode, hrem⟩ := hrem.split
  obtain ⟨hcountCode, hrowsCode⟩ := hrem.split
  have hsetup : GridCodeAt P 0 (gridBoot ++
      (List.replicate d (gridRepeatInstruction false (-6) (-1)) ++
        (gridReadPointer ++ (List.range' 0 d).flatMap gridReadPair))) := by
    simpa only [gridSetup, List.range_eq_range', List.append_assoc, gridRepeatInstruction, Bool.false_eq_true,
      if_false] using hs
  obtain ⟨hb, hrem⟩ := hsetup.split
  obtain ⟨hdim, hrem⟩ := hrem.split
  obtain ⟨hptr, hcopy⟩ := hrem.split
  have hdim' : GridCodeAt P 5 (List.replicate d (gridRepeatInstruction false (-6) (-1))) := hdim
  have hptr' : GridCodeAt P (5 + d) gridReadPointer := by
    simpa only [gridBoot, List.length_cons, List.length_nil, Nat.zero_add, List.length_replicate] using hptr
  have hcopy' : GridCodeAt P (5 + d + 3) ((List.range' 0 d).flatMap gridReadPair) := by
    simpa only [gridBoot, gridReadPointer, List.length_cons, List.length_nil, Nat.zero_add,
      List.length_replicate] using hcopy
  have hpowCode : ∀ i < 6, P.getD (sp + i) .halt = (gridPowerLoop sp).getD i .halt := by
    intro i hi
    simpa only [Nat.zero_add] using hpowerCode i hi
  have hcounts : GridCodeAt P (sp + 6) (gridCountBoot ++
      List.replicate d (gridRepeatInstruction true (-11) (-10))) := by
    simpa only [Nat.zero_add, gridCountSetup, gridRepeatInstruction, if_true, gridPowerLoop,
      List.length_cons, List.length_nil] using hcountCode
  obtain ⟨hcountBoot, hcountMul⟩ := hcounts.split
  have hcountMul' : GridCodeAt P (sp + 6 + 5) (List.replicate d (gridRepeatInstruction true (-11) (-10))) :=
    hcountMul
  have hrowsCode' : GridCodeAt P rowsPc (gridWriteLoop d rowsPc) := by
    simpa only [Nat.zero_add, rowsPc, gridPowerLoop, List.length_cons, List.length_nil] using hrowsCode
  let fr := (8 * d + 5) * N + 4
  let fm := fr + d
  let fc := fm + 5
  let fp := fc + (5 * ℓ + 3)
  let fq := fp + 4 * d
  let fa := fq + 3
  let fb := fa + d
  let mBoot := gridBootMemory input ℓ
  have boot := gridBoot_exec P ω 0 fb 0 ℓ input hb h0
  let mDim := gridUpdate mBoot (-6) (BitVec.ofNat w d)
  have dimStep : exec P ω fb 5 0 mBoot = exec P ω fa (5 + d) 0 mDim := by
    simpa only [fb, mDim, Bool.false_eq_true, if_false, Nat.mul_one, Nat.zero_add] using
      gridRepeat_exec P ω 5 fa 0 d 0 1 (-6) (-1) (by decide) false mBoot hdim'
        (by simpa [mBoot, gridBootMemory] using h6) (by simp [mBoot, gridBootMemory])
  let mPtr := gridReadPointerMemory mDim d n
  have ptrStep := gridReadPointer_exec P ω (5 + d) fq 0 d n mDim hptr'
    (by simp [mDim, mBoot, gridBootMemory, gridUpdate]) (by simp [mDim, gridUpdate])
    (by simpa [mDim, mBoot, gridBootMemory, gridUpdate] using h1)
  have hPtrData (a : ℤ) (ha : 0 ≤ a) : mPtr a = input a := by
    simp (disch := omega) only [mPtr, mDim, mBoot, gridReadPointerMemory, gridUpdate, gridBootMemory,
      if_neg]
  have hData' (i : ℕ) (hi : i < d) :
      mPtr ((n + 2 : ℕ) + 2 * (i : ℤ)) = BitVec.ofNat w (num (0 + i)) ∧
      mPtr ((n + 2 : ℕ) + 2 * (i : ℤ) + 1) = BitVec.ofNat w (den (0 + i)) := by
    rw [hPtrData _ (by positivity), hPtrData _ (by positivity), Nat.zero_add]
    exact hdata i hi
  obtain ⟨mRead, copyStep, hcopyVals, hcopyFrame⟩ :=
    gridReadPairs_exec hw P ω (5 + d + 3) fp 0 0 d (n + 2) num den mPtr hcopy' hinput
      (by simp [mPtr, mDim, mBoot, gridReadPointerMemory, gridUpdate, gridBootMemory])
      (by simp [mPtr, gridReadPointerMemory, gridUpdate]) hData'
  have hcopyPc : 5 + d + 3 + 4 * d = sp := by dsimp [sp]; rw [gridSetup_length]; omega
  rw [hcopyPc] at copyStep
  have hInternal (a : ℤ) (ha : -6 ≤ a) : mRead a = mDim a := by
    refine (hcopyFrame a (by omega) (fun j _ => ?_)).trans ?_
    · unfold gridDenCell gridNumCell
      omega
    · simp (disch := omega) only [mPtr, gridReadPointerMemory, gridUpdate, if_neg]
  have hOne : mRead (-1) = BitVec.ofNat w 1 := by
    rw [hInternal _ (by decide)]
    simp [mDim, mBoot, gridUpdate, gridBootMemory]
  have hZero : mRead (-2) = 0 := by
    rw [hInternal _ (by decide)]
    simp [mDim, mBoot, gridUpdate, gridBootMemory]
  have hNeg : mRead (-3) = BitVec.ofInt w (-1) := by
    rw [hInternal _ (by decide)]
    simp [mDim, mBoot, gridUpdate, gridBootMemory]
  have hEll : mRead (-4) = BitVec.ofInt w (ℓ : ℤ) := by
    rw [hInternal _ (by decide)]
    simp [mDim, mBoot, gridUpdate, gridBootMemory]
  have hAccum : mRead (-5) = BitVec.ofInt w 1 := by
    rw [hInternal _ (by decide)]
    simp [mDim, mBoot, gridUpdate, gridBootMemory]
  have hTwoD : mRead (-7) = BitVec.ofNat w (2 * d) := by
    rw [hcopyFrame _ (by decide) (fun j _ => by unfold gridDenCell gridNumCell; omega)]
    simp [mPtr, gridReadPointerMemory, gridUpdate]
  let mPower := gridPowerResult mRead ((1 : ℤ) * 2 ^ ℓ)
  have powerStep := gridPowerLoop_exec hw P ω sp fc 0 ℓ 1 mRead hpowCode (by exact_mod_cast hℓ)
    (by simpa using hOne) (by simpa using hZero) hNeg hEll hAccum
  let mCount := gridCountBootMemory mPower R
  have hPowWord : mPower (-5) = BitVec.ofNat w (2 ^ ℓ) := by
    simp only [mPower, gridPowerResult, if_neg (by decide : (-5 : ℤ) ≠ -4), if_true, one_mul]
    rw [← show ((2 ^ ℓ : ℕ) : ℤ) = (2 : ℤ) ^ ℓ by exact_mod_cast rfl, BitVec.ofInt_natCast]
  have countBoot := gridCountBoot_exec P ω (sp + 6) fm 0 (2 ^ ℓ) d mPower hcountBoot hscale hd
    (by simpa [mPower, gridPowerResult] using hOne)
    (by simpa [mPower, gridPowerResult] using hZero) hPowWord
    (by simpa [mPower, gridPowerResult] using hTwoD)
  let mReady := gridUpdate mCount (-11) (BitVec.ofNat w N)
  have countMul : exec P ω fm (sp + 6 + 5) 0 mCount = exec P ω fr rowsPc 0 mReady := by
    have hPc : sp + 6 + 5 + d = rowsPc := by
      simp only [rowsPc, gridCountSetup, gridCountBoot, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil]
      omega
    simpa only [fm, mReady, N, if_true, one_mul, hPc] using
      gridRepeat_exec P ω (sp + 6 + 5) fr 0 d 1 R (-11) (-10) (by decide) true
        mCount hcountMul' (by simp [mCount, gridCountBootMemory]) (by simp [mCount, gridCountBootMemory])
  have hbackup (a : ℤ) (ha : a ≤ -20) : mReady a = mRead a := by
    simp (disch := omega) only [mReady, gridUpdate, mCount, gridCountBootMemory, mPower, gridPowerResult,
      if_neg]
  let num' (i : ℕ) := (mRead (gridNumCell i)).toNat
  let den' (i : ℕ) := (mRead (gridDenCell i)).toNat
  have hfullnum (i : ℕ) : mReady (gridNumCell i) = BitVec.ofNat w (num' i) := by
    rw [hbackup _ (by unfold gridNumCell; omega)]
    simp [num']
  have hfullden (i : ℕ) : mReady (gridDenCell i) = BitVec.ofNat w (den' i) := by
    rw [hbackup _ (by unfold gridDenCell gridNumCell; omega)]
    simp [den']
  obtain ⟨out, writeStep, hOut, hCells, _⟩ := gridWriteRows_exec hw P ω rowsPc 0 d 0 N R
    (2 ^ ℓ) num' den' mReady hrowsCode' (by simpa using haddr) (by simpa using hrows) hrw hr
    (by simpa [mReady, gridUpdate, mCount, gridCountBootMemory, mPower, gridPowerResult] using hOne)
    (by simpa [mReady, gridUpdate, mCount, gridCountBootMemory, mPower, gridPowerResult] using hZero)
    (by simpa [mReady, gridUpdate, mCount, gridCountBootMemory, mPower, gridPowerResult] using hNeg)
    (by simpa [mReady, gridUpdate, mCount, gridCountBootMemory] using hPowWord)
    (by simp [mReady, gridUpdate, mCount, gridCountBootMemory])
    (by simp [mReady, gridUpdate]) (by simp [mReady, gridUpdate, mCount, gridCountBootMemory])
    (by simp [mReady, gridUpdate, mCount, gridCountBootMemory, gridRowAddress]) hfullnum hfullden
  refine ⟨out, ?_, by simpa only [Nat.zero_add] using hOut, ?_⟩
  · have hFuel : gridProgramFuel ℓ d = fb + gridBoot.length := by
      dsimp [gridProgramFuel, fb, fa, fq, fp, fc, fm, fr, N, R, gridBoot]
      ring
    rw [hFuel]
    exact boot.trans (dimStep.trans (ptrStep.trans (copyStep.trans
      (powerStep.trans (countBoot.trans (countMul.trans writeStep))))))
  · intro r hr' i hi
    have h := hcopyVals i hi
    simp only [Nat.zero_add] at h
    have hn : num' i = num i := by simp [num', h.1, Nat.mod_eq_of_lt (hnum i hi)]
    have hd : den' i = den i := by simp [den', h.2, Nat.mod_eq_of_lt (hden i hi)]
    simpa only [hn, hd] using hCells r (Nat.zero_le _) (by simpa using hr') i hi


private theorem grid_moreFuel {w : ℕ} (P : List Instr) (ω : Coins)
    (fuel extra pc coin : ℕ) (m out : ℤ → BitVec w) (h : exec P ω fuel pc coin m = some out) :
    exec P ω (fuel + extra) pc coin m = some out := by
  induction fuel generalizing pc coin m with
  | zero => simp [exec] at h
  | succ fuel ih =>
    cases hi : P.getD pc Instr.halt <;>
      rw [exec] at h <;> rw [Nat.succ_add, exec] <;> simp only [hi] at h ⊢ <;>
      first | exact ih _ _ _ h | exact h

private theorem gridPolylog_one (n ℓ c : ℕ) : 1 ≤ polylog2 n (epsOf ℓ) c := by
  have hlog (x : ℝ) (hx : 2 ≤ x) : 1 ≤ Real.logb 2 x := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hx
  have h₁ : 1 ≤ Real.logb 2 ((n : ℝ) + 2) :=
    hlog _ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have h₂ : 1 ≤ Real.logb 2 (2 / epsOf ℓ) := by
    apply hlog
    rw [epsOf, div_inv_eq_mul]
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le h₁ h₂)

private theorem gridFuel_bound {ℓ d : ℕ} (hd : 1 ≤ d) :
    gridProgramFuel ℓ d ≤ (30 + 14 * d) * ((2 : ℕ) ^ ℓ) ^ d := by
  let A : ℕ := 2 ^ ℓ
  have hA : 0 < A := by dsimp [A]; positivity
  have hAd : A ≤ A ^ d := by simpa using Nat.pow_le_pow_right hA hd
  have hl : ℓ ≤ A ^ d := (Nat.lt_pow_self (by decide : 1 < 2)).le.trans hAd
  have hN : canonicalGridRadix ℓ d ^ d ≤ A ^ d :=
    Nat.pow_le_pow_left (canonicalGridRadix_le_scale hd) _
  have hAd₁ : 1 ≤ A ^ d := one_le_pow₀ (by omega)
  unfold gridProgramFuel
  calc
    _ ≤ (20 + 6 * d) * A ^ d + 5 * A ^ d + (8 * d + 5) * A ^ d := by
      apply Nat.add_le_add
      · exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul_left _ hl)
      · exact Nat.mul_le_mul_left _ hN
    _ = _ := by ring

private theorem gridApprox_mono {d : ℕ} {S S' B : Set (Fin d → ℝ)} {δ D : Fin d → ℝ}
    (h : ApproxAdd S S' B δ) (hδ : δ ≤ D) : ApproxAdd S S' B D := by
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  refine ⟨h₁, h₂, h₃, h₄, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hlo, hhi⟩ := h₅ x hx
    exact ⟨y, hy, (sub_le_sub_left hδ x).trans hlo, hhi.trans (add_le_add le_rfl hδ)⟩
  · intro y hy
    obtain ⟨x, hx, hlo, hhi⟩ := h₆ y hy
    exact ⟨x, hx, (sub_le_sub_left hδ y).trans hlo, hhi.trans (add_le_add le_rfl hδ)⟩

end RelatedSchedFPTAS796.Main

open RelatedSchedFPTAS796.Main MatroidSensOracle

theorem solution (d : ℕ) (hd : 1 ≤ d) (a C₀ c₀ : ℕ) : ∃ (P : List Instr) (b C c : ℕ),
    ∀ (ℓ : ℕ) (J : List ℕ) (κ : Fin d → ℚ) (J' : Finset (Fin J.length)) (S' : List (Fin d → ℚ)),
      1 ≤ ℓ → JobsInRange ℓ J → ((d : ℚ) + 1) / d * ((∑ i, κ i) * 2 ^ ℓ) ≤ (J.sum : ℚ) →
      KappaAdmissible a ℓ κ → (∀ x ∈ S', ∀ i, 0 ≤ x i) →
      (S'.length : ℝ) ≤ C₀ * (1 / epsOf ℓ) ^ d * polylog2 J.length (epsOf ℓ) c₀ →
      IsDenseCertificate (epsOf ℓ) (fun i => (κ i : ℝ))
        (fun i => C₀ * (κ i : ℝ) * polylog2 J.length (epsOf ℓ) c₀) (jobsOf J) Finset.univ J'
        (ratToReal '' {x | x ∈ S'}) →
      ∀ w : ℕ, widthMin b J.length (maxWord (certInput ℓ J κ J' S')) ≤ w →
        ∀ ω : Coins, ∃ mem, runFor P w (certInput ℓ J κ J' S')
            (C * ((J.length : ℝ) + (1 / epsOf ℓ) ^ d) * polylog2 J.length (epsOf ℓ) c) ω
              = some mem ∧
          (outCount mem : ℝ) ≤ C * (1 / epsOf ℓ) ^ d * polylog2 J.length (epsOf ℓ) c ∧
          ApproxAdd (partialProfiles d (jobsOf J)) (outRatSet d mem) (partialBox ℓ κ)
            (fun i => C * (κ i : ℝ) * polylog2 J.length (epsOf ℓ) c) := by
  classical
  let C := 40 + 20 * d + 2 * C₀
  refine ⟨gridProgram d, 3 * d + 4, C, c₀, ?_⟩
  intro ℓ J κ J' S' hℓ hJobs hMass hκ _ _ hcert w hw ω
  let ws := certInput ℓ J κ J' S'
  let M := maxWord ws
  let Q := polylog2 J.length (epsOf ℓ) c₀
  let R := canonicalGridRadix ℓ d
  let N := R ^ d
  let A : ℝ := (2 : ℝ) ^ ℓ
  let δ (i : Fin d) := C₀ * (κ i : ℝ) * Q
  let m := loadWords w ws
  have hm : 2 ^ ℓ ≤ M := grid_scale_le_maxWord hd J κ J' S' hJobs hκ hMass
  obtain ⟨hw₀, hℓw, hdw, haddrIn, hRw, hNw, haddrOut, hR, hMw, hProd⟩ :=
    grid_size_bounds hd hm hw
  have hA_w : (2 : ℕ) ^ ℓ < 2 ^ w := gridUnsignedFit (hm.trans_lt hMw)
  have hM_w : M < 2 ^ w := gridUnsignedFit hMw
  let num (i : ℕ) := if hi : i < d then (κ ⟨i, hi⟩).num.natAbs else 0
  let den (i : ℕ) := if hi : i < d then (κ ⟨i, hi⟩).den else 0
  have hlim (i : Fin d) : num i.val ≤ M ∧ den i.val ≤ M := by
    simpa [num, den, i.isLt, M, ws] using grid_certWords_ratBounds ℓ J κ J' S' i
  have hnum (i : Fin d) : (num i.val : ℤ) = (κ i).num := by
    have hn : 0 ≤ (κ i).num := Rat.num_nonneg.mpr (zero_le_one.trans (hκ.2 i).1)
    simp [num, i.isLt, Int.natAbs_of_nonneg hn]
  have hden (i : Fin d) : den i.val = (κ i).den := by simp [den, i.isLt]
  have hData (i : ℕ) (hi : i < d) :
      m ((J.length + 2 : ℕ) + 2 * (i : ℤ)) = BitVec.ofNat w (num i) ∧
      m ((J.length + 2 : ℕ) + 2 * (i : ℤ) + 1) = BitVec.ofNat w (den i) := by
    let j : Fin d := ⟨i, hi⟩
    have h₀ : ¬(((J.length + 2 : ℕ) : ℤ) + 2 * (i : ℤ) < 0) := by omega
    have h₁ : ¬(((J.length + 2 : ℕ) : ℤ) + 2 * (i : ℤ) + 1 < 0) := by omega
    have hd₀ : (((J.length + 2 : ℕ) : ℤ) + 2 * (i : ℤ)).toNat = J.length + 2 + 2 * i := by
      omega
    have hd₁ : (((J.length + 2 : ℕ) : ℤ) + 2 * (i : ℤ) + 1).toNat = J.length + 2 + 2 * i + 1 := by
      omega
    have hwds := grid_certWords_index ℓ J κ J' S' j
    simp only [m, loadWords, if_neg h₀, if_neg h₁, hd₀, hd₁, ws]
    exact ⟨by rw [hwds.1, ← hnum j, BitVec.ofInt_natCast],
      by rw [hwds.2, ← hden j, BitVec.ofInt_natCast]⟩
  obtain ⟨out, hrun, hout, hcells⟩ := gridProgram_exec hw₀ ω ℓ d J.length num den m hℓw
    hA_w (gridUnsignedFit hdw) haddrIn.le hR (gridUnsignedFit hRw) hNw haddrOut.le
    (by simp [m, ws, loadWords, certInput])
    (by simp [m, ws, loadWords, certInput])
    (by simp [m, loadWords]) hData
    (fun i hi => (hlim ⟨i, hi⟩).1.trans_lt hM_w)
    (fun i hi => (hlim ⟨i, hi⟩).2.trans_lt hM_w)
  have hn : outCount out = N := by
    rw [outCount, hout, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (gridUnsignedFit hNw)]
  have hExact := grid_outRat_exact κ out num den hnum hden hR hn (by
    intro r hr i
    have hc := hcells r (by simpa [hn, N, R] using hr) i.val i.isLt
    have hl : (r / R ^ i.val) % R < R := Nat.mod_lt _ hR
    have hp : (2 ^ ℓ + (r / R ^ i.val) % R) * num i.val < 2 ^ w := by
      exact gridUnsignedFit (lt_of_le_of_lt (Nat.mul_le_mul_left _ (hlim i).1) (hProd _ hl))
    constructor
    · rw [hc.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]
    · rw [hc.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((hlim i).2.trans_lt hM_w)])
  have hA : 1 / epsOf ℓ = A := by simp [epsOf, A]
  have hQ : 1 ≤ Q := gridPolylog_one J.length ℓ c₀
  have hC : (30 : ℝ) + 14 * d ≤ C := by dsimp [C]; push_cast; nlinarith
  have hC₁ : (1 : ℝ) ≤ C := by linarith
  have hP₀ : 0 ≤ A ^ d := by dsimp [A]; positivity
  have hftime : (gridProgramFuel ℓ d : ℝ) ≤ C * ((J.length : ℝ) + A ^ d) * Q := by
    calc
      _ ≤ (30 + 14 * (d : ℝ)) * A ^ d := by
        dsimp [A]
        exact_mod_cast (gridFuel_bound (ℓ := ℓ) hd)
      _ ≤ C * A ^ d := mul_le_mul_of_nonneg_right hC hP₀
      _ ≤ C * ((J.length : ℝ) + A ^ d) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hQ
  have hfin : gridProgramFuel ℓ d ≤ ⌊(C * ((J.length : ℝ) + A ^ d) * Q)⌋₊ :=
    Nat.le_floor hftime
  refine ⟨out, ?_, ?_, ?_⟩
  · change runFor (gridProgram d) w ws (C * ((J.length : ℝ) + (1 / epsOf ℓ) ^ d) * Q) ω = _
    rw [hA, runFor]
    have h := grid_moreFuel (gridProgram d) ω (gridProgramFuel ℓ d)
      (⌊(C * ((J.length : ℝ) + A ^ d) * Q)⌋₊ - gridProgramFuel ℓ d) 0 0 m out hrun
    rwa [Nat.add_sub_of_le hfin] at h
  · rw [hn, hA]
    have hN : (N : ℝ) ≤ A ^ d := by
      dsimp [N, R, A]
      exact_mod_cast (Nat.pow_le_pow_left (canonicalGridRadix_le_scale (ℓ := ℓ) hd) d)
    exact hN.trans ((le_mul_of_one_le_left hP₀ hC₁).trans (le_mul_of_one_le_right (by positivity) hQ))
  · rw [hExact]
    have hκ₀ (i : Fin d) : 0 ≤ (κ i : ℝ) := by
      exact_mod_cast (zero_le_one.trans (hκ.2 i).1)
    have hδ (i : Fin d) : 0 ≤ δ i :=
      mul_nonneg (mul_nonneg (by positivity) (hκ₀ i)) (by linarith)
    apply gridApprox_mono (canonicalGrid_approximates hd J κ J' δ hJobs hMass hκ _ hδ hcert)
    intro i
    change 2 * δ i + (κ i : ℝ) ≤ C * ((κ i : ℚ) : ℝ) * Q
    have hC₀ : (2 : ℝ) * (C₀ : ℝ) + 1 ≤ C := by dsimp [C]; push_cast; nlinarith
    dsimp [δ]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₀ (hκ₀ i)) (by linarith : 0 ≤ Q)
    nlinarith [mul_nonneg (sub_nonneg.mpr hQ) (hκ₀ i)]

#print axioms solution
