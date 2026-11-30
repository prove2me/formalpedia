-- Prove2me | solution 1 for SetCoverThreshold.MaxCover.MCT.mcRaw_n
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:58:12.560729+00:00
-- url     : https://prove2.me/submissions/cac411ad-8f0f-407b-b223-a2cdc87e8322

import Definitions.hex_9d.hex_14.Def_SetCoverThreshold_MaxCover_Explicit


set_option autoImplicit false

namespace SetCoverThreshold.MaxCover.MCT.P_PTS

open CookPvsNP

/-! ### Labels -/

theorem labBits_inj (ℓ : ℕ) : Function.Injective (fun t : Fin (2 ^ ℓ) => labBits ℓ t.val) := by
  intro t t' h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < ℓ
  · have := congrFun h ⟨j, hj⟩
    simpa [labBits] using this
  · have h1 : t.val < 2 ^ j := lt_of_lt_of_le t.2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : t'.val < 2 ^ j := lt_of_lt_of_le t'.2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]

/-- The labels `Fin (2^ℓ) ≃ (Fin ℓ → Bool)`. -/
noncomputable def labEquiv (ℓ : ℕ) : Fin (2 ^ ℓ) ≃ (Fin ℓ → Bool) :=
  Equiv.ofBijective (fun t : Fin (2 ^ ℓ) => labBits ℓ t.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨labBits_inj ℓ, by simp⟩)

theorem labEquiv_apply (ℓ : ℕ) (t : Fin (2 ^ ℓ)) : labEquiv ℓ t = labBits ℓ t.val := rfl

/-- The digit vector of `b`. -/
def digits {k ℓ : ℕ} (b : (Fin ℓ → Bool) → Fin k) : Fin (2 ^ ℓ) → Fin k :=
  fun t => b (labBits ℓ t.val)

theorem bIdx_eq {k ℓ : ℕ} (b : (Fin ℓ → Bool) → Fin k) :
    bIdx b = (finFunctionFinEquiv (digits b) : ℕ) := by
  rw [finFunctionFinEquiv_apply]; rfl

theorem bIdx_lt {k ℓ : ℕ} (b : (Fin ℓ → Bool) → Fin k) : bIdx b < k ^ 2 ^ ℓ := by
  rw [bIdx_eq]; exact (finFunctionFinEquiv (digits b)).2

theorem bIdx_injective (k ℓ : ℕ) : Function.Injective (bIdx (k := k) (ℓ := ℓ)) := by
  intro b b' h
  rw [bIdx_eq, bIdx_eq] at h
  have hd : digits b = digits b' := finFunctionFinEquiv.injective (Fin.ext h)
  funext v
  obtain ⟨t, rfl⟩ := (labEquiv ℓ).surjective v
  exact congrFun hd t

theorem bIdx_surj (k ℓ y : ℕ) (hy : y < k ^ 2 ^ ℓ) :
    ∃ b : (Fin ℓ → Bool) → Fin k, bIdx b = y := by
  refine ⟨fun v => finFunctionFinEquiv.symm ⟨y, hy⟩ ((labEquiv ℓ).symm v), ?_⟩
  rw [bIdx_eq]
  have : digits (fun v => finFunctionFinEquiv.symm ⟨y, hy⟩ ((labEquiv ℓ).symm v)) =
      finFunctionFinEquiv.symm ⟨y, hy⟩ := by
    funext t
    simp only [digits]
    rw [← labEquiv_apply, Equiv.symm_apply_apply]
  rw [this, Equiv.apply_symm_apply]

/-! ### Random strings -/

theorem cpPairs_eq (M : ℕ) : cpPairs M = List.range M ×ˢ List.range 3 := rfl

theorem mem_cpPairs (M : ℕ) (x : ℕ × ℕ) : x ∈ cpPairs M ↔ x.1 < M ∧ x.2 < 3 := by
  rcases x with ⟨a, b⟩
  rw [cpPairs_eq, List.mem_product]; simp

theorem cpPairs_nodup (M : ℕ) : (cpPairs M).Nodup := by
  rw [cpPairs_eq]; exact (List.nodup_range).product List.nodup_range

theorem length_rsList (M ℓ : ℕ) : (rsList M ℓ).length = (3 * M) ^ ℓ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    simp only [rsList, List.length_flatMap, List.length_map]
    have hc : (cpPairs M).length = 3 * M := by
      rw [cpPairs_eq, List.length_product]; simp [mul_comm]
    simp only [hc, List.map_const', List.sum_replicate, ih, smul_eq_mul, pow_succ]

theorem mem_rsList (M ℓ : ℕ) (r : List (ℕ × ℕ)) :
    r ∈ rsList M ℓ ↔ r.length = ℓ ∧ ∀ x ∈ r, x.1 < M ∧ x.2 < 3 := by
  induction ℓ generalizing r with
  | zero =>
    simp only [rsList, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.eq_nil_of_length_eq_zero h
  | succ ℓ ih =>
    simp only [rsList, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨r0, hr0, x, hx, rfl⟩
      rw [ih] at hr0
      rw [mem_cpPairs] at hx
      refine ⟨by simp [hr0.1], fun y hy => ?_⟩
      rw [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact hr0.2 y hy
      · exact hx
    · rintro ⟨hlen, hall⟩
      have hne : r ≠ [] := by rintro rfl; simp at hlen
      refine ⟨r.dropLast, (ih _).mpr ⟨by simp [hlen], fun y hy => hall y
        (List.mem_of_mem_dropLast hy)⟩, r.getLast hne, (mem_cpPairs _ _).mpr
        (hall _ (List.getLast_mem hne)), List.dropLast_append_getLast hne⟩

theorem rsList_nodup (M ℓ : ℕ) : (rsList M ℓ).Nodup := by
  induction ℓ with
  | zero => simp [rsList]
  | succ ℓ ih =>
    rw [rsList, List.nodup_flatMap]
    refine ⟨fun r _ => (cpPairs_nodup M).map (fun x y hxy => by simpa using hxy), ?_⟩
    refine ih.pairwise_of_forall_ne fun a _ b _ hab => ?_
    rw [Function.onFun, List.disjoint_left]
    intro z hza hzb
    rw [List.mem_map] at hza hzb
    obtain ⟨x, -, rfl⟩ := hza
    obtain ⟨y, -, hy⟩ := hzb
    have := List.append_inj' hy (by simp)
    exact hab this.1.symm

theorem encR_mem {M ℓ : ℕ} (r : Fin ℓ → Fin M × Fin 3) : encR r ∈ rsList M ℓ := by
  rw [mem_rsList]
  refine ⟨by simp [encR], fun x hx => ?_⟩
  simp only [encR, List.mem_ofFn] at hx
  obtain ⟨j, rfl⟩ := hx
  exact ⟨(r j).1.2, (r j).2.2⟩

theorem encR_surj {M ℓ : ℕ} (r : List (ℕ × ℕ)) (hr : r ∈ rsList M ℓ) :
    ∃ r' : Fin ℓ → Fin M × Fin 3, encR r' = r := by
  rw [mem_rsList] at hr
  obtain ⟨hlen, hall⟩ := hr
  refine ⟨fun j => (⟨(r.get ⟨j.val, by omega⟩).1, (hall _ (List.get_mem _ _)).1⟩,
    ⟨(r.get ⟨j.val, by omega⟩).2, (hall _ (List.get_mem _ _)).2⟩), ?_⟩
  apply List.ext_get
  · simp [encR, hlen]
  · intro n h1 h2
    simp [encR]

theorem encR_injective (M ℓ : ℕ) : Function.Injective (encR (M := M) (ℓ := ℓ)) := by
  intro r r' h
  have h' := List.ofFn_inj.mp h
  funext j
  have := congrFun h' j
  simp only [Prod.mk.injEq] at this
  exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)

theorem rawPts_eq (cl : List (List (Bool × ℕ))) (ℓ m' : ℕ) :
    rawPts cl ℓ m' = rsList cl.length ℓ ×ˢ List.range m' := rfl

end SetCoverThreshold.MaxCover.MCT.P_PTS

open SetCoverThreshold.MaxCover.MCT.P_PTS

theorem SetCoverThreshold.MaxCover.MCT.encPt_injective_pf (M ℓ k : ℕ) :
    Function.Injective (encPt (M := M) (ℓ := ℓ) (k := k)) := by
  intro x y h
  simp only [encPt, Prod.mk.injEq] at h
  exact Prod.ext (encR_injective M ℓ h.1) (bIdx_injective k ℓ h.2)

theorem SetCoverThreshold.MaxCover.MCT.rawPts_spec_pf (cl : List (List (Bool × ℕ))) (ℓ k : ℕ) :
    (rawPts cl ℓ (k ^ 2 ^ ℓ)).Nodup ∧ ∀ y, y ∈ rawPts cl ℓ (k ^ 2 ^ ℓ) ↔
      ∃ x : (Fin ℓ → Fin cl.length × Fin 3) × ((Fin ℓ → Bool) → Fin k), encPt x = y := by
  rw [rawPts_eq]
  refine ⟨(rsList_nodup _ _).product List.nodup_range, fun y => ?_⟩
  rcases y with ⟨r, b⟩
  rw [List.mem_product, List.mem_range]
  constructor
  · rintro ⟨hr, hb⟩
    obtain ⟨r', rfl⟩ := encR_surj r hr
    obtain ⟨b', rfl⟩ := bIdx_surj k ℓ b hb
    exact ⟨(r', b'), rfl⟩
  · rintro ⟨⟨r', b'⟩, h⟩
    simp only [encPt, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨encR_mem r', bIdx_lt b'⟩

theorem SetCoverThreshold.MaxCover.MCT.mcRaw_n_pf (cl : List (List (Bool × ℕ))) (ℓ k : ℕ)
    (tab : List (List Bool)) :
    (mcRaw cl ℓ k tab).n = (3 * cl.length) ^ ℓ * k ^ 2 ^ ℓ := by
  show (rawPts cl ℓ (k ^ 2 ^ ℓ)).length = _
  rw [rawPts_eq, List.length_product, length_rsList, List.length_range]


open SetCoverThreshold.MaxCover SetCoverThreshold.MaxCover.MCT in
theorem solution (cl : List (List (Bool × ℕ))) (ℓ k : ℕ) (tab : List (List Bool)) :
    (mcRaw cl ℓ k tab).n = (3 * cl.length) ^ ℓ * k ^ 2 ^ ℓ :=
  SetCoverThreshold.MaxCover.MCT.mcRaw_n_pf cl ℓ k tab
