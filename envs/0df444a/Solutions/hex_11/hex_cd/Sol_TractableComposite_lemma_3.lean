-- Prove2me | solution 1 for TractableComposite.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T22:03:40.451726+00:00
-- url     : https://prove2.me/submissions/5a1835c1-f5e9-4c28-b8c0-3c3b061708ec

import Mathlib
import Definitions.hex_3d.hex_f7.Def_TractableComposite_ip
import Definitions.hex_0b.hex_a5.Def_TractableComposite_phiBar
import Definitions.hex_bd.hex_6c.Def_TractableComposite_Q
import Definitions.hex_ca.hex_c2.Def_TractableComposite_concOn
import Definitions.hex_24.hex_10.Def_TractableComposite_IsJTuple
import Definitions.hex_08.hex_c4.Def_TractableComposite_FJ
import Definitions.hex_f2.hex_12.Def_TractableComposite_QJ
import Definitions.hex_60.hex_86.Def_TractableComposite_restrictJ
import Definitions.hex_c7.hex_20.Def_TractableComposite_AmapJ
import Definitions.hex_54.hex_54.Def_TractableComposite_phiBarJ
import Definitions.hex_c6.hex_3c.Def_TractableComposite_IsPolyhedralOn

open TractableComposite

namespace Lemma3Helpers

private lemma bracket_props {n : ℕ} (Ji : Finset (Fin (n + 1)))
    (h0 : (0 : Fin (n + 1)) ∈ Ji) (hn : Fin.last n ∈ Ji) {j : Fin (n + 1)} (hj : j ∉ Ji) :
    let l := (Ji.filter (· ≤ j)).sup id
    let r := (Ji.filter (j ≤ ·)).inf id
    l ∈ Ji ∧ l < j ∧ (∀ k ∈ Ji, k ≤ j → k ≤ l) ∧
    r ∈ Ji ∧ j < r ∧ (∀ k ∈ Ji, j ≤ k → r ≤ k) := by
  intro l r
  have hl_ne : (Ji.filter (· ≤ j)).Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0, Fin.zero_le j⟩⟩
  have hr_ne : (Ji.filter (j ≤ ·)).Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨hn, Fin.le_last j⟩⟩
  obtain ⟨l₀, hl₀_mem, hl₀_eq⟩ := Finset.exists_mem_eq_sup _ hl_ne id
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := Finset.exists_mem_eq_inf _ hr_ne id
  have hl_eq : l = l₀ := hl₀_eq
  have hr_eq : r = r₀ := hr₀_eq
  have hl_mem : l ∈ Ji := hl_eq ▸ (Finset.mem_filter.mp hl₀_mem).1
  have hl_le : l ≤ j := hl_eq ▸ (Finset.mem_filter.mp hl₀_mem).2
  have hl_lt : l < j := lt_of_le_of_ne hl_le (fun h => hj (h ▸ hl_mem))
  have hr_mem : r ∈ Ji := hr_eq ▸ (Finset.mem_filter.mp hr₀_mem).1
  have hr_ge : j ≤ r := hr_eq ▸ (Finset.mem_filter.mp hr₀_mem).2
  have hr_gt : j < r := lt_of_le_of_ne hr_ge (fun h => hj (h ▸ hr_mem))
  refine ⟨hl_mem, hl_lt, ?_, hr_mem, hr_gt, ?_⟩
  · intro k hk hkj
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hk, hkj⟩)
  · intro k hk hjk
    exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨hk, hjk⟩)

private def restrictRow {n : ℕ} (Ji : Finset (Fin (n + 1))) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] (Ji → ℝ) where
  toFun v j := v j.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def amapRow {n : ℕ} (ai : Fin (n + 1) → ℝ) (Ji : Finset (Fin (n + 1))) :
    (Ji → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun y j :=
    if h : j ∈ Ji then y ⟨j, h⟩ else
      let l := (Ji.filter (· ≤ j)).sup id
      let r := (Ji.filter (j ≤ ·)).inf id
      let γ := (ai j - ai l) / (ai r - ai l)
      (1 - γ) * (if hl : l ∈ Ji then y ⟨l, hl⟩ else 0) +
        γ * (if hr : r ∈ Ji then y ⟨r, hr⟩ else 0)
  map_add' y₁ y₂ := by
    ext j
    by_cases h : j ∈ Ji
    · simp [h]
    · simp only [dif_neg h, Pi.add_apply]
      split_ifs <;> ring
  map_smul' c y := by
    ext j
    by_cases h : j ∈ Ji
    · simp [h]
    · simp only [dif_neg h, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> ring

private lemma AmapJ_apply_row {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (J : Fin d → Finset (Fin (n + 1))) (y : (i : Fin d) → J i → ℝ) (i : Fin d) :
    AmapJ a J y i = amapRow (a i) (J i) (y i) := by
  ext j
  unfold AmapJ gammaJ padJ amapRow
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : j ∈ J i
  · simp [h]
  · simp [h]

private lemma restrictJ_AmapJ {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (J : Fin d → Finset (Fin (n + 1))) (y : (i : Fin d) → J i → ℝ) :
    restrictJ J (AmapJ a J y) = y := by
  funext i j
  simp [restrictJ, AmapJ, gammaJ, padJ, j.2]

private lemma amapRow_vtx {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i))
    (J : Fin d → Finset (Fin (n + 1))) (hJ : IsJTuple J) (i : Fin d) (k : J i) :
    amapRow (a i) (J i) (fun l : J i => a i (min l.1 k.1)) = vtx a i k.1 := by
  ext j
  unfold amapRow vtx
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hj : j ∈ J i
  · simp [hj]
  · rw [dif_neg hj]
    set l := ((J i).filter (· ≤ j)).sup id
    set r := ((J i).filter (j ≤ ·)).inf id
    set γ := (a i j - a i l) / (a i r - a i l)
    obtain ⟨hl_mem, hl_lt, hl_max, hr_mem, hr_gt, hr_min⟩ :=
      bracket_props (J i) (hJ i).1 (hJ i).2 hj
    rw [dif_pos hl_mem, dif_pos hr_mem]
    have hlr : a i l < a i r := ha i (hl_lt.trans hr_gt)
    have hden : 0 < a i r - a i l := sub_pos.mpr hlr
    have hlin : (1 - γ) * a i l + γ * a i r = a i j := by
      dsimp [γ]; field_simp [hden.ne']; ring
    rcases le_total k.1 j with hkj | hjk
    · have hkl : k.1 ≤ l := hl_max k.1 k.2 hkj
      rw [min_eq_right hkl, min_eq_right (hkl.trans (hl_lt.trans hr_gt).le),
        min_eq_right (hkl.trans hl_lt.le)]
      ring
    · have hrk : r ≤ k.1 := hr_min k.1 k.2 hjk
      rw [min_eq_left ((hl_lt.trans hr_gt).le.trans hrk), min_eq_left hrk,
        min_eq_left (hr_gt.le.trans hrk)]
      exact hlin

private lemma restrictJ_mem_QJ {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (J : Fin d → Finset (Fin (n + 1))) {s : Fin d → Fin (n + 1) → ℝ} (hs : s ∈ FJ a J) :
    restrictJ J s ∈ QJ a J := by
  intro i
  have hmem : restrictRow (J i) (s i) ∈
      restrictRow (J i) '' convexHull ℝ (vtx a i '' (J i : Set (Fin (n + 1)))) :=
    ⟨s i, hs i, rfl⟩
  rw [LinearMap.image_convexHull] at hmem
  have himg : restrictRow (J i) '' (vtx a i '' (J i : Set (Fin (n + 1)))) =
      Set.range (fun k : J i => fun l : J i => a i (min l.1 k.1)) := by
    ext y
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨⟨k, hk⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨vtx a i k.1, ⟨k.1, k.2, rfl⟩, rfl⟩
  rw [himg] at hmem
  exact hmem

private lemma AmapJ_mem_FJ {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i))
    (J : Fin d → Finset (Fin (n + 1))) (hJ : IsJTuple J)
    {y : (i : Fin d) → J i → ℝ} (hy : y ∈ QJ a J) :
    AmapJ a J y ∈ FJ a J := by
  intro i
  rw [AmapJ_apply_row]
  have hmem : amapRow (a i) (J i) (y i) ∈
      amapRow (a i) (J i) '' convexHull ℝ (Set.range (fun k : J i => fun l : J i => a i (min l.1 k.1))) :=
    ⟨y i, hy i, rfl⟩
  rw [LinearMap.image_convexHull] at hmem
  have himg : amapRow (a i) (J i) '' Set.range (fun k : J i => fun l : J i => a i (min l.1 k.1)) =
      vtx a i '' (J i : Set (Fin (n + 1))) := by
    ext v
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      rw [amapRow_vtx a ha J hJ i k]
      exact ⟨k.1, k.2, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨fun l : J i => a i (min l.1 k), ⟨⟨k, hk⟩, rfl⟩, amapRow_vtx a ha J hJ i ⟨k, hk⟩⟩
  rw [himg] at hmem
  exact hmem

private lemma AmapJ_restrictJ_of_mem_FJ {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (ha : ∀ i, StrictMono (a i)) (J : Fin d → Finset (Fin (n + 1))) (hJ : IsJTuple J)
    {s : Fin d → Fin (n + 1) → ℝ} (hs : s ∈ FJ a J) :
    AmapJ a J (restrictJ J s) = s := by
  funext i
  rw [AmapJ_apply_row]
  let S : Set (Fin (n + 1) → ℝ) := {v | amapRow (a i) (J i) (restrictRow (J i) v) = v}
  have hconv : Convex ℝ S := by
    intro v₁ hv₁ v₂ hv₂ c₁ c₂ _ _ _
    show amapRow (a i) (J i) (restrictRow (J i) (c₁ • v₁ + c₂ • v₂)) = c₁ • v₁ + c₂ • v₂
    simp only [map_add, map_smul]
    rw [hv₁, hv₂]
  have hsub : vtx a i '' (J i : Set (Fin (n + 1))) ⊆ S := by
    rintro _ ⟨k, hk, rfl⟩
    exact amapRow_vtx a ha J hJ i ⟨k, hk⟩
  exact convexHull_min hsub hconv (hs i)

private lemma restrictJ_sum {d n m : ℕ} (J : Fin d → Finset (Fin (n + 1)))
    (w : Fin m → ℝ) (p : Fin m → Fin d → Fin (n + 1) → ℝ) :
    restrictJ J (∑ k, w k • p k) = ∑ k, w k • restrictJ J (p k) := by
  funext i j
  simp [restrictJ, Finset.sum_apply, Pi.smul_apply]

private lemma AmapJ_sum {d n m : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (J : Fin d → Finset (Fin (n + 1))) (w : Fin m → ℝ)
    (q : Fin m → (i : Fin d) → J i → ℝ) :
    AmapJ a J (∑ k, w k • q k) = ∑ k, w k • AmapJ a J (q k) := by
  funext i
  rw [AmapJ_apply_row]
  have hrow : (∑ k, w k • q k) i = ∑ k, w k • (q k i) := by
    ext j; simp [Finset.sum_apply, Pi.smul_apply]
  rw [hrow, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, AmapJ_apply_row]

private lemma phiBarJ_restrictJ {d n : ℕ} (φ : (Fin d → ℝ) → ℝ)
    (J : Fin d → Finset (Fin (n + 1))) (hJ : IsJTuple J)
    (s : Fin d → Fin (n + 1) → ℝ) :
    phiBarJ φ J (restrictJ J s) = phiBar φ s := by
  unfold phiBarJ phiBar restrictJ
  congr 1
  funext i
  rw [dif_pos (hJ i).2]

private lemma phiBar_AmapJ {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (φ : (Fin d → ℝ) → ℝ) (J : Fin d → Finset (Fin (n + 1))) (hJ : IsJTuple J)
    (y : (i : Fin d) → J i → ℝ) :
    phiBar φ (AmapJ a J y) = phiBarJ φ J y := by
  rw [← phiBarJ_restrictJ φ J hJ, restrictJ_AmapJ]

private lemma ip_restrictJ_eq {d n : ℕ} (J : Fin d → Finset (Fin (n + 1)))
    (α s : Fin d → Fin (n + 1) → ℝ) (hα : ∀ i j, j ∉ J i → α i j = 0) :
    ip (restrictJ J α) (restrictJ J s) = ip α s := by
  unfold ip restrictJ
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.univ_eq_attach]
  have h1 : ∑ j ∈ (J i).attach, α i j.1 * s i j.1 = ∑ j ∈ J i, α i j * s i j :=
    Finset.sum_attach (J i) (fun j => α i j * s i j)
  rw [h1]
  exact Finset.sum_subset (Finset.subset_univ (J i)) fun j _ hj => by simp [hα i j hj]

end Lemma3Helpers

theorem solution {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i)) (φ : (Fin d → ℝ) → ℝ) (hφ : Continuous φ)
    (hpoly : IsPolyhedralOn (Q a) (concOn (Q a) (phiBar φ)))
    (J : Fin d → Finset (Fin (n + 1))) (hJ : IsJTuple J) :
    (∀ s ∈ FJ a J, concOn (FJ a J) (phiBar φ) s = concOn (QJ a J) (phiBarJ φ J) (restrictJ J s)) ∧
    ∀ (α : Fin d → Fin (n + 1) → ℝ) (b : ℝ), (∀ s ∈ Q a, concOn (Q a) (phiBar φ) s ≤ ip α s + b) →
      (∀ i j, j ∉ J i → α i j = 0) →
      AmapJ a J '' {y ∈ QJ a J | concOn (QJ a J) (phiBarJ φ J) y = ip (restrictJ J α) y + b} =
          {s ∈ FJ a J | concOn (FJ a J) (phiBar φ) s = ip α s + b} ∧
        Set.InjOn (AmapJ a J)
          {y ∈ QJ a J | concOn (QJ a J) (phiBarJ φ J) y = ip (restrictJ J α) y + b} := by
  have hconc : ∀ s ∈ FJ a J,
      concOn (FJ a J) (phiBar φ) s = concOn (QJ a J) (phiBarJ φ J) (restrictJ J s) := by
    intro s hs
    unfold concOn
    congr 1
    ext r
    constructor
    · rintro ⟨m, w, p, hw0, hw1, hp, hsum, hr⟩
      refine ⟨m, w, fun k => restrictJ J (p k), hw0, hw1,
        fun k => Lemma3Helpers.restrictJ_mem_QJ a J (hp k), ?_, ?_⟩
      · rw [← Lemma3Helpers.restrictJ_sum, hsum]
      · simp_rw [Lemma3Helpers.phiBarJ_restrictJ φ J hJ]
        exact hr
    · rintro ⟨m, w, q, hw0, hw1, hq, hsum, hr⟩
      refine ⟨m, w, fun k => AmapJ a J (q k), hw0, hw1,
        fun k => Lemma3Helpers.AmapJ_mem_FJ a ha J hJ (hq k), ?_, ?_⟩
      · rw [← Lemma3Helpers.AmapJ_sum, hsum, Lemma3Helpers.AmapJ_restrictJ_of_mem_FJ a ha J hJ hs]
      · simp_rw [Lemma3Helpers.phiBar_AmapJ a φ J hJ]
        exact hr
  refine ⟨hconc, ?_⟩
  intro α b _ hα
  constructor
  · ext s
    constructor
    · rintro ⟨y, ⟨hyQ, hyeq⟩, rfl⟩
      have hsF : AmapJ a J y ∈ FJ a J := Lemma3Helpers.AmapJ_mem_FJ a ha J hJ hyQ
      refine ⟨hsF, ?_⟩
      rw [hconc _ hsF, Lemma3Helpers.restrictJ_AmapJ, hyeq,
        ← Lemma3Helpers.ip_restrictJ_eq J α (AmapJ a J y) hα, Lemma3Helpers.restrictJ_AmapJ]
    · rintro ⟨hsF, hseq⟩
      refine ⟨restrictJ J s, ⟨Lemma3Helpers.restrictJ_mem_QJ a J hsF, ?_⟩,
        Lemma3Helpers.AmapJ_restrictJ_of_mem_FJ a ha J hJ hsF⟩
      rw [← hconc s hsF, hseq, Lemma3Helpers.ip_restrictJ_eq J α s hα]
  · intro y₁ _ y₂ _ heq
    have h := congrArg (restrictJ J) heq
    rwa [Lemma3Helpers.restrictJ_AmapJ, Lemma3Helpers.restrictJ_AmapJ] at h
