-- Prove2me | solution 1 for SymNormLoad.eq_2_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:54:11.987153+00:00
-- url     : https://prove2.me/submissions/efe6bc6d-1ea9-4af9-8521-e83bd7f90872

import Mathlib
import Definitions.hex_ab.hex_48.Def_SymNormLoad_IsMonotoneSymmetricNorm
import Definitions.hex_1e.hex_44.Def_SymNormLoad_IsLoadTransform

section
namespace SymNormLoad.Dev.Eq22

open Set Finset

theorem min_lip (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  have := abs_min_sub_min_le_max c a c b
  simpa using this

theorem max_lip (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  have := abs_max_sub_max_le_max c a c b
  simpa using this

/-- the clamped, shifted, capped piece -/
noncomputable def piece (M : ℕ) (j : ℕ) (s : ℝ) : ℝ :=
  min 1 (max 0 (max 0 (min s (M : ℝ)) - j))

theorem piece_lip (M j : ℕ) (a b : ℝ) : |piece M j a - piece M j b| ≤ |a - b| := by
  unfold piece
  refine (min_lip _ _ _).trans ?_
  refine (max_lip _ _ _).trans ?_
  have : |max 0 (min a (M : ℝ)) - (j : ℝ) - (max 0 (min b (M : ℝ)) - j)|
      = |max 0 (min a (M : ℝ)) - max 0 (min b (M : ℝ))| := by
    congr 1; ring
  rw [this]
  refine (max_lip _ _ _).trans ?_
  have := abs_min_sub_min_le_max a (M : ℝ) b (M : ℝ)
  simpa using this

theorem piece_nonneg (M j : ℕ) (s : ℝ) : 0 ≤ piece M j s := by
  unfold piece
  exact le_min zero_le_one (le_max_left _ _)

theorem piece_le_one (M j : ℕ) (s : ℝ) : piece M j s ≤ 1 := by
  unfold piece
  exact min_le_left _ _

theorem clamp_idem (M : ℕ) (s : ℝ) :
    max 0 (min (max 0 (min s (M : ℝ))) (M : ℝ)) = max 0 (min s (M : ℝ)) := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rcases le_total s 0 with h | h
  · simp [h, hM]
  · rcases le_total s (M : ℝ) with h' | h'
    · simp [h, h']
    · simp [h', hM]

theorem phiBar_clamp {M : ℕ} (Ψ : (Fin M → ℝ) → ℝ) (s : ℝ) :
    phiBar Ψ s = phiBar Ψ (max 0 (min s (M : ℝ))) := by
  have := clamp_idem M s
  unfold phiBar
  simp only [this]

theorem aux_sum {M : ℕ} (Ψ : (Fin M → ℝ) → ℝ) (t : ℝ) (h0 : 0 ≤ t) (hM : t ≤ M) :
    phi Ψ ⌊t⌋₊ + (t - ⌊t⌋₊) * (phi Ψ (⌊t⌋₊ + 1) - phi Ψ ⌊t⌋₊)
      = phi Ψ 0 + ∑ j ∈ range M, (phi Ψ (j + 1) - phi Ψ j) * piece M j t := by
  have hpt : ∀ j : ℕ, piece M j t = min 1 (max 0 (t - j)) := by
    intro j
    unfold piece
    have : max 0 (min t (M : ℝ)) = t := by
      rw [min_eq_left hM, max_eq_right h0]
    rw [this]
  set k : ℕ := ⌊t⌋₊ with hk
  have hk1 : k ≤ M := Nat.floor_le_of_le hM
  have hk2 : (k : ℝ) ≤ t := Nat.floor_le h0
  have hk3 : t < k + 1 := Nat.lt_floor_add_one t
  rw [← Finset.sum_range_add_sum_Ico _ hk1]
  have s1 : ∑ j ∈ range k, (phi Ψ (j + 1) - phi Ψ j) * piece M j t = phi Ψ k - phi Ψ 0 := by
    rw [← Finset.sum_range_sub (fun j => phi Ψ j) k]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j < k := Finset.mem_range.1 hj
    have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj'
    rw [hpt, min_eq_left (le_max_of_le_right (by linarith)), mul_one]
  rw [s1]
  rcases hk1.lt_or_eq with hlt | heq
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_Ico.2 ⟨le_refl _, hlt⟩)]
    · rw [hpt, min_eq_right (by rw [max_le_iff]; exact ⟨by norm_num, by linarith⟩),
        max_eq_right (by linarith)]
      ring
    · intro j hj hne
      have hj' := Finset.mem_Ico.1 hj
      have : (k : ℝ) + 1 ≤ j := by
        have : k + 1 ≤ j := by omega
        exact_mod_cast this
      rw [hpt, max_eq_left (by linarith)]
      simp
  · have : t - (k : ℝ) = 0 := by
      have : (k : ℝ) = M := by exact_mod_cast heq
      linarith
    have e : Finset.Ico k M = ∅ := by rw [heq]; exact Finset.Ico_self _
    rw [e, Finset.sum_empty, this]
    ring

theorem phiBar_eq_sum {M : ℕ} (Ψ : (Fin M → ℝ) → ℝ) (s : ℝ) :
    phiBar Ψ s = phi Ψ 0 + ∑ j ∈ range M, (phi Ψ (j + 1) - phi Ψ j) * piece M j s := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h := aux_sum Ψ (max 0 (min s (M : ℝ))) (le_max_left _ _)
    (max_le hM (min_le_right _ _))
  have e : ∀ j : ℕ, piece M j (max 0 (min s (M : ℝ))) = piece M j s := by
    intro j
    unfold piece
    rw [clamp_idem]
  simp only [e] at h
  rw [← h]
  rfl

theorem phiBar_lip {M : ℕ} (Ψ : (Fin M → ℝ) → ℝ) :
    ∃ K : NNReal, LipschitzWith K (phiBar Ψ) := by
  refine ⟨Real.toNNReal (∑ j ∈ range M, |phi Ψ (j + 1) - phi Ψ j|), ?_⟩
  apply LipschitzWith.of_dist_le'
  intro x y
  rw [Real.dist_eq, Real.dist_eq, phiBar_eq_sum, phiBar_eq_sum, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (piece_lip M j x y) (abs_nonneg _)

theorem phiBar_bdd {M : ℕ} (Ψ : (Fin M → ℝ) → ℝ) :
    ∃ C : ℝ, ∀ s, |phiBar Ψ s| ≤ C := by
  refine ⟨|phi Ψ 0| + ∑ j ∈ range M, |phi Ψ (j + 1) - phi Ψ j|, fun s => ?_⟩
  rw [phiBar_eq_sum]
  refine (abs_add_le _ _).trans ?_
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  rw [abs_mul]
  have : |piece M j s| ≤ 1 := by
    rw [abs_of_nonneg (piece_nonneg M j s)]; exact piece_le_one M j s
  calc |phi Ψ (j + 1) - phi Ψ j| * |piece M j s| ≤ |phi Ψ (j + 1) - phi Ψ j| * 1 :=
        mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = _ := mul_one _

theorem exp_neg_lip {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ v - u := by
  have h1 : Real.exp (-v) = Real.exp (-u) * Real.exp (-(v - u)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 := Real.add_one_le_exp (-(v - u))
  have h3 : Real.exp (-u) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have h4 : 0 < Real.exp (-u) := Real.exp_pos _
  have h5 : Real.exp (-(v - u)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have h6 : 0 < Real.exp (-(v - u)) := Real.exp_pos _
  rw [abs_of_nonneg (by rw [h1]; nlinarith)]
  rw [h1]
  nlinarith

theorem E_lip (M : ℕ) : ∀ x y : ℝ,
    |(M : ℝ) * Real.exp (-max x 0) - (M : ℝ) * Real.exp (-max y 0)| ≤ M * |x - y| := by
  intro x y
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ M)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
  have hm : |max x 0 - max y 0| ≤ |x - y| := by simpa [max_comm] using max_lip 0 x y
  rcases le_total (max x 0) (max y 0) with h | h
  · calc |Real.exp (-max x 0) - Real.exp (-max y 0)| ≤ max y 0 - max x 0 :=
          exp_neg_lip (le_max_right _ _) h
      _ = |max x 0 - max y 0| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      _ ≤ |x - y| := hm
  · rw [abs_sub_comm]
    calc |Real.exp (-max y 0) - Real.exp (-max x 0)| ≤ max x 0 - max y 0 :=
          exp_neg_lip (le_max_right _ _) h
      _ = |max x 0 - max y 0| := by rw [abs_of_nonneg (sub_nonneg.2 h)]
      _ ≤ |x - y| := hm

/-- the globally Lipschitz right-hand side -/
noncomputable def F {M : ℕ} (Ψ : (Fin M → ℝ) → ℝ) (x : ℝ) : ℝ :=
  Real.log (3 / 2) * phiBar Ψ ((M : ℝ) * Real.exp (-max x 0))

theorem F_eq {M : ℕ} (Ψ : (Fin M → ℝ) → ℝ) (x : ℝ) :
    Real.log (3 / 2) * phiBar Ψ ((M : ℝ) * Real.exp (-x)) = F Ψ x := by
  unfold F
  congr 1
  rcases le_total 0 x with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, neg_zero, Real.exp_zero, mul_one]
    rw [phiBar_clamp Ψ ((M : ℝ) * Real.exp (-x)), phiBar_clamp Ψ (M : ℝ)]
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have h1 : (1 : ℝ) ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    have h2 : (M : ℝ) ≤ M * Real.exp (-x) := by nlinarith
    rw [min_eq_right h2, min_self]

theorem F_lip {M : ℕ} (Ψ : (Fin M → ℝ) → ℝ) : ∃ K : NNReal, LipschitzWith K (F Ψ) := by
  obtain ⟨K, hK⟩ := phiBar_lip Ψ
  refine ⟨Real.toNNReal (|Real.log (3 / 2)| * (K * M)), ?_⟩
  apply LipschitzWith.of_dist_le'
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  unfold F
  rw [← mul_sub, abs_mul]
  have h1 := hK.dist_le_mul ((M : ℝ) * Real.exp (-max x 0)) ((M : ℝ) * Real.exp (-max y 0))
  rw [Real.dist_eq, Real.dist_eq] at h1
  have h2 := E_lip M x y
  calc |Real.log (3 / 2)| * |phiBar Ψ ((M : ℝ) * Real.exp (-max x 0))
        - phiBar Ψ ((M : ℝ) * Real.exp (-max y 0))|
      ≤ |Real.log (3 / 2)| * (K * (M * |x - y|)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 K.2)
    _ = |Real.log (3 / 2)| * (K * M) * |x - y| := by ring

theorem F_bdd {M : ℕ} (Ψ : (Fin M → ℝ) → ℝ) : ∃ C : ℝ, ∀ x, |F Ψ x| ≤ C := by
  obtain ⟨C, hC⟩ := phiBar_bdd Ψ
  refine ⟨|Real.log (3 / 2)| * C, fun x => ?_⟩
  unfold F
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)

theorem hasDerivIci {f : ℝ → ℝ} {d T t : ℝ} (ht : t ∈ Ico 0 T)
    (h : HasDerivWithinAt f d (Icc 0 T) t) : HasDerivWithinAt f d (Ici t) t := by
  apply h.mono_of_mem_nhdsWithin
  have : Icc t T ∈ nhdsWithin t (Ici t) := Icc_mem_nhdsGE ht.2
  exact Filter.mem_of_superset this (Icc_subset_Icc_left ht.1)

theorem exists_on_Icc {M : ℕ} (Ψ : (Fin M → ℝ) → ℝ) (T : ℕ) :
    ∃ α : ℝ → ℝ, α 0 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) (T + 1),
      HasDerivWithinAt α (F Ψ (α t)) (Icc 0 (T + 1)) t := by
  obtain ⟨K, hK⟩ := F_lip Ψ
  obtain ⟨C, hC⟩ := F_bdd Ψ
  have hT : (0 : ℝ) ≤ T + 1 := by positivity
  set L : NNReal := C.toNNReal with hL
  set T' : NNReal := (T : NNReal) + 1 with hT'
  have hpl : IsPicardLindelof (fun (_ : ℝ) (x : ℝ) => F Ψ x) (tmin := 0) (tmax := (T : ℝ) + 1)
      (⟨0, ⟨le_refl _, hT⟩⟩ : Icc (0 : ℝ) ((T : ℝ) + 1)) (0 : ℝ) (L * T') 0 L K := by
    refine ⟨fun t _ => hK.lipschitzOnWith, fun x _ => continuousOn_const, ?_, ?_⟩
    · intro t _ x _
      rw [Real.norm_eq_abs]
      exact (hC x).trans (by rw [hL]; exact Real.le_coe_toNNReal C)
    · simp [hT']
      rw [max_eq_left hT]
  obtain ⟨α, h0, hα⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, h0, hα⟩

theorem unique_F {M : ℕ} (Ψ : (Fin M → ℝ) → ℝ) {f g : ℝ → ℝ} {T : ℝ}
    (hf0 : f 0 = g 0)
    (hcf : ContinuousOn f (Icc 0 T)) (hcg : ContinuousOn g (Icc 0 T))
    (hf : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (F Ψ (f t)) (Ici t) t)
    (hg : ∀ t ∈ Ico 0 T, HasDerivWithinAt g (F Ψ (g t)) (Ici t) t) :
    EqOn f g (Icc 0 T) := by
  obtain ⟨K, hK⟩ := F_lip Ψ
  exact ODE_solution_unique (v := fun _ x => F Ψ x) (K := K) (fun _ => hK) hcf hf hcg hg hf0

theorem exists_global {M : ℕ} (Ψ : (Fin M → ℝ) → ℝ) :
    ∃ H : ℝ → ℝ, H 0 = 0 ∧ ∀ t, 0 ≤ t → HasDerivWithinAt H (F Ψ (H t)) (Ici 0) t := by
  choose α hα0 hα using exists_on_Icc Ψ
  have agree : ∀ p n : ℕ, p ≤ n → EqOn (α p) (α n) (Icc 0 ((p : ℝ) + 1)) := by
    intro p n hpn
    have hpn' : (p : ℝ) + 1 ≤ n + 1 := by
      have : (p : ℝ) ≤ n := by exact_mod_cast hpn
      linarith
    have hder : ∀ q : ℕ, ∀ t ∈ Ico (0 : ℝ) ((p : ℝ) + 1), q = p ∨ q = n →
        HasDerivWithinAt (α q) (F Ψ (α q t)) (Ici t) t := by
      intro q t ht hq
      have hqle : (p : ℝ) + 1 ≤ q + 1 := by
        rcases hq with rfl | rfl
        · exact le_refl _
        · exact hpn'
      exact hasDerivIci ⟨ht.1, ht.2.trans_le hqle⟩ (hα q t ⟨ht.1, ht.2.le.trans hqle⟩)
    have hcont : ∀ q : ℕ, q = p ∨ q = n → ContinuousOn (α q) (Icc 0 ((p : ℝ) + 1)) := by
      intro q hq t ht
      have hqle : (p : ℝ) + 1 ≤ q + 1 := by
        rcases hq with rfl | rfl
        · exact le_refl _
        · exact hpn'
      exact ((hα q t ⟨ht.1, ht.2.trans hqle⟩).continuousWithinAt).mono
        (Icc_subset_Icc_right hqle)
    exact unique_F Ψ (by rw [hα0, hα0]) (hcont p (Or.inl rfl)) (hcont n (Or.inr rfl))
      (fun t ht => hder p t ht (Or.inl rfl)) (fun t ht => hder n t ht (Or.inr rfl))
  set H : ℝ → ℝ := fun t => α ⌈t⌉₊ t with hH
  have hHα : ∀ N : ℕ, ∀ t ∈ Icc (0 : ℝ) N, H t = α N t := by
    intro N t ht
    have h1 : ⌈t⌉₊ ≤ N := Nat.ceil_le.2 ht.2
    have h2 : t ≤ ⌈t⌉₊ + 1 := by linarith [Nat.le_ceil t]
    exact agree _ _ h1 ⟨ht.1, h2⟩
  refine ⟨H, ?_, ?_⟩
  · simp only [hH, Nat.ceil_zero, hα0]
  · intro t ht
    set N : ℕ := ⌈t⌉₊ + 1 with hN
    have htN : t < N := by
      have := Nat.le_ceil t
      rw [hN]; push_cast; linarith
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hmemN : Icc (0 : ℝ) N ∈ nhdsWithin t (Ici 0) :=
      mem_nhdsWithin.2 ⟨Iio N, isOpen_Iio, htN, fun x hx => ⟨hx.2, le_of_lt hx.1⟩⟩
    have hmemN1 : Icc (0 : ℝ) ((N : ℝ) + 1) ∈ nhdsWithin t (Ici 0) :=
      mem_nhdsWithin.2 ⟨Iio ((N : ℝ) + 1), isOpen_Iio, (show t < (N : ℝ) + 1 by linarith),
        fun x hx => ⟨hx.2, le_of_lt hx.1⟩⟩
    have hd := hα N t ⟨ht, by linarith⟩
    have hd2 : HasDerivWithinAt (α N) (F Ψ (α N t)) (Ici 0) t :=
      hd.mono_of_mem_nhdsWithin hmemN1
    have htmem : t ∈ Icc (0 : ℝ) N := ⟨ht, htN.le⟩
    have := hd2.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hmemN (fun x hx => hHα N x hx)) (hHα N t htmem)
    rw [hHα N t htmem]
    exact this

end SymNormLoad.Dev.Eq22

namespace SymNormLoad

theorem chk_eq_2_2 (M : ℕ) (hM : 2 ≤ M) (Ψ : (Fin M → ℝ) → ℝ)
    (hΨ : IsMonotoneSymmetricNorm Ψ) :
    (∃ h : ℝ → ℝ, IsLoadTransform Ψ h) ∧
      ∀ h₁ h₂ : ℝ → ℝ, IsLoadTransform Ψ h₁ → IsLoadTransform Ψ h₂ →
        Set.EqOn h₁ h₂ (Set.Ici 0) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨H, h0, hd⟩ := Dev.Eq22.exists_global Ψ
    refine ⟨H, h0, fun t ht => ?_⟩
    rw [Dev.Eq22.F_eq]
    exact hd t ht
  · intro h₁ h₂ ⟨h10, hd1⟩ ⟨h20, hd2⟩ t ht
    have key : ∀ (g : ℝ → ℝ), (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt g
        (Real.log (3 / 2) * phiBar Ψ ((M : ℝ) * Real.exp (-g t))) (Set.Ici 0) t) →
        (ContinuousOn g (Set.Icc 0 t) ∧ ∀ s ∈ Set.Ico 0 t,
          HasDerivWithinAt g (Dev.Eq22.F Ψ (g s)) (Set.Ici s) s) := by
      intro g hg
      refine ⟨fun s hs => (hg s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self, ?_⟩
      intro s hs
      rw [← Dev.Eq22.F_eq]
      exact (hg s hs.1).mono (Set.Ici_subset_Ici.2 hs.1)
    obtain ⟨c1, d1⟩ := key h₁ hd1
    obtain ⟨c2, d2⟩ := key h₂ hd2
    exact Dev.Eq22.unique_F Ψ (by rw [h10, h20]) c1 c2 d1 d2 ⟨ht, le_refl t⟩

end SymNormLoad

end

theorem solution : type_of% @SymNormLoad.chk_eq_2_2 := @SymNormLoad.chk_eq_2_2
