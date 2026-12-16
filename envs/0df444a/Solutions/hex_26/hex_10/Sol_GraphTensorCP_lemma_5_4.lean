-- Prove2me | solution 1 for GraphTensorCP.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-16T02:32:15.764798+00:00
-- url     : https://prove2.me/submissions/6c8119b2-2096-4721-8e46-eac51b169dad

import Mathlib
import Definitions.hex_8a.hex_f8.Def_GraphTensorCP_wt
import Definitions.hex_e5.hex_3d.Def_GraphTensorCP_specWeight
import Definitions.hex_30.hex_20.Def_mme_tensor_rank

universe u
open GraphTensorCP

private def labEdge {n : ℕ} (a b : Fin n) {q : ℕ} (_hq : 0 < q) (c : Fin q)
    (x y : Fin n) : Fin (edgeDim a b q x y) :=
  if h : (x = a ∧ y = b) ∨ (x = b ∧ y = a) then
    ⟨c.1, by dsimp [edgeDim]; rw [if_pos h]; exact c.2⟩
  else
    ⟨0, by dsimp [edgeDim]; rw [if_neg h]; omega⟩

private lemma labEdge_symm {n : ℕ} (a b : Fin n) {q : ℕ} (hq : 0 < q) (c : Fin q) :
    IsSymmLabel (labEdge a b hq c) := fun x y => by
  by_cases h1 : (x = a ∧ y = b) ∨ (x = b ∧ y = a) <;>
    by_cases h2 : (y = a ∧ x = b) ∨ (y = b ∧ x = a) <;>
    simp [labEdge, h1, h2] <;> tauto

private lemma labEdge_eq_iff_left {n : ℕ} {a b : Fin n} {q : ℕ} (hq : 0 < q)
    {c₁ c₂ : Fin q} : labEdge a b hq c₁ a = labEdge a b hq c₂ a ↔ c₁ = c₂ := by
  refine ⟨fun heq => Fin.ext ?_, fun h => h ▸ rfl⟩
  have h := congrArg Fin.val (congr_fun heq b)
  have hc : (a = a ∧ b = b) ∨ (a = b ∧ b = a) := Or.inl ⟨rfl, rfl⟩
  simpa [labEdge, hc] using h

private lemma labEdge_eq_iff_right {n : ℕ} {a b : Fin n} {q : ℕ} (hq : 0 < q)
    {c₁ c₂ : Fin q} : labEdge a b hq c₁ b = labEdge a b hq c₂ b ↔ c₁ = c₂ := by
  refine ⟨fun heq => Fin.ext ?_, fun h => h ▸ rfl⟩
  have h := congrArg Fin.val (congr_fun heq a)
  have hc : (b = a ∧ a = b) ∨ (b = b ∧ a = a) := Or.inr ⟨rfl, rfl⟩
  simpa [labEdge, hc] using h

private lemma labEdge_of_ne {n : ℕ} {a b v : Fin n} (hva : v ≠ a) (hvb : v ≠ b)
    {q : ℕ} (hq : 0 < q) (c₁ c₂ : Fin q) :
    labEdge a b hq c₁ v = labEdge a b hq c₂ v := by
  funext y
  have hneg : ¬((v = a ∧ y = b) ∨ (v = b ∧ y = a)) := fun h => by
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
  simp [labEdge, hneg]

private lemma edgeTensor_t_eq (K : Type u) [Field K] {n : ℕ} (a b : Fin n) {q : ℕ} (hq : 0 < q) :
    (edgeTensor K a b q).t =
      ∑ c : Fin q, PiTensorProduct.tprod K
        (fun v => (Pi.single (labEdge a b hq c v) (1 : K) : (edgeTensor K a b q).V v)) := by
  classical
  refine (Finset.sum_bij (fun c _ => labEdge a b hq c) ?_ ?_ ?_ (fun _ _ => rfl)).symm
  · intro c _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, labEdge_symm a b hq c⟩
  · intro c₁ _ c₂ _ heq
    exact (labEdge_eq_iff_left hq).mp (congr_fun heq a)
  · intro lab hlab
    have hsymm := (Finset.mem_filter.mp hlab).2
    have hQab : edgeDim a b q a b = q := by dsimp [edgeDim]; simp
    have hqab : (lab a b).1 < q := by have := (lab a b).2; omega
    refine ⟨⟨(lab a b).1, hqab⟩, Finset.mem_univ _, funext fun x => funext fun y => Fin.ext ?_⟩
    dsimp [labEdge]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact hsymm _ _
    · have hQ1 : edgeDim a b q x y = 1 := by dsimp [edgeDim]; rw [if_neg h]
      have := (lab x y).2; omega

private lemma interchange_tprod {K : Type u} [Field K] {n : ℕ} {V W : Fin n → Type u}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (v : ∀ i, V i) (w : ∀ i, W i) :
    MME.interchange (PiTensorProduct.tprod K v) (PiTensorProduct.tprod K w) =
      PiTensorProduct.tprod K (fun i => v i ⊗ₜ[K] w i) := by
  show (MME.interchange (PiTensorProduct.tprod K v)) (PiTensorProduct.tprod K w) = _
  unfold MME.interchange
  rw [PiTensorProduct.lift.tprod]
  show (PiTensorProduct.lift (MME.interchangeInner v)) (PiTensorProduct.tprod K w) = _
  rw [PiTensorProduct.lift.tprod]
  rfl

private lemma restrict_one_edgeTensor (K : Type u) [Field K] {n : ℕ} (a b : Fin n)
    {q : ℕ} (hq : 0 < q) :
    MME.TensorObj.Restrict MME.TensorObj.oneObj (edgeTensor K a b q) := by
  classical
  let z : (x y : Fin n) → Fin (edgeDim a b q x y) := labEdge a b hq ⟨0, hq⟩
  refine ⟨fun v => LinearMap.proj (z v), ?_⟩
  refine (map_sum (PiTensorProduct.map (fun v => LinearMap.proj (z v))) _ _).trans ?_
  rw [Finset.sum_eq_single z]
  · refine (PiTensorProduct.map_tprod _ _).trans (congrArg (PiTensorProduct.tprod K) (funext fun v => ?_))
    change (Pi.single (z v) (1 : K) : (edgeTensor K a b q).V v) (z v) = 1
    rw [Pi.single_eq_same]
  · intro lab _ hne
    obtain ⟨v, hv⟩ : ∃ v : Fin n, lab v ≠ z v := by
      by_contra h; push Not at h; exact hne (funext h)
    refine (PiTensorProduct.map_tprod _ _).trans
      (MultilinearMap.map_coord_zero (PiTensorProduct.tprod K) v ?_)
    change (Pi.single (lab v) (1 : K) : (edgeTensor K a b q).V v) (z v) = 0
    rw [Pi.single_eq_of_ne (Ne.symm hv)]
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, labEdge_symm a b hq ⟨0, hq⟩⟩) h

private lemma edge_restrict_kron (K : Type u) [Field K] {n : ℕ} (i j k : Fin n)
    {q : ℕ} (hq : 0 < q) :
    MME.TensorObj.Restrict (edgeTensor K i j q)
      (MME.TensorObj.kron (edgeTensor K i k q) (edgeTensor K k j q)) := by
  classical
  let rank1 : ∀ (v : Fin n) (a : (y : Fin n) → Fin (edgeDim i k q v y))
      (b : (y : Fin n) → Fin (edgeDim k j q v y)) (d : (y : Fin n) → Fin (edgeDim i j q v y)),
      (edgeTensor K i k q).V v →ₗ[K] (edgeTensor K k j q).V v →ₗ[K] (edgeTensor K i j q).V v :=
    fun v a b d =>
      LinearMap.mk₂ K
        (fun x y => (x a * y b) • (Pi.single d (1 : K) : (edgeTensor K i j q).V v))
        (fun x₁ x₂ y => by
          have h : (x₁ + x₂) a = x₁ a + x₂ a := rfl
          rw [h, add_mul]
          exact add_smul (x₁ a * y b) (x₂ a * y b) (Pi.single d (1 : K) : (edgeTensor K i j q).V v))
        (fun r x y => by
          have h : (r • x) a = r * x a := rfl
          rw [h, mul_assoc]
          exact mul_smul r (x a * y b) (Pi.single d (1 : K) : (edgeTensor K i j q).V v))
        (fun x y₁ y₂ => by
          have h : (y₁ + y₂) b = y₁ b + y₂ b := rfl
          rw [h, mul_add]
          exact add_smul (x a * y₁ b) (x a * y₂ b) (Pi.single d (1 : K) : (edgeTensor K i j q).V v))
        (fun r x y => by
          have h : (r • y) b = r * y b := rfl
          rw [h, mul_left_comm]
          exact mul_smul r (x a * y b) (Pi.single d (1 : K) : (edgeTensor K i j q).V v))
  have hrank1 : ∀ (v : Fin n) (a : (y : Fin n) → Fin (edgeDim i k q v y))
      (b : (y : Fin n) → Fin (edgeDim k j q v y)) (d : (y : Fin n) → Fin (edgeDim i j q v y))
      (x : (edgeTensor K i k q).V v) (y : (edgeTensor K k j q).V v),
      rank1 v a b d x y = (x a * y b) • (Pi.single d (1 : K) : (edgeTensor K i j q).V v) :=
    fun _ _ _ _ _ _ => rfl
  let B : ∀ v : Fin n, (edgeTensor K i k q).V v →ₗ[K] (edgeTensor K k j q).V v →ₗ[K]
      (edgeTensor K i j q).V v := fun v =>
    if v = i ∨ v = j ∨ v = k then
      ∑ c : Fin q, rank1 v (labEdge i k hq c v) (labEdge k j hq c v) (labEdge i j hq c v)
    else
      rank1 v (labEdge i k hq ⟨0, hq⟩ v) (labEdge k j hq ⟨0, hq⟩ v) (labEdge i j hq ⟨0, hq⟩ v)
  let f : ∀ v : Fin n, (MME.TensorObj.kron (edgeTensor K i k q) (edgeTensor K k j q)).V v →ₗ[K]
      (edgeTensor K i j q).V v := fun v => TensorProduct.lift (B v)
  refine ⟨f, ?_⟩
  let T₁ : Fin q → ∀ v : Fin n, (edgeTensor K i k q).V v := fun c v =>
    Pi.single (labEdge i k hq c v) (1 : K)
  let T₂ : Fin q → ∀ v : Fin n, (edgeTensor K k j q).V v := fun c v =>
    Pi.single (labEdge k j hq c v) (1 : K)
  have hkron : (MME.TensorObj.kron (edgeTensor K i k q) (edgeTensor K k j q)).t =
      ∑ c₁ : Fin q, ∑ c₂ : Fin q, PiTensorProduct.tprod K (fun v => T₁ c₁ v ⊗ₜ[K] T₂ c₂ v) := by
    refine (congrArg₂ (fun a b => (MME.interchange a) b)
      (edgeTensor_t_eq K i k hq) (edgeTensor_t_eq K k j hq)).trans ?_
    change (MME.interchange (∑ c₁ : Fin q, PiTensorProduct.tprod K (T₁ c₁)))
      (∑ c₂ : Fin q, PiTensorProduct.tprod K (T₂ c₂)) = _
    rw [map_sum MME.interchange, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun c₂ _ => interchange_tprod _ _
  rw [hkron, edgeTensor_t_eq K i j hq]
  refine (map_sum (PiTensorProduct.map f) _ _).trans (Finset.sum_congr rfl fun c₁ _ => ?_)
  refine (map_sum (PiTensorProduct.map f) _ _).trans ((Finset.sum_eq_single c₁ ?_
    (fun h => absurd (Finset.mem_univ c₁) h)).trans ?_)
  · intro c₂ _ hc₂
    refine (PiTensorProduct.map_tprod f _).trans
      (MultilinearMap.map_coord_zero (PiTensorProduct.tprod K) k ?_)
    change TensorProduct.lift (B k) (T₁ c₁ k ⊗ₜ[K] T₂ c₂ k) = 0
    rw [TensorProduct.lift.tmul]
    dsimp only [B]
    rw [if_pos (Or.inr (Or.inr rfl)), LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    erw [hrank1]
    by_cases hc : c = c₁
    · subst hc
      have hne : labEdge k j hq c k ≠ labEdge k j hq c₂ k :=
        fun h => hc₂ ((labEdge_eq_iff_left hq).mp h).symm
      simp [T₂, hne]; rfl
    · have hne : labEdge i k hq c k ≠ labEdge i k hq c₁ k :=
        fun h => hc ((labEdge_eq_iff_right hq).mp h)
      simp [T₁, hne]; rfl
  · refine (PiTensorProduct.map_tprod f _).trans (congrArg (PiTensorProduct.tprod K) (funext fun v => ?_))
    change TensorProduct.lift (B v) (T₁ c₁ v ⊗ₜ[K] T₂ c₁ v) = Pi.single (labEdge i j hq c₁ v) (1 : K)
    rw [TensorProduct.lift.tmul]
    dsimp only [B]
    by_cases hv : v = i ∨ v = j ∨ v = k
    · rw [if_pos hv, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single c₁]
      · erw [hrank1]
        simp [T₁, T₂]; rfl
      · intro c _ hc
        erw [hrank1]
        rcases hv with hvi | hvj | hvk
        · have hne : labEdge i k hq c v ≠ labEdge i k hq c₁ v :=
            fun h => hc ((labEdge_eq_iff_left hq).mp (hvi ▸ h))
          simp [T₁, hne]; rfl
        · have hne : labEdge k j hq c v ≠ labEdge k j hq c₁ v :=
            fun h => hc ((labEdge_eq_iff_right hq).mp (hvj ▸ h))
          simp [T₂, hne]; rfl
        · have hne : labEdge i k hq c v ≠ labEdge i k hq c₁ v :=
            fun h => hc ((labEdge_eq_iff_right hq).mp (hvk ▸ h))
          simp [T₁, hne]; rfl
      · intro h; exact absurd (Finset.mem_univ c₁) h
    · rw [if_neg hv]
      erw [hrank1]
      push Not at hv
      rcases hv with ⟨hvi, hvj, hvk⟩
      rw [labEdge_of_ne hvi hvk hq ⟨0, hq⟩ c₁, labEdge_of_ne hvk hvj hq ⟨0, hq⟩ c₁,
        labEdge_of_ne hvi hvj hq ⟨0, hq⟩ c₁]
      simp [T₁, T₂]; rfl

theorem solution {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (i j k : Fin n) (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) (q : ℕ) (hq : 0 < q) :
    MME.TensorObj.Restrict (edgeTensor K i j q)
        (MME.TensorObj.kron (edgeTensor K i k q) (edgeTensor K k j q)) ∧
      ∀ φ : Spec K n hn, specWeight φ i j ≤ specWeight φ i k + specWeight φ k j := by
  refine ⟨edge_restrict_kron K i j k hq, fun φ => ?_⟩
  have hge1 : ∀ a b : Fin n, (1 : ℝ) ≤ φ (MME.TensorQ.toQ (edgeTensor K a b 2)) := fun a b => by
    have hmono := φ.monotone' ((MME.TensorQ.le_toQ _ _).mpr (restrict_one_edgeTensor K a b zero_lt_two))
    rwa [← MME.TensorQ.toQ_one, map_one] at hmono
  have hle : φ (MME.TensorQ.toQ (edgeTensor K i j 2)) ≤
      φ (MME.TensorQ.toQ (edgeTensor K i k 2)) * φ (MME.TensorQ.toQ (edgeTensor K k j 2)) := by
    have hmono := φ.monotone'
      ((MME.TensorQ.le_toQ _ _).mpr (edge_restrict_kron K i j k zero_lt_two))
    rwa [← MME.TensorQ.toQ_mul, map_mul] at hmono
  have hpos_ij : 0 < φ (MME.TensorQ.toQ (edgeTensor K i j 2)) := by linarith [hge1 i j]
  have hpos_ik : 0 < φ (MME.TensorQ.toQ (edgeTensor K i k 2)) := by linarith [hge1 i k]
  have hpos_kj : 0 < φ (MME.TensorQ.toQ (edgeTensor K k j 2)) := by linarith [hge1 k j]
  have hlog : Real.logb 2 (φ (MME.TensorQ.toQ (edgeTensor K i j 2))) ≤
      Real.logb 2 (φ (MME.TensorQ.toQ (edgeTensor K i k 2))) +
      Real.logb 2 (φ (MME.TensorQ.toQ (edgeTensor K k j 2))) := by
    rw [← Real.logb_mul hpos_ik.ne' hpos_kj.ne', Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right (Real.log_le_log hpos_ij hle) (Real.log_pos one_lt_two).le
  simpa [specWeight, hij, hik, hjk.symm] using hlog
