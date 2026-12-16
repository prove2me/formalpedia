-- Prove2me | solution 1 for GraphTensorCP.lemma_2_25
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-16T02:17:52.731074+00:00
-- url     : https://prove2.me/submissions/a2fc22f0-94f2-4cfd-b95b-5d7ac0996cb9

import Mathlib
import Definitions.hex_70.hex_e3.Def_GraphTensorCP_IsDimMatrix
import Definitions.hex_8a.hex_f8.Def_GraphTensorCP_wt
import Definitions.hex_e5.hex_3d.Def_GraphTensorCP_specWeight
import Theorems.hex_96.hex_80.Thm_GraphTensorCP_wt_tensorQ_mul
import Theorems.hex_76.hex_d8.Thm_GraphTensorCP_dyadic_pow_sandwich

universe u
open GraphTensorCP

private lemma restrict_one_wt {K : Type u} [Field K] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : ∀ a b, 0 < Q a b) :
    MME.TensorObj.Restrict MME.TensorObj.oneObj (wt K Q) := by
  classical
  let z : (a b : Fin n) → Fin (Q a b) := fun a b => ⟨0, hQ a b⟩
  refine ⟨fun v => LinearMap.proj (z v), ?_⟩
  refine (map_sum (PiTensorProduct.map (fun v => LinearMap.proj (z v))) _ _).trans ?_
  rw [Finset.sum_eq_single z]
  · refine (PiTensorProduct.map_tprod _ _).trans (congrArg (PiTensorProduct.tprod K) (funext fun v => ?_))
    change (Pi.single (z v) (1 : K) : (wt K Q).V v) (z v) = 1
    rw [Pi.single_eq_same]
  · intro lab _ hne
    obtain ⟨v, hv⟩ : ∃ v : Fin n, lab v ≠ z v := by
      by_contra h; push Not at h; exact hne (funext h)
    refine (PiTensorProduct.map_tprod _ _).trans (MultilinearMap.map_coord_zero (PiTensorProduct.tprod K) v ?_)
    change (Pi.single (lab v) (1 : K) : (wt K Q).V v) (z v) = 0
    rw [Pi.single_eq_of_ne (Ne.symm hv)]
  · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩) h

private lemma restrict_edgeTensor_diag {K : Type u} [Field K] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) {q : ℕ} (_hq : 0 < q) :
    MME.TensorObj.Restrict (edgeTensor K i j q) (MME.TensorObj.diagObj K n q) := by
  classical
  let Q := edgeDim i j q
  let labOf : Fin q → (a b : Fin n) → Fin (Q a b) := fun c a b =>
    if h : (a = i ∧ b = j) ∨ (a = j ∧ b = i) then ⟨c.1, by dsimp [Q, edgeDim]; rw [if_pos h]; exact c.2⟩
    else ⟨0, by dsimp [Q, edgeDim]; rw [if_neg h]; omega⟩
  have hwt : (edgeTensor K i j q).t =
      ∑ c : Fin q, PiTensorProduct.tprod K (fun v => (Pi.single (labOf c v) (1 : K) : (wt K Q).V v)) := by
    refine (Finset.sum_bij (fun c _ => labOf c) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro c _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b => ?_⟩
      by_cases h1 : (a = i ∧ b = j) ∨ (a = j ∧ b = i) <;>
        by_cases h2 : (b = i ∧ a = j) ∨ (b = j ∧ a = i) <;> simp [labOf, h1, h2] <;> tauto
    · intro c₁ _ c₂ _ heq
      have hc : (i = i ∧ j = j) ∨ (i = j ∧ j = i) := Or.inl ⟨rfl, rfl⟩
      have h := congrArg Fin.val (congr_fun (congr_fun heq i) j)
      simp only [labOf, dif_pos hc] at h; exact Fin.ext h
    · intro lab hlab
      have hsymm := (Finset.mem_filter.mp hlab).2
      have hQij : Q i j = q := by dsimp [Q, edgeDim]; simp
      have hqij : (lab i j).1 < q := by have := (lab i j).2; omega
      refine ⟨⟨(lab i j).1, hqij⟩, Finset.mem_univ _, funext fun a => funext fun b => Fin.ext ?_⟩
      dsimp [labOf]; split_ifs with h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact hsymm _ _
      · have hQ1 : Q a b = 1 := by dsimp [Q, edgeDim]; rw [if_neg h]
        have := (lab a b).2; omega
  let f : ∀ v : Fin n, (Fin q → K) →ₗ[K] (wt K Q).V v := fun v =>
    ∑ c : Fin q, LinearMap.smulRight (LinearMap.proj c) (Pi.single (labOf c v) (1 : K) : (wt K Q).V v)
  refine ⟨f, ?_⟩
  rw [hwt]
  show PiTensorProduct.map f (∑ k : Fin q, PiTensorProduct.tprod K (fun _ => (Pi.single k 1 : Fin q → K))) = _
  refine (map_sum (PiTensorProduct.map f) _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
  refine (PiTensorProduct.map_tprod f _).trans (congrArg (PiTensorProduct.tprod K) (funext fun v => ?_))
  dsimp only [f]; rw [LinearMap.coe_sum, Finset.sum_apply]
  change ∑ c : Fin q, ((Pi.single k (1 : K) : Fin q → K) c) • (Pi.single (labOf c v) (1 : K) : (wt K Q).V v) = _
  rw [Finset.sum_eq_single k (fun c _ hck => by rw [Pi.single_eq_of_ne hck, zero_smul])
    (fun hk => absurd (Finset.mem_univ k) hk), Pi.single_eq_same, one_smul]

private lemma restrict_wt_mono {K : Type u} [Field K] {n : ℕ}
    {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℕ} (hle : ∀ a b, Q₁ a b ≤ Q₂ a b) :
    MME.TensorObj.Restrict (wt K Q₁) (wt K Q₂) := by
  classical
  let lift : ∀ v, ((j : Fin n) → Fin (Q₁ v j)) → ((j : Fin n) → Fin (Q₂ v j)) :=
    fun v x j => ⟨(x j).1, lt_of_lt_of_le (x j).2 (hle v j)⟩
  have hlift_inj : ∀ v, Function.Injective (lift v) := fun v x y h =>
    funext fun j => Fin.ext (by have := congrArg Fin.val (congr_fun h j); exact this)
  let f : ∀ v : Fin n, (wt K Q₂).V v →ₗ[K] (wt K Q₁).V v := fun v =>
    { toFun := fun h x => h (lift v x), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine ⟨f, ?_⟩
  let S₂ := Finset.univ.filter (fun lab : (a b : Fin n) → Fin (Q₂ a b) => IsSymmLabel lab)
  let P : ((a b : Fin n) → Fin (Q₂ a b)) → Prop := fun lab => ∀ a b, (lab a b).1 < Q₁ a b
  have ht₁ : (wt K Q₁).t = ∑ lab ∈ Finset.univ.filter (fun l : (a b : Fin n) → Fin (Q₁ a b) => IsSymmLabel l),
      PiTensorProduct.tprod K (fun v => (Pi.single (lab v) (1 : K) : (wt K Q₁).V v)) := rfl
  have ht₂ : (wt K Q₂).t = ∑ lab ∈ S₂,
      PiTensorProduct.tprod K (fun v => (Pi.single (lab v) (1 : K) : (wt K Q₂).V v)) := rfl
  rw [ht₁, ht₂]
  refine (map_sum (PiTensorProduct.map f) _ _).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not S₂ P]
  have hzero : (∑ lab ∈ S₂.filter (fun l => ¬P l),
      PiTensorProduct.map f (PiTensorProduct.tprod K fun v => (Pi.single (lab v) (1 : K) : (wt K Q₂).V v))) = 0 := by
    refine Finset.sum_eq_zero fun lab hlab => ?_
    have hnp : ¬ ∀ a b, (lab a b).1 < Q₁ a b := (Finset.mem_filter.mp hlab).2
    push Not at hnp; obtain ⟨v, b, hvb⟩ := hnp
    refine (PiTensorProduct.map_tprod f _).trans (MultilinearMap.map_coord_zero (PiTensorProduct.tprod K) v ?_)
    change (fun x => (Pi.single (lab v) (1 : K) : (wt K Q₂).V v) (lift v x)) = 0
    funext x; dsimp only [Pi.zero_apply]; rw [Pi.single_eq_of_ne]
    intro heq; have := congrArg Fin.val (congr_fun heq b); have hx := (x b).2; dsimp [lift] at this; omega
  refine Eq.trans (congrArg₂ (· + ·) rfl hzero) ((add_zero _).trans ?_)
  refine Finset.sum_bij (fun lab hlab => fun a b => ⟨(lab a b).1, (Finset.mem_filter.mp hlab).2 a b⟩) ?_ ?_ ?_ ?_
  · intro lab hlab; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hlab).1).2⟩
  · intro l₁ _ l₂ _ heq; exact funext fun a => funext fun b => Fin.ext (by have h := congrArg Fin.val (congr_fun (congr_fun heq a) b); exact h)
  · intro lab₁ hlab₁
    exact ⟨fun a b => lift a (lab₁ a) b, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hlab₁).2⟩, fun a b => (lab₁ a b).2⟩, funext fun a => funext fun b => Fin.ext rfl⟩
  · intro lab hlab
    refine (PiTensorProduct.map_tprod f _).trans (congrArg (PiTensorProduct.tprod K) (funext fun v => ?_))
    let y : (j : Fin n) → Fin (Q₁ v j) := fun b => ⟨(lab v b).1, (Finset.mem_filter.mp hlab).2 v b⟩
    have hy : lift v y = lab v := funext fun b => Fin.ext rfl
    change (fun x => (Pi.single (lab v) (1 : K) : (wt K Q₂).V v) (lift v x)) = (Pi.single y (1 : K) : (wt K Q₁).V v)
    funext x; by_cases hx : x = y
    · rw [hx, hy, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (fun h => hx ((hlift_inj v) (h.trans hy.symm))), Pi.single_eq_of_ne hx]

private lemma restrict_diag2_star {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let Q : Matrix (Fin n) (Fin n) ℕ := fun a b => if (a = i₀ ∧ b ≠ i₀) ∨ (b = i₀ ∧ a ≠ i₀) then 2 else 1
    MME.TensorObj.Restrict (MME.TensorObj.diagObj K n 2) (wt K Q) := by
  classical
  intro i₀ Q
  let lab₀ : (a b : Fin n) → Fin (Q a b) := fun a b => ⟨0, by dsimp [Q]; split_ifs <;> omega⟩
  let lab₁ : (a b : Fin n) → Fin (Q a b) := fun a b =>
    if h : (a = i₀ ∧ b ≠ i₀) ∨ (b = i₀ ∧ a ≠ i₀) then ⟨1, by dsimp [Q]; rw [if_pos h]; omega⟩
    else ⟨0, by dsimp [Q]; rw [if_neg h]; omega⟩
  have hsymm1 : IsSymmLabel lab₁ := fun a b => by
    by_cases h1 : (a = i₀ ∧ b ≠ i₀) ∨ (b = i₀ ∧ a ≠ i₀) <;>
      by_cases h2 : (b = i₀ ∧ a ≠ i₀) ∨ (a = i₀ ∧ b ≠ i₀) <;> simp [lab₁, h1, h2] <;> tauto
  have hne01 : ∀ v : Fin n, lab₀ v ≠ lab₁ v := fun v heq => by
    by_cases hv : v = i₀
    · subst hv; have hj₁ : (⟨1, hn⟩ : Fin n) ≠ i₀ := fun h => by have := congrArg Fin.val h; simp [i₀] at this
      have h := congrArg Fin.val (congr_fun heq ⟨1, hn⟩); simp [lab₀, lab₁, hj₁] at h
    · have h := congrArg Fin.val (congr_fun heq i₀); simp [lab₀, lab₁, hv] at h
  let f : ∀ v : Fin n, (wt K Q).V v →ₗ[K] (Fin 2 → K) := fun v =>
    LinearMap.smulRight (LinearMap.proj (lab₀ v)) (Pi.single (0 : Fin 2) (1 : K)) +
    LinearMap.smulRight (LinearMap.proj (lab₁ v)) (Pi.single (1 : Fin 2) (1 : K))
  refine ⟨f, ?_⟩
  let S := Finset.univ.filter (fun lab : (a b : Fin n) → Fin (Q a b) => IsSymmLabel lab)
  have ht : (wt K Q).t = ∑ lab ∈ S, PiTensorProduct.tprod K (fun v => (Pi.single (lab v) (1 : K) : (wt K Q).V v)) := rfl
  have hother : ∀ lab ∈ S, lab ≠ lab₀ → lab ≠ lab₁ →
      PiTensorProduct.map f (PiTensorProduct.tprod K fun v => (Pi.single (lab v) (1 : K) : (wt K Q).V v)) = 0 := by
    intro lab hlab hne0 hne1
    have hsymm := (Finset.mem_filter.mp hlab).2
    have hQ1 : ∀ a b, a ≠ i₀ → b ≠ i₀ → Q a b = 1 := fun a b ha hb => by dsimp [Q]; rw [if_neg]; tauto
    have hi0 : lab i₀ ≠ lab₀ i₀ := fun heq => hne0 (funext fun a => funext fun b => Fin.ext (by
      by_cases ha : a = i₀
      · subst ha; exact congrArg Fin.val (congr_fun heq b)
      · by_cases hb : b = i₀
        · subst hb; rw [hsymm a i₀]; exact congrArg Fin.val (congr_fun heq a)
        · have := hQ1 a b ha hb; have := (lab a b).2; omega))
    have hi1 : lab i₀ ≠ lab₁ i₀ := fun heq => hne1 (funext fun a => funext fun b => Fin.ext (by
      by_cases ha : a = i₀
      · subst ha; exact congrArg Fin.val (congr_fun heq b)
      · by_cases hb : b = i₀
        · subst hb; rw [hsymm a i₀]; exact (congrArg Fin.val (congr_fun heq a)).trans (hsymm1 i₀ a)
        · have := hQ1 a b ha hb; have := (lab a b).2; have := (lab₁ a b).2; omega))
    refine (PiTensorProduct.map_tprod f _).trans (MultilinearMap.map_coord_zero (PiTensorProduct.tprod K) i₀ ?_)
    change (Pi.single (lab i₀) (1 : K) : (wt K Q).V i₀) (lab₀ i₀) • Pi.single (0 : Fin 2) (1 : K) +
      (Pi.single (lab i₀) (1 : K) : (wt K Q).V i₀) (lab₁ i₀) • Pi.single (1 : Fin 2) (1 : K) = 0
    rw [Pi.single_eq_of_ne hi0.symm, Pi.single_eq_of_ne hi1.symm, zero_smul, zero_smul, add_zero]
  rw [ht]
  refine (map_sum (PiTensorProduct.map f) _ _).trans ?_
  refine (Finset.sum_eq_add lab₀ lab₁ (fun h => hne01 i₀ (congr_fun h i₀))
    (fun lab hlab hne => hother lab hlab hne.1 hne.2)
    (fun h => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩) h)
    (fun h => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsymm1⟩) h)).trans ?_
  refine (congrArg₂ (· + ·) (PiTensorProduct.map_tprod f _) (PiTensorProduct.map_tprod f _)).trans ?_
  change (PiTensorProduct.tprod K fun v => _) + (PiTensorProduct.tprod K fun v => _) = (MME.TensorObj.diagObj K n 2).t
  dsimp [MME.TensorObj.diagObj]; rw [Fin.sum_univ_two]
  congr 1 <;> refine congrArg (PiTensorProduct.tprod K) (funext fun v => ?_)
  · change (Pi.single (lab₀ v) (1 : K) : (wt K Q).V v) (lab₀ v) • Pi.single (0 : Fin 2) (1 : K) +
      (Pi.single (lab₀ v) (1 : K) : (wt K Q).V v) (lab₁ v) • Pi.single (1 : Fin 2) (1 : K) = _
    rw [Pi.single_eq_same, one_smul, Pi.single_eq_of_ne (hne01 v).symm, zero_smul, add_zero]
  · change (Pi.single (lab₁ v) (1 : K) : (wt K Q).V v) (lab₀ v) • Pi.single (0 : Fin 2) (1 : K) +
      (Pi.single (lab₁ v) (1 : K) : (wt K Q).V v) (lab₁ v) • Pi.single (1 : Fin 2) (1 : K) = _
    rw [Pi.single_eq_of_ne (hne01 v), zero_smul, zero_add, Pi.single_eq_same, one_smul]

theorem solution {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (φ : Spec K n hn) :
    (∀ i j : Fin n, i < j → 0 ≤ specWeight φ i j ∧ specWeight φ i j ≤ 1) ∧
    (∀ i j : Fin n, i < j → ∀ q : ℕ, 0 < q →
      φ (MME.TensorQ.toQ (edgeTensor K i j q)) = (q : ℝ) ^ specWeight φ i j) ∧
    (∀ Q : Matrix (Fin n) (Fin n) ℕ, IsDimMatrix Q →
      φ (MME.TensorQ.toQ (wt K Q)) =
          (∏ i, ∏ j, if i < j then (Q i j : ℝ) ^ specWeight φ i j else 1) ∧
        φ (MME.TensorQ.toQ (wt K Q)) =
          (2 : ℝ) ^ (∑ i, ∑ j, if i < j then logWeight Q i j * specWeight φ i j else 0)) ∧
    (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (q : ℕ), 0 < q →
      φ (MME.TensorQ.toQ (wt K (graphDim G q))) =
        (q : ℝ) ^ (∑ i, ∑ j, if i < j ∧ G.Adj i j then specWeight φ i j else 0)) ∧
    1 ≤ ∑ j : Fin n, if (⟨0, by omega⟩ : Fin n) < j then specWeight φ ⟨0, by omega⟩ j else 0 := by
  have hedge_ge1 : ∀ (i j : Fin n) (q : ℕ), 0 < q → (1 : ℝ) ≤ φ (MME.TensorQ.toQ (edgeTensor K i j q)) := fun i j q hq => by
    have hmono : φ 1 ≤ φ (MME.TensorQ.toQ (edgeTensor K i j q)) :=
      φ.monotone' (restrict_one_wt (edgeDim i j q) (fun a b => by dsimp [edgeDim]; split_ifs <;> omega))
    rwa [map_one] at hmono
  have hedge_mul : ∀ (i j : Fin n) {p q : ℕ}, 0 < p → 0 < q →
      MME.TensorQ.toQ (edgeTensor K i j p) * MME.TensorQ.toQ (edgeTensor K i j q) =
        MME.TensorQ.toQ (edgeTensor K i j (p * q)) := fun i j {p q} hp hq => by
    have hmul := (GraphTensorCP_wt_tensorQ_mul (K := K) (n := n)).1 (edgeDim i j p) (edgeDim i j q)
      (by ext a b; simp only [Matrix.transpose_apply, edgeDim]; exact if_congr (by tauto) rfl rfl)
      (fun a b => by dsimp [edgeDim]; split_ifs <;> omega)
      (by ext a b; simp only [Matrix.transpose_apply, edgeDim]; exact if_congr (by tauto) rfl rfl)
      (fun a b => by dsimp [edgeDim]; split_ifs <;> omega)
    have hmat : (fun a b => edgeDim i j p a b * edgeDim i j q a b) = edgeDim i j (p * q) := by
      ext a b; dsimp [edgeDim]; split_ifs <;> simp
    simpa [edgeTensor, hmat] using hmul
  have h1 : ∀ i j : Fin n, i < j → 0 ≤ specWeight φ i j ∧ specWeight φ i j ≤ 1 := fun i j hij => by
    have h1_le := hedge_ge1 i j 2 zero_lt_two
    have hle_2 : φ (MME.TensorQ.toQ (edgeTensor K i j 2)) ≤ 2 := by
      have hmono : φ (MME.TensorQ.toQ (edgeTensor K i j 2)) ≤ φ ((2 : ℕ) : MME.TensorQ K n) :=
        φ.monotone' (restrict_edgeTensor_diag hij.ne zero_lt_two)
      rwa [map_natCast, Nat.cast_ofNat] at hmono
    rw [show specWeight φ i j = Real.logb 2 (φ (MME.TensorQ.toQ (edgeTensor K i j 2))) from by simp [specWeight, hij.ne]]
    refine ⟨Real.logb_nonneg one_lt_two h1_le, ?_⟩
    rw [Real.logb, div_le_one (Real.log_pos one_lt_two)]; exact Real.log_le_log (by linarith) hle_2
  have h2 : ∀ i j : Fin n, i < j → ∀ q : ℕ, 0 < q →
      φ (MME.TensorQ.toQ (edgeTensor K i j q)) = (q : ℝ) ^ specWeight φ i j := by
    intro i j hij q hq
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq) with rfl | hq_gt1
    · have hsq : φ (MME.TensorQ.toQ (edgeTensor K i j 1)) * φ (MME.TensorQ.toQ (edgeTensor K i j 1)) =
          φ (MME.TensorQ.toQ (edgeTensor K i j 1)) := by rw [← map_mul, hedge_mul i j one_pos one_pos, mul_one]
      have hne0 : φ (MME.TensorQ.toQ (edgeTensor K i j 1)) ≠ 0 := by have := hedge_ge1 i j 1 one_pos; linarith
      simp [mul_left_cancel₀ hne0 (hsq.trans (mul_one _).symm)]
    · have hpow_f : ∀ {r : ℕ}, 0 < r → ∀ m : ℕ, 1 ≤ m →
          φ (MME.TensorQ.toQ (edgeTensor K i j (r ^ m))) = (φ (MME.TensorQ.toQ (edgeTensor K i j r))) ^ m :=
        fun {r} hr m hm => by
          induction m, hm using Nat.le_induction with
          | base => simp
          | succ m hm ih => rw [pow_succ, ← hedge_mul i j (pow_pos hr m) hr, map_mul, ih, pow_succ]
      have hlog_eq : Real.logb 2 (φ (MME.TensorQ.toQ (edgeTensor K i j q))) = Real.logb 2 (q : ℝ) * specWeight φ i j := by
        rw [show specWeight φ i j = Real.logb 2 (φ (MME.TensorQ.toQ (edgeTensor K i j 2))) from by simp [specWeight, hij.ne]]
        refine (GraphTensorCP_dyadic_pow_sandwich hq_gt1).2 (hedge_ge1 i j 2 zero_lt_two) (hedge_ge1 i j q hq) fun N hN => ?_
        obtain ⟨hd_pos, h2d_le, hqN_le⟩ := (GraphTensorCP_dyadic_pow_sandwich hq_gt1).1 N hN
        set d := Nat.floor ((N : ℝ) * Real.logb 2 (q : ℝ))
        have hmono : ∀ {a b : ℕ}, a ≤ b → φ (MME.TensorQ.toQ (edgeTensor K i j a)) ≤ φ (MME.TensorQ.toQ (edgeTensor K i j b)) :=
          fun hab => φ.monotone' (restrict_wt_mono fun _ _ => by dsimp [edgeDim]; split_ifs <;> omega)
        exact ⟨by rw [← hpow_f zero_lt_two d hd_pos, ← hpow_f hq N hN]; exact hmono h2d_le,
               by rw [← hpow_f hq N hN, ← hpow_f zero_lt_two (d + 1) (Nat.succ_pos d)]; exact hmono hqN_le⟩
      have hexp := Real.rpow_logb zero_lt_two (by norm_num) (by have := hedge_ge1 i j q hq; linarith)
      rw [hlog_eq, Real.rpow_mul zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) (by exact_mod_cast hq)] at hexp
      exact hexp.symm
  have h3 : ∀ Q : Matrix (Fin n) (Fin n) ℕ, IsDimMatrix Q →
      φ (MME.TensorQ.toQ (wt K Q)) = (∏ i, ∏ j, if i < j then (Q i j : ℝ) ^ specWeight φ i j else 1) ∧
      φ (MME.TensorQ.toQ (wt K Q)) = (2 : ℝ) ^ (∑ i, ∑ j, if i < j then logWeight Q i j * specWeight φ i j else 0) := by
    intro Q hQ
    have hprod : φ (MME.TensorQ.toQ (wt K Q)) = ∏ i, ∏ j, if i < j then (Q i j : ℝ) ^ specWeight φ i j else 1 := by
      rw [(GraphTensorCP_wt_tensorQ_mul (K := K) (n := n)).2 Q hQ, map_prod]
      refine Finset.prod_congr rfl fun i _ => (map_prod _ _ _).trans (Finset.prod_congr rfl fun j _ => ?_)
      split_ifs with hij; exact h2 i j hij (Q i j) (hQ.2.1 i j); exact map_one φ
    refine ⟨hprod, ?_⟩
    rw [hprod, Real.rpow_sum_of_pos zero_lt_two]
    refine Finset.prod_congr rfl fun i _ => by
      rw [Real.rpow_sum_of_pos zero_lt_two]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs with hij
      · dsimp [logWeight]; rw [Real.rpow_mul zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) (by exact_mod_cast hQ.2.1 i j)]
      · exact (Real.rpow_zero 2).symm
  have h4 : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (q : ℕ), 0 < q →
      φ (MME.TensorQ.toQ (wt K (graphDim G q))) = (q : ℝ) ^ (∑ i, ∑ j, if i < j ∧ G.Adj i j then specWeight φ i j else 0) := by
    intro G _ q hq
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hdim : IsDimMatrix (graphDim G q) := ⟨by ext i j; simp [graphDim, G.adj_comm],
      fun i j => by dsimp [graphDim]; split_ifs <;> omega, fun i => by simp [graphDim]⟩
    rw [(h3 (graphDim G q) hdim).1, Real.rpow_sum_of_pos hqR]
    refine Finset.prod_congr rfl fun i _ => by
      rw [Real.rpow_sum_of_pos hqR]; refine Finset.prod_congr rfl fun j _ => ?_
      dsimp [graphDim]; by_cases hij : i < j <;> by_cases hadj : G.Adj i j <;> simp [hij, hadj]
  refine ⟨h1, h2, h3, h4, ?_⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let Q : Matrix (Fin n) (Fin n) ℕ := fun a b => if (a = i₀ ∧ b ≠ i₀) ∨ (b = i₀ ∧ a ≠ i₀) then 2 else 1
  have hQ : IsDimMatrix Q := ⟨by ext a b; simp only [Q]; exact if_congr (by tauto) rfl rfl,
    fun a b => by dsimp [Q]; split_ifs <;> omega, fun a => by dsimp [Q]; split_ifs with h <;> simp_all⟩
  have hle2 : (2 : ℝ) ≤ φ (MME.TensorQ.toQ (wt K Q)) := by
    have hmono : φ ((2 : ℕ) : MME.TensorQ K n) ≤ φ (MME.TensorQ.toQ (wt K Q)) := φ.monotone' (restrict_diag2_star hn)
    rwa [map_natCast, Nat.cast_ofNat] at hmono
  have hval : φ (MME.TensorQ.toQ (wt K Q)) = (2 : ℝ) ^ (∑ j : Fin n, if i₀ < j then specWeight φ i₀ j else 0) := by
    rw [(h3 Q hQ).1, Real.rpow_sum_of_pos zero_lt_two, Finset.prod_eq_single i₀]
    · refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs with hij
      · have hQ2 : Q i₀ j = 2 := by dsimp [Q]; rw [if_pos (Or.inl ⟨rfl, hij.ne'⟩)]
        rw [hQ2, Nat.cast_ofNat]
      · exact (Real.rpow_zero 2).symm
    · intro i _ hi; refine Finset.prod_eq_one fun j _ => ?_
      split_ifs with hij
      · have hjne : j ≠ i₀ := fun h => by subst h; have : (i : ℕ) < 0 := hij; omega
        have hQ1 : Q i j = 1 := by dsimp [Q]; rw [if_neg]; tauto
        rw [hQ1, Nat.cast_one, Real.one_rpow]
      · rfl
    · intro h; exact absurd (Finset.mem_univ i₀) h
  rw [hval] at hle2; by_contra hlt; push Not at hlt
  have := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt; rw [Real.rpow_one] at this; linarith
