-- Prove2me | solution 1 for TestingEstimation.Dense.Main.procedure_of_queries
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:58:34.479312+00:00
-- url     : https://prove2.me/submissions/74093bcf-43fa-4561-a57a-72fbb6488a35

import Definitions.hex_0a.hex_66.Def_TestingEstimation_Dense_CSP

noncomputable section
open TestingEstimation.Dense
attribute [local instance] Classical.propDecidable

namespace G6

theorem card_edge (m : ℕ) : Fintype.card (Edge m) = m.choose 2 := by
  have h := Finset.card_powersetCard 2 (Finset.univ : Finset (Fin m))
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [← h, ← Finset.card_univ]
  refine Finset.card_bij (fun p _ => ({p.val.1, p.val.2} : Finset (Fin m))) ?_ ?_ ?_
  · intro p _
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt p.property)⟩
  · intro p _ p' _ h
    have hp := p.property
    have hp' := p'.property
    apply Subtype.ext
    have h1 : p.val.1 ∈ ({p'.val.1, p'.val.2} : Finset (Fin m)) := by
      rw [← h]; simp
    have h2 : p.val.2 ∈ ({p'.val.1, p'.val.2} : Finset (Fin m)) := by
      rw [← h]; simp
    have h3 : p'.val.1 ∈ ({p.val.1, p.val.2} : Finset (Fin m)) := by
      rw [h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
    have e1 : p.val.1 = p'.val.1 := by
      rcases h1 with h1 | h1
      · exact h1
      · rcases h3 with h3 | h3
        · exact h3.symm
        · exfalso
          rcases h2 with h2 | h2
          · rw [h2] at hp; rw [h1] at hp; exact lt_asymm hp hp'
          · rw [h1, h2] at hp; exact lt_irrefl _ hp
    have e2 : p.val.2 = p'.val.2 := by
      rcases h2 with h2 | h2
      · exfalso; rw [h2, ← e1] at hp; exact lt_irrefl _ hp
      · exact h2
    exact Prod.ext e1 e2
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hs.2
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨⟨(x, y), h⟩, Finset.mem_univ _, rfl⟩
    · exact ⟨⟨(y, x), h⟩, Finset.mem_univ _, Finset.pair_comm y x⟩

def treeOf {n : ℕ} {α : Type} (out : Graph n → α) : List (Edge n) → Graph n → QueryTree n α
  | [], g => .leaf (out g)
  | e :: L, g => .query e (fun b => treeOf out L (Function.update g e b))

theorem run_treeOf {n : ℕ} {α : Type} (out : Graph n → α) (G : Graph n) :
    ∀ (L : List (Edge n)) (g : Graph n),
      (treeOf out L g).run G = out (fun x => if x ∈ L then G x else g x)
  | [], g => by simp [treeOf, QueryTree.run]
  | e :: L, g => by
    simp only [treeOf, QueryTree.run]
    rw [run_treeOf out G L]
    congr 1
    funext x
    by_cases hxL : x ∈ L
    · simp [hxL]
    · by_cases hxe : x = e
      · subst hxe; simp [hxL]
      · simp [hxL, hxe]

theorem queries_treeOf {n : ℕ} {α : Type} (out : Graph n → α) (G : Graph n) :
    ∀ (L : List (Edge n)) (g : Graph n), (treeOf out L g).queries G = L.length
  | [], g => by simp [treeOf, QueryTree.queries]
  | e :: L, g => by
    simp only [treeOf, QueryTree.queries, List.length_cons]
    rw [queries_treeOf out G L]
    omega

theorem procedure_of_queries {n : ℕ} {α : Type} (R : Type) [Fintype R] [Nonempty R]
    (S : R → Finset (Edge n)) (out : R → Graph n → α)
    (hloc : ∀ r (G G' : Graph n), (∀ e ∈ S r, G e = G' e) → out r G = out r G') :
    ∃ A : Procedure n α,
      (∀ (G : Graph n) (event : α → Prop),
        probability A G event = mean (fun r => if event (out r G) then (1:ℝ) else 0)) ∧
      (∀ (G : Graph n) (i : Fin A.seeds), ∃ r, ((A.tree i).queries G : ℝ) ≤ (S r).card) := by
  let eqv : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm
  have hrun : ∀ (r : R) (G : Graph n),
      (treeOf (out r) (S r).toList (fun _ => false)).run G = out r G := by
    intro r G
    rw [run_treeOf]
    apply hloc
    intro e he
    simp [Finset.mem_toList.2 he]
  refine ⟨⟨Fintype.card R, Fintype.card_pos,
      fun i => treeOf (out (eqv i)) (S (eqv i)).toList (fun _ => false)⟩, ?_, ?_⟩
  · intro G event
    unfold probability mean
    simp only [hrun]
    congr 1
    · exact Equiv.sum_comp eqv (fun r => if event (out r G) then (1:ℝ) else 0)
    · simp
  · intro G i
    refine ⟨eqv i, ?_⟩
    simp only
    rw [queries_treeOf, Finset.length_toList]

theorem fiber_card {n m : ℕ} (U : {U : Finset (Fin n) // U.card = m}) :
    Fintype.card {v : Fin m ↪ Fin n // Finset.univ.map v = U.val} = m.factorial := by
  have e : {v : Fin m ↪ Fin n // Finset.univ.map v = U.val} ≃ (Fin m ↪ U.val) :=
    { toFun := fun v => ⟨fun i => ⟨v.val i, (Finset.ext_iff.1 v.property _).1 (by simp)⟩,
        fun i j h => v.val.injective (congrArg Subtype.val h)⟩
      invFun := fun w => ⟨w.trans (Function.Embedding.subtype _), by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_map, Finset.mem_univ, true_and] at hx
          obtain ⟨i, rfl⟩ := hx
          exact (w i).property
        · rw [Finset.card_map, U.property]; simp⟩
      left_inv := fun v => by ext; rfl
      right_inv := fun w => by ext; rfl }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq]
  simp [U.property, Nat.descFactorial_self]

theorem tuple_mean_eq_subset_mean {n m : ℕ} (hm : m ≤ n) (F : Finset (Fin n) → ℝ) :
    mean (fun v : Fin m ↪ Fin n => F (Finset.univ.map v)) =
      mean (fun U : {U : Finset (Fin n) // U.card = m} => F U.val) := by
  let g : (Fin m ↪ Fin n) → {U : Finset (Fin n) // U.card = m} :=
    fun v => ⟨Finset.univ.map v, by simp⟩
  have hsum : ∑ v : Fin m ↪ Fin n, F (Finset.univ.map v) =
      ∑ U : {U : Finset (Fin n) // U.card = m}, (m.factorial : ℝ) * F U.val := by
    rw [← Finset.sum_fiberwise Finset.univ g]
    refine Finset.sum_congr rfl (fun U _ => ?_)
    have h1 : ∀ v ∈ Finset.univ.filter (fun v => g v = U),
        F (Finset.univ.map v) = F U.val := by
      intro v hv
      simp only [Finset.mem_filter] at hv
      rw [← hv.2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have : (Finset.univ.filter (fun v => g v = U)).card = m.factorial := by
      rw [← fiber_card U, Fintype.card_subtype]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
      constructor
      · intro h; rw [← h]
      · intro h; exact Subtype.ext h
    rw [this]
  have hcardE : (Fintype.card (Fin m ↪ Fin n) : ℝ) =
      (m.factorial : ℝ) * (Fintype.card {U : Finset (Fin n) // U.card = m} : ℝ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_subtype, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_eq_factorial_mul_choose]
    have : (Finset.univ.filter (fun U : Finset (Fin n) => U.card = m)).card = n.choose m := by
      have h := Finset.card_powersetCard m (Finset.univ : Finset (Fin n))
      rw [Finset.card_univ, Fintype.card_fin] at h
      rw [← h]
      congr 1
      ext U
      simp [Finset.mem_powersetCard]
    rw [this]
    push_cast; ring
  unfold mean
  rw [hsum, hcardE, ← Finset.mul_sum]
  have hf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  rw [mul_div_mul_left _ _ hf]

theorem sum_pi_two {R : Type} [Fintype R] (T : ℕ) (i j : Fin T) (g h : R → ℝ) :
    ∑ ω : Fin T → R, g (ω i) * h (ω j) =
      ∏ k : Fin T, ∑ r : R, (if k = i then g r else 1) * (if k = j then h r else 1) := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_ite_eq']; simp
  · rw [Finset.prod_ite_eq']; simp

theorem sum_pi_offdiag {R : Type} [Fintype R] (T : ℕ) (i j : Fin T) (hij : i ≠ j)
    (g : R → ℝ) (hg : ∑ r, g r = 0) :
    ∑ ω : Fin T → R, g (ω i) * g (ω j) = 0 := by
  rw [sum_pi_two]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [hij, hg]

theorem sum_pi_diag {R : Type} [Fintype R] (T : ℕ) (i : Fin T) (g : R → ℝ) :
    ∑ ω : Fin T → R, g (ω i) * g (ω i) =
      (∑ r, g r * g r) * (Fintype.card R : ℝ) ^ (T - 1) := by
  rw [sum_pi_two, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [if_true]
  congr 1
  rw [Finset.prod_congr rfl (g := fun _ => (Fintype.card R : ℝ))]
  · rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  · intro k hk
    have : k ≠ i := Finset.ne_of_mem_erase hk
    simp [this]

theorem chebyshev_average {R : Type} [Fintype R] [Nonempty R] (T : ℕ) (hT : 0 < T)
    (Y : R → ℝ) (hY : ∀ r, 0 ≤ Y r ∧ Y r ≤ 1) (δ : ℝ) (hδ : 0 < δ) :
    mean (fun ω : Fin T → R =>
      if δ < |(∑ i, Y (ω i)) / T - mean Y| then (1:ℝ) else 0) ≤ 1 / (4 * T * δ^2) := by
  set μ := mean Y with hμ
  set c : ℝ := (Fintype.card R : ℝ) with hc
  have hcpos : 0 < c := by rw [hc]; exact_mod_cast Fintype.card_pos
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  let g : R → ℝ := fun r => Y r - μ
  have hg0 : ∑ r, g r = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hμ]; unfold mean; rw [← hc]; field_simp; ring
  have hV : ∑ r, g r * g r ≤ c / 4 := by
    have h1 : ∀ r, g r * g r ≤ Y r * (1 - 2 * μ) + μ ^ 2 := by
      intro r; simp only [g]; nlinarith [hY r]
    calc ∑ r, g r * g r ≤ ∑ r, (Y r * (1 - 2 * μ) + μ ^ 2) := Finset.sum_le_sum (fun r _ => h1 r)
      _ = c * μ * (1 - 2 * μ) + c * μ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← hc]
        have : ∑ r, Y r = c * μ := by rw [hμ]; unfold mean; rw [← hc]; field_simp
        rw [this]
      _ ≤ c / 4 := by nlinarith [sq_nonneg (μ - 1/2)]
  let D : (Fin T → R) → ℝ := fun ω => ∑ i, g (ω i)
  have hD : ∀ ω : Fin T → R, (∑ i, Y (ω i)) / T - μ = D ω / T := by
    intro ω; simp only [D, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hD2 : ∑ ω : Fin T → R, D ω ^ 2 = (T:ℝ) * (∑ r, g r * g r) * c ^ (T - 1) := by
    have : ∀ ω : Fin T → R, D ω ^ 2 = ∑ i, ∑ j, g (ω i) * g (ω j) := by
      intro ω; simp only [D]; rw [sq, Finset.sum_mul_sum]
    simp only [this]
    rw [Finset.sum_comm]
    have h2 : ∀ i : Fin T, ∑ ω : Fin T → R, ∑ j, g (ω i) * g (ω j) =
        (∑ r, g r * g r) * c ^ (T - 1) := by
      intro i
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sum_pi_diag]
      rw [Finset.sum_eq_zero (fun j hj => sum_pi_offdiag T i j (Ne.symm (Finset.ne_of_mem_erase hj)) g hg0)]
      ring
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hpt : ∀ ω : Fin T → R, (if δ < |(∑ i, Y (ω i)) / T - μ| then (1:ℝ) else 0) ≤
      D ω ^ 2 / (T^2 * δ^2) := by
    intro ω
    rw [hD]
    split_ifs with h
    · rw [le_div_iff₀ (by positivity)]
      have h' : δ * T < |D ω| := by
        rw [abs_div, abs_of_pos hTpos, lt_div_iff₀ hTpos] at h; exact h
      have : (δ * T) ^ 2 < |D ω| ^ 2 := by
        apply pow_lt_pow_left₀ h' (by positivity) (by norm_num)
      rw [sq_abs] at this; nlinarith
    · positivity
  calc mean (fun ω : Fin T → R => if δ < |(∑ i, Y (ω i)) / T - μ| then (1:ℝ) else 0)
      ≤ mean (fun ω : Fin T → R => D ω ^ 2 / (T^2 * δ^2)) := by
        unfold mean
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun ω _ => hpt ω)) (Nat.cast_nonneg _)
    _ = (T:ℝ) * (∑ r, g r * g r) * c ^ (T - 1) / (T^2 * δ^2) / c ^ T := by
        unfold mean
        rw [← Finset.sum_div, hD2]
        congr 1
        rw [Fintype.card_pi]; simp [hc]
    _ ≤ 1 / (4 * T * δ^2) := by
        have hcT : c ^ T = c * c ^ (T - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [hcT]
        have hp : 0 < c ^ (T - 1) := by positivity
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hV' : 0 ≤ ∑ r, g r * g r := Finset.sum_nonneg (fun r _ => mul_self_nonneg _)
        have key : (T:ℝ) * (∑ r, g r * g r) * c ^ (T - 1) * (4 * T * δ ^ 2) ≤
            (T:ℝ) * (c / 4) * c ^ (T - 1) * (4 * T * δ ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hp.le
          exact mul_le_mul_of_nonneg_left hV hTpos.le
        nlinarith [key]

end G6

theorem solution {n : ℕ} {α : Type} (R : Type) [Fintype R] [Nonempty R]
    (S : R → Finset (Edge n)) (out : R → Graph n → α)
    (hloc : ∀ r (G G' : Graph n), (∀ e ∈ S r, G e = G' e) → out r G = out r G') :
    ∃ A : Procedure n α,
      (∀ (G : Graph n) (event : α → Prop),
        probability A G event = mean (fun r => if event (out r G) then (1:ℝ) else 0)) ∧
      (∀ (G : Graph n) (i : Fin A.seeds), ∃ r, ((A.tree i).queries G : ℝ) ≤ (S r).card) := by
  apply G6.procedure_of_queries <;> assumption
