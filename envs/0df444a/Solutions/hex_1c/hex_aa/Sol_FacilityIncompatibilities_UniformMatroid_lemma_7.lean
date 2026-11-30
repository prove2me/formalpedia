-- Prove2me | solution 1 for FacilityIncompatibilities.UniformMatroid.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:00:50.48661+00:00
-- url     : https://prove2.me/submissions/d1bc6c8e-d847-47ea-8e83-c67462f76658

import Mathlib
import Definitions.hex_30.hex_6c.Def_FacilityIncompatibilities_UniformMatroid_Model
import Theorems.hex_0c.hex_d1.Thm_FacilityIncompatibilities_UniformMatroid_LS_eval_spec
set_option autoImplicit false

open FacilityIncompatibilities.UniformMatroid FacilityIncompatibilities.UniformMatroid.LS

namespace FacilityIncompatibilities.UniformMatroid.MS3L7

theorem getD_map_range {β : Type*} (L : ℕ) (g : ℕ → β) (d : β) (t : ℕ) (ht : t < L) :
    ((List.range L).map g).getD t d = g t := by
  simp [ht]

theorem flatMap_range_eq {β : Type*} (n k : ℕ) (f : ℕ → ℕ → β) :
    ((List.range n).flatMap fun a => (List.range k).map (f a)) =
      (List.range (n * k)).map (fun t => f (t / k) (t % k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    have hk : 0 < k := by omega
    simp only [Function.comp]
    rw [Nat.add_comm (n * k) t, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt ht, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]

theorem flatMap_range_getD {β : Type*} (n k : ℕ) (f : ℕ → ℕ → β) (d : β) (a b : ℕ)
    (ha : a < n) (hb : b < k) :
    ((List.range n).flatMap fun a => (List.range k).map (f a)).getD (a * k + b) d = f a b := by
  rw [flatMap_range_eq]
  have hk : 0 < k := by omega
  have hlt : a * k + b < n * k := by nlinarith
  rw [getD_map_range _ _ _ _ hlt]
  rw [Nat.add_comm (a * k) b, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hb, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem flatMap_range_length {β : Type*} (n k : ℕ) (f : ℕ → ℕ → β) :
    ((List.range n).flatMap fun a => (List.range k).map (f a)).length = n * k := by
  rw [flatMap_range_eq]; simp

theorem np_le (pr : Par) (u : ℕ) (X : List Bool) (sig p : List ℕ) (ans : List Bool) (j : ℕ) :
    (newPrices pr u X sig p ans).getD j 0 ≤ p.getD j 0 + big pr := by
  unfold newPrices
  simp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hj : j < pr.n
  · rw [List.getElem?_range hj]
    simp only [Option.map_some, Option.getD_some]
    split_ifs
    · exact Nat.add_le_add_left (min_le_right _ _) _
    · omega
  · rw [List.getElem?_eq_none (by simpa using hj)]
    simp

theorem prices_le {n : ℕ} (M : Matroid (Fin n)) (pr : Par) (X : List Bool) (j : ℕ) :
    (evalCand M pr X).2.getD j 0 ≤ pr.n * big pr := by
  unfold evalCand
  have key : ∀ (l : List ℕ) (sp : List ℕ × List ℕ) (c : ℕ), (∀ j, sp.2.getD j 0 ≤ c) →
      ∀ j, (l.foldl (evalStep M pr X) sp).2.getD j 0 ≤ c + l.length * big pr := by
    intro l
    induction l with
    | nil => intro sp c h j; simpa using h j
    | cons u l ih =>
      intro sp c h j
      rw [List.foldl_cons]
      have h' : ∀ j, (evalStep M pr X sp u).2.getD j 0 ≤ c + big pr := by
        intro j
        unfold evalStep
        exact (np_le _ _ _ _ _ _ j).trans (Nat.add_le_add_right (h j) _)
      have := ih _ _ h' j
      simp only [List.length_cons] at *
      nlinarith
  have := key (List.range pr.n) (List.replicate pr.n (pr.m + 1), List.replicate pr.n 0) 0
    (by intro j; simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> simp) j
  simpa using this

/-- Integer strong duality on `Fin` types, from the evaluation algorithm. -/
theorem int_dual (n m : ℕ) (M : Matroid (Fin n)) (hM : M.E = Set.univ) (D : Fin n → Fin m → ℕ)
    (Dmax : ℕ) (hD : ∀ j i, D j i ≤ Dmax) (Xs : Finset (Fin m)) (τ : Fin n → Fin m)
    (hτ : ∀ j, τ j ∈ Xs) (hτi : ∀ i, M.Indep (τ ⁻¹' {i})) :
    ∃ (σ : Fin n → Fin m) (p : Fin n → ℝ), (∀ j, σ j ∈ Xs) ∧ (∀ i, M.Indep (σ ⁻¹' {i})) ∧
      (∀ j, 0 ≤ p j ∧ p j ≤ n * (n * m * Dmax + 1)) ∧
      ∑ j, (D j (σ j) : ℝ) ≤ ∑ j, p j - ∑ i ∈ Xs, matroidMaxWeight M (fun j => p j - D j i) := by
  classical
  set Df : ℕ → ℕ → ℕ := fun j i => if h : j < n ∧ i < m then D ⟨j, h.1⟩ ⟨i, h.2⟩ else 0 with hDf
  set distL : List ℕ := (List.range n).flatMap fun j => (List.range m).map (Df j) with hdistL
  set pr : Par := (n, m, distL, 0, 0, 0, 0) with hpr
  set Xl : List Bool := (List.range m).map fun i => decide (∃ h : i < m, (⟨i, h⟩ : Fin m) ∈ Xs)
    with hXl
  have hprn : pr.n = n := rfl
  have hprm : pr.m = m := rfl
  have hlen : pr.dist.length = n * pr.m := flatMap_range_length _ _ _
  have hXlen : Xl.length = pr.m := by simp [hXl, hprm]
  have hdget : ∀ (j : Fin n) (i : Fin m), dget pr j i = D j i := by
    intro j i
    unfold dget
    rw [if_pos (show (i : ℕ) < pr.m from i.2)]
    change distL.getD (j * m + i) 0 = D j i
    rw [hdistL, flatMap_range_getD _ _ _ _ _ _ j.2 i.2]
    simp [hDf, j.2, i.2]
  have hXget : ∀ i : Fin m, Xl.getD i false = true ↔ i ∈ Xs := by
    intro i
    rw [hXl, getD_map_range _ _ _ _ i.2]
    simp
  obtain ⟨_, _, hiff, hfeas⟩ := eval_spec M hM pr hprn hlen Xl hXlen
  have hf : feasSig pr (evalCand M pr Xl).1 = true :=
    hiff.2 ⟨τ, fun j => (hXget (τ j)).2 (hτ j), hτi⟩
  obtain ⟨h1, h2, _, h4⟩ := hfeas hf
  set sig := (evalCand M pr Xl).1
  set pl := (evalCand M pr Xl).2
  let σ : Fin n → Fin m := fun j => ⟨sat pr.m sig j, (h1 j).1⟩
  refine ⟨σ, fun j => (pl.getD j 0 : ℝ), fun j => (hXget (σ j)).1 (h1 j).2, ?_, ?_, ?_⟩
  · intro i
    have := h2 i
    convert this using 1
    ext j; simp [σ, Fin.ext_iff]
  · intro j
    refine ⟨by positivity, ?_⟩
    have hb := prices_le M pr Xl j
    have hsum : distL.sum ≤ n * m * Dmax := by
      have := List.sum_le_card_nsmul distL Dmax (by
        intro x hx
        rw [hdistL, List.mem_flatMap] at hx
        obtain ⟨a, _, hx⟩ := hx
        rw [List.mem_map] at hx
        obtain ⟨b, _, rfl⟩ := hx
        simp only [hDf]; split_ifs
        · exact hD _ _
        · exact Nat.zero_le _)
      rw [smul_eq_mul, flatMap_range_length] at this
      exact this
    have : pl.getD j 0 ≤ n * (n * m * Dmax + 1) := by
      refine hb.trans ?_
      rw [hprn]
      unfold big
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hsum 1)
    show ((pl.getD j 0 : ℕ) : ℝ) ≤ _
    exact_mod_cast this
  · have e1 : ∀ j : Fin n, (dget pr j (sat pr.m sig j) : ℝ) = D j (σ j) := by
      intro j; rw [← hdget j (σ j)]
    have e2 : (∑ i : Fin pr.m, if Xl.getD i false = true then
          matroidMaxWeight M (fun j => (pl.getD j 0 : ℝ) - (dget pr j i : ℝ)) else 0) =
        ∑ i ∈ Xs, matroidMaxWeight M (fun j => (pl.getD j 0 : ℝ) - D j i) := by
      change (∑ i : Fin m, if Xl.getD i false = true then
          matroidMaxWeight M (fun j => (pl.getD j 0 : ℝ) - (dget pr j i : ℝ)) else 0) = _
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext i; rw [Finset.mem_filter, ← hXget i]; simp
      · intro i _
        congr 1; funext j; rw [hdget]
    have := h4
    simp only [e1] at this
    rw [e2] at this
    exact this

section General

variable {C : Type*} [Fintype C]

theorem mw_ge (M : Matroid C) (z : C → ℝ) (T : Finset C) (hT : M.Indep (T : Set C)) :
    ∑ j ∈ T, z j ≤ matroidMaxWeight M z := by
  unfold matroidMaxWeight
  exact le_ciSup (f := fun T : {T : Finset C // M.Indep (T : Set C)} => ∑ j ∈ T.1, z j)
    (Set.finite_range _).bddAbove ⟨T, hT⟩

theorem mw_le (M : Matroid C) (z : C → ℝ) (c : ℝ)
    (h : ∀ T : Finset C, M.Indep (T : Set C) → ∑ j ∈ T, z j ≤ c) : matroidMaxWeight M z ≤ c := by
  unfold matroidMaxWeight
  have : Nonempty {T : Finset C // M.Indep (T : Set C)} := ⟨⟨∅, by simp⟩⟩
  exact ciSup_le fun T => h T.1 T.2

theorem mw_mono (M : Matroid C) (z z' : C → ℝ) (h : ∀ j, z j ≤ z' j) :
    matroidMaxWeight M z ≤ matroidMaxWeight M z' :=
  mw_le M z _ fun T hT => (Finset.sum_le_sum fun j _ => h j).trans (mw_ge M z' T hT)

theorem mw_scale (M : Matroid C) (z : C → ℝ) (k : ℝ) (hk : 0 < k) :
    matroidMaxWeight M (fun j => z j / k) = matroidMaxWeight M z / k := by
  apply le_antisymm
  · apply mw_le; intro T hT
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (mw_ge M z T hT) hk.le
  · rw [div_le_iff₀ hk]
    apply mw_le; intro T hT
    have := mw_ge M (fun j => z j / k) T hT
    rw [← Finset.sum_div, div_le_iff₀ hk] at this
    exact this

theorem mw_shift (M : Matroid C) (z : C → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    matroidMaxWeight M (fun j => z j + c) ≤ matroidMaxWeight M z + Fintype.card C * c := by
  apply mw_le; intro T hT
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have h1 := mw_ge M z T hT
  have h2 : (T.card : ℝ) ≤ Fintype.card C := by exact_mod_cast Finset.card_le_univ T
  nlinarith

theorem mw_lip (M : Matroid C) (z z' : C → ℝ) :
    matroidMaxWeight M z ≤ matroidMaxWeight M z' + ∑ j, |z j - z' j| := by
  apply mw_le; intro T hT
  have h1 := mw_ge M z' T hT
  have h2 : ∑ j ∈ T, (z j - z' j) ≤ ∑ j, |z j - z' j| :=
    (Finset.sum_le_sum fun j _ => le_abs_self _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => abs_nonneg _)
  have : ∑ j ∈ T, z j = ∑ j ∈ T, z' j + ∑ j ∈ T, (z j - z' j) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  linarith

theorem mw_map {β : Type*} [Fintype β] (M : Matroid C) (e : C ≃ β) (z : β → ℝ) :
    matroidMaxWeight (M.mapEquiv e) z = matroidMaxWeight M (fun j => z (e j)) := by
  classical
  apply le_antisymm
  · apply mw_le; intro T hT
    have hT' : M.Indep ((T.map e.symm.toEmbedding : Finset C) : Set C) := by
      rw [Matroid.mapEquiv_indep_iff] at hT; simpa [Finset.coe_map] using hT
    have := mw_ge M (fun j => z (e j)) _ hT'
    simpa [Finset.sum_map] using this
  · apply mw_le; intro T hT
    have hT' : (M.mapEquiv e).Indep ((T.map e.toEmbedding : Finset β) : Set β) := by
      rw [Matroid.mapEquiv_indep_iff]; simpa [Finset.coe_map, Set.image_image] using hT
    have := mw_ge (M.mapEquiv e) z _ hT'
    simpa [Finset.sum_map] using this

theorem gen_dual {F : Type*} [Fintype F] [DecidableEq F] (M : Matroid C) (hM : M.E = Set.univ)
    (D : C → F → ℕ) (Dmax : ℕ) (hD : ∀ j i, D j i ≤ Dmax) (X : Finset F) (τ : C → F)
    (hτ : ∀ j, τ j ∈ X) (hτi : ∀ i ∈ X, M.Indep (τ ⁻¹' {i})) :
    ∃ (σ : C → F) (p : C → ℝ), (∀ j, σ j ∈ X) ∧ (∀ i ∈ X, M.Indep (σ ⁻¹' {i})) ∧
      (∀ j, 0 ≤ p j ∧ p j ≤ Fintype.card C * (Fintype.card C * Fintype.card F * Dmax + 1)) ∧
      ∑ j, (D j (σ j) : ℝ) ≤ ∑ j, p j - ∑ i ∈ X, matroidMaxWeight M (fun j => p j - D j i) := by
  classical
  set eC := Fintype.equivFin C
  set eF := Fintype.equivFin F
  have hM' : (M.mapEquiv eC).E = Set.univ := by simp [hM]
  obtain ⟨σ', p', h1, h2, h3, h4⟩ := int_dual _ _ (M.mapEquiv eC) hM'
    (fun j i => D (eC.symm j) (eF.symm i)) Dmax (fun j i => hD _ _) (X.map eF.toEmbedding)
    (fun j => eF (τ (eC.symm j))) (fun j => by simp [hτ]) (by
      intro i
      rw [Matroid.mapEquiv_indep_iff]
      have : eC.symm '' ((fun j => eF (τ (eC.symm j))) ⁻¹' {i}) = τ ⁻¹' {eF.symm i} := by
        ext x
        simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · rintro ⟨y, hy, rfl⟩; rw [← hy]; simp
        · intro hx; exact ⟨eC x, by simp [hx], by simp⟩
      rw [this]
      by_cases hi : eF.symm i ∈ X
      · exact hτi _ hi
      · have : τ ⁻¹' {eF.symm i} = ∅ := by
          ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false]
          intro h; exact hi (h ▸ hτ x)
        rw [this]; exact M.empty_indep)
  refine ⟨fun j => eF.symm (σ' (eC j)), fun j => p' (eC j), ?_, ?_, ?_, ?_⟩
  · intro j
    have := h1 (eC j)
    rw [Finset.mem_map] at this
    obtain ⟨a, ha, he⟩ := this
    show eF.symm (σ' (eC j)) ∈ X
    rw [← he]; simpa using ha
  · intro i _
    have := h2 (eF i)
    rw [Matroid.mapEquiv_indep_iff] at this
    convert this using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · intro hx; refine ⟨eC x, ?_, by simp⟩; rw [← hx]; simp
    · rintro ⟨y, hy, rfl⟩; simp [hy]
  · intro j
    have := h3 (eC j)
    simpa using this
  · have eA : ∑ j, (D j (eF.symm (σ' (eC j))) : ℝ) =
        ∑ j', (D (eC.symm j') (eF.symm (σ' j')) : ℝ) := by
      rw [← Equiv.sum_comp eC]; simp
    have eB : ∑ j, p' (eC j) = ∑ j', p' j' := Equiv.sum_comp eC p'
    have eCC : ∑ i ∈ X, matroidMaxWeight M (fun j => p' (eC j) - D j i) =
        ∑ i' ∈ X.map eF.toEmbedding, matroidMaxWeight (M.mapEquiv eC)
          (fun j => p' j - D (eC.symm j) (eF.symm i')) := by
      rw [Finset.sum_map]; apply Finset.sum_congr rfl; intro i _; rw [mw_map]; simp
    rw [eA, eB, eCC]; exact h4

end General

section Inst

theorem dist_nonneg' {C F : Type*} (I : Instance C F) (hI : I.Valid) (j : C) (i : F) :
    0 ≤ I.dist j i := by
  have h := hI.d_triangle (Sum.inl j) (Sum.inr i) (Sum.inl j)
  rw [hI.d_self, hI.d_comm (Sum.inr i) (Sum.inl j)] at h
  unfold Instance.dist; linarith

theorem exists_opt' {C F : Type*} [Fintype C] [Fintype F] (I : Instance C F) {X : Finset F}
    (hX : I.IsFeasible X) : ∃ σ, I.IsOptAssignment X σ := by
  classical
  obtain ⟨σ0, h0⟩ := hX
  have : Nonempty {σ : C → F // I.IsFeasibleAssignment X σ} := ⟨⟨σ0, h0⟩⟩
  obtain ⟨⟨σ, hσ⟩, hmin⟩ := Finite.exists_min (fun s : {σ : C → F // I.IsFeasibleAssignment X σ} =>
    I.connCost s.1)
  exact ⟨σ, hσ, fun σ' h' => hmin ⟨σ', h'⟩⟩

theorem Ar_eq' {C F : Type*} [Fintype C] (I : Instance C F) (hI : I.Valid) {X : Finset F}
    {σ : C → F} (h : I.IsOptAssignment X σ) : (I.A X).toReal = I.connCost σ := by
  have hA : I.A X = ENNReal.ofReal (I.connCost σ) := by
    apply le_antisymm
    · exact iInf₂_le σ h.1
    · exact le_iInf₂ fun σ' h' => ENNReal.ofReal_le_ofReal (h.2 σ' h')
  rw [hA, ENNReal.toReal_ofReal (show 0 ≤ I.connCost σ from
    Finset.sum_nonneg fun j _ => dist_nonneg' I hI j (σ j))]

theorem weak_dual' {C F : Type*} [Fintype C] (I : Instance C F) {X : Finset F} {σ : C → F}
    (h : I.IsFeasibleAssignment X σ) (p : C → ℝ) :
    ∑ j, p j - ∑ i ∈ X, matroidMaxWeight I.M (fun j => p j - I.dist j i) ≤ I.connCost σ := by
  classical
  unfold Instance.connCost
  have hfib : ∀ i ∈ X, ∑ j ∈ Finset.univ.filter (fun j => σ j = i), (p j - I.dist j i) ≤
      matroidMaxWeight I.M (fun j => p j - I.dist j i) := by
    intro i hi
    apply mw_ge
    have : ((Finset.univ.filter (fun j => σ j = i) : Finset C) : Set C) = σ ⁻¹' {i} := by
      ext j; simp
    rw [this]; exact h.2 i hi
  have hsum : ∑ i ∈ X, ∑ j ∈ Finset.univ.filter (fun j => σ j = i), (p j - I.dist j i) =
      ∑ j, (p j - I.dist j (σ j)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := X) (g := σ)
      (fun j _ => h.1 j)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    rw [(Finset.mem_filter.1 hj).2]
  have := Finset.sum_le_sum hfib
  rw [hsum, Finset.sum_sub_distrib] at this
  linarith

theorem approx {C F : Type*} [Fintype C] [Fintype F] [DecidableEq F] (I : Instance C F)
    (hI : I.Valid) (X : Finset F) (σo : C → F) (hσo : I.IsOptAssignment X σo) (k : ℕ)
    (hk : 1 ≤ k) :
    ∃ q : C → ℝ, (∀ j, 0 ≤ q j ∧ q j ≤ (Fintype.card C : ℝ) *
        (Fintype.card C * Fintype.card F * (∑ j, ∑ i, I.dist j i) + 1)) ∧
      I.connCost σo - Fintype.card C / (k : ℝ) ≤
        ∑ j, q j - ∑ i ∈ X, matroidMaxWeight I.M (fun j => q j - I.dist j i) := by
  set K : ℝ := (k : ℝ) with hKdef
  have hK : (1 : ℝ) ≤ K := by rw [hKdef]; exact_mod_cast hk
  have hK0 : (0 : ℝ) < K := by linarith
  have hdn := dist_nonneg' I hI
  set S := ∑ j, ∑ i, I.dist j i with hS
  have hdS : ∀ j i, I.dist j i ≤ S := fun j i =>
    (Finset.single_le_sum (f := fun i => I.dist j i) (fun i _ => hdn j i)
      (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun j => ∑ i, I.dist j i)
        (fun j _ => Finset.sum_nonneg fun i _ => hdn j i) (Finset.mem_univ j))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => hdn j i
  set D : C → F → ℕ := fun j i => ⌊K * I.dist j i⌋₊ with hDdef
  have hD : ∀ j i, D j i ≤ ⌊K * S⌋₊ := fun j i =>
    Nat.floor_le_floor (mul_le_mul_of_nonneg_left (hdS j i) hK0.le)
  have hD1 : ∀ j i, (D j i : ℝ) ≤ K * I.dist j i := fun j i =>
    Nat.floor_le (mul_nonneg hK0.le (hdn j i))
  have hD2 : ∀ j i, K * I.dist j i < D j i + 1 := fun j i => Nat.lt_floor_add_one _
  obtain ⟨σ, p', hσ1, hσ2, hp, hineq⟩ :=
    gen_dual I.M hI.ground D _ hD X σo hσo.1.1 hσo.1.2
  refine ⟨fun j => p' j / K, ?_, ?_⟩
  · intro j
    refine ⟨div_nonneg (hp j).1 hK0.le, ?_⟩
    rw [div_le_iff₀ hK0]
    have h1 := (hp j).2
    have h2 : (⌊K * S⌋₊ : ℝ) ≤ K * S := Nat.floor_le (mul_nonneg hK0.le hS0)
    have hc : (0 : ℝ) ≤ Fintype.card C := Nat.cast_nonneg _
    have hf : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
    calc p' j ≤ _ := h1
      _ ≤ (Fintype.card C : ℝ) * (Fintype.card C * Fintype.card F * (K * S) + K) := by gcongr
      _ = _ := by ring
  · have hσfeas : I.IsFeasibleAssignment X σ := ⟨hσ1, hσ2⟩
    have hopt := hσo.2 σ hσfeas
    have hmw : ∀ i ∈ X, matroidMaxWeight I.M (fun j => p' j / K - I.dist j i) ≤
        matroidMaxWeight I.M (fun j => p' j - D j i) / K := by
      intro i _
      rw [← mw_scale _ _ _ hK0]
      apply mw_mono; intro j
      rw [sub_div]
      have : (D j i : ℝ) / K ≤ I.dist j i := by
        rw [div_le_iff₀ hK0]; have := hD1 j i; linarith
      linarith
    have hsumq : ∑ j, p' j / K = (∑ j, p' j) / K := (Finset.sum_div _ _ _).symm
    have hX : ∑ i ∈ X, matroidMaxWeight I.M (fun j => p' j / K - I.dist j i) ≤
        (∑ i ∈ X, matroidMaxWeight I.M (fun j => p' j - D j i)) / K := by
      rw [Finset.sum_div]; exact Finset.sum_le_sum hmw
    have hDs : I.connCost σ - Fintype.card C / K ≤ (∑ j, (D j (σ j) : ℝ)) / K := by
      unfold Instance.connCost
      rw [le_div_iff₀ hK0, sub_mul, div_mul_cancel₀ _ hK0.ne', Finset.sum_mul]
      have : ∑ j, I.dist j (σ j) * K ≤ ∑ j, ((D j (σ j) : ℝ) + 1) :=
        Finset.sum_le_sum fun j _ => by have := hD2 j (σ j); linarith
      rw [Finset.sum_add_distrib] at this
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
      linarith
    have h4 : (∑ j, (D j (σ j) : ℝ)) / K ≤
        (∑ j, p' j - ∑ i ∈ X, matroidMaxWeight I.M (fun j => p' j - D j i)) / K :=
      div_le_div_of_nonneg_right hineq hK0.le
    rw [sub_div] at h4
    show _ ≤ ∑ j, p' j / K - _
    rw [hsumq]; linarith

theorem mw_cont {C : Type*} [Fintype C] (M : Matroid C) (c : C → ℝ) :
    Continuous (fun p : C → ℝ => matroidMaxWeight M (fun j => p j - c j)) := by
  have : LipschitzWith (Fintype.card C : NNReal)
      (fun p : C → ℝ => matroidMaxWeight M (fun j => p j - c j)) := by
    apply LipschitzWith.of_dist_le_mul
    intro p p'
    rw [Real.dist_eq, NNReal.coe_natCast]
    have hs : ∑ j, |(p j - c j) - (p' j - c j)| ≤ Fintype.card C * dist p p' := by
      have : ∀ j, |(p j - c j) - (p' j - c j)| ≤ dist p p' := fun j => by
        rw [sub_sub_sub_cancel_right, ← Real.dist_eq]; exact dist_le_pi_dist p p' j
      calc _ ≤ ∑ j : C, dist p p' := Finset.sum_le_sum fun j _ => this j
        _ = _ := by simp
    have h1 := mw_lip M (fun j => p j - c j) (fun j => p' j - c j)
    have h2 := mw_lip M (fun j => p' j - c j) (fun j => p j - c j)
    have e : ∑ j, |(p' j - c j) - (p j - c j)| = ∑ j, |(p j - c j) - (p' j - c j)| :=
      Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
    rw [abs_le]; constructor <;> linarith
  exact this.continuous

theorem lemma7_main {C F : Type*} [Fintype C] [Fintype F] (I : Instance C F) (hI : I.Valid)
    (X : Finset F) (hX : I.IsFeasible X) :
    IsGreatest
      (Set.range fun p : C → ℝ =>
        ∑ j, p j - ∑ i ∈ X, matroidMaxWeight I.M (fun j => p j - I.dist j i))
      (I.A X).toReal := by
  classical
  obtain ⟨σo, hσo⟩ := exists_opt' I hX
  rw [Ar_eq' I hI hσo]
  set L := fun p : C → ℝ =>
    ∑ j, p j - ∑ i ∈ X, matroidMaxWeight I.M (fun j => p j - I.dist j i) with hL
  have hweak : ∀ p, L p ≤ I.connCost σo := fun p => weak_dual' I hσo.1 p
  have hcont : Continuous L :=
    (continuous_finsetSum _ fun j _ => continuous_apply j).sub
      (continuous_finsetSum _ fun i _ => mw_cont I.M (fun j => I.dist j i))
  set B : ℝ := (Fintype.card C : ℝ) *
    (Fintype.card C * Fintype.card F * (∑ j, ∑ i, I.dist j i) + 1) with hBdef
  have hB : 0 ≤ B := by
    have := fun j i => dist_nonneg' I hI j i
    have : 0 ≤ ∑ j, ∑ i, I.dist j i := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
      dist_nonneg' I hI j i
    positivity
  have hcpt : IsCompact (Set.Icc (0 : C → ℝ) (fun _ => B)) := isCompact_Icc
  have hne : (Set.Icc (0 : C → ℝ) (fun _ => B)).Nonempty := Set.nonempty_Icc.2 (fun _ => hB)
  obtain ⟨p0, _, hmax⟩ := hcpt.exists_isMaxOn hne hcont.continuousOn
  have hge : ∀ k : ℕ, 1 ≤ k → I.connCost σo - Fintype.card C / (k : ℝ) ≤ L p0 := by
    intro k hk
    obtain ⟨q, hq, hLq⟩ := approx I hI X σo hσo k hk
    have hqmem : q ∈ Set.Icc (0 : C → ℝ) (fun _ => B) :=
      ⟨fun j => (hq j).1, fun j => (hq j).2⟩
    exact hLq.trans (hmax hqmem)
  have hAL : I.connCost σo ≤ L p0 := by
    by_contra hcon
    push Not at hcon
    have hε : 0 < I.connCost σo - L p0 := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((Fintype.card C : ℝ) / (I.connCost σo - L p0))
    have hk0 : (0 : ℝ) < k :=
      lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hε.le) hk
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hk0; simp at hk0
      · exact h
    have h1 := hge k hk1
    have h2 : (Fintype.card C : ℝ) / k < I.connCost σo - L p0 := by
      rw [div_lt_iff₀ hk0]; rw [div_lt_iff₀ hε] at hk; linarith
    linarith
  refine ⟨⟨p0, le_antisymm (hweak p0) hAL⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact hweak p

end Inst

end FacilityIncompatibilities.UniformMatroid.MS3L7

open scoped ENNReal
open FacilityIncompatibilities.UniformMatroid

theorem solution {C F : Type*} [Fintype C] [Fintype F] (I : Instance C F) (hI : I.Valid)
    (X : Finset F) (hX : I.IsFeasible X) :
    IsGreatest
      (Set.range fun p : C → ℝ =>
        ∑ j, p j - ∑ i ∈ X, matroidMaxWeight I.M (fun j => p j - I.dist j i))
      (I.A X).toReal :=
  FacilityIncompatibilities.UniformMatroid.MS3L7.lemma7_main I hI X hX
