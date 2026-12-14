-- Prove2me | solution 1 for EPRPhase.claim_7_lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:48:42.136914+00:00
-- url     : https://prove2.me/submissions/7410319e-318d-44db-89e1-a885f3aa4a3c

import Mathlib
import Definitions.hex_cd.hex_da.Def_EPRPhase_TokenGraph

open Matrix

open EPRPhase

namespace P2M_254e6fa8

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma eigDesc_zero_eq (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (h : 0 < Fintype.card ι) :
    eigDesc A 0 = hA.eigenvalues₀ ⟨0, h⟩ := by
  unfold eigDesc
  have h1 := hA.sort_roots_charpoly_eq_eigenvalues₀
  have hre : A.charpoly.roots.map (RCLike.re : ℝ → ℝ) = A.charpoly.roots := by
    conv_rhs => rw [← Multiset.map_id A.charpoly.roots]
    rfl
  rw [hre] at h1
  have h2 : (A.charpoly.roots.sort (· ≥ ·)).getD 0 0 = (List.ofFn hA.eigenvalues₀).getD 0 0 := by
    rw [← h1]
  rw [h2]
  simp [List.getD_eq_getElem?_getD, h]

lemma eig_le_eigDesc (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (i : ι) :
    hA.eigenvalues i ≤ eigDesc A 0 := by
  have h : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [eigDesc_zero_eq A hA h]
  unfold Matrix.IsHermitian.eigenvalues
  apply hA.eigenvalues₀_antitone
  exact Nat.zero_le _

lemma exists_eig_eq_eigDesc (A : Matrix ι ι ℝ) (hA : A.IsHermitian) [Nonempty ι] :
    ∃ i, hA.eigenvalues i = eigDesc A 0 := by
  have h : 0 < Fintype.card ι := Fintype.card_pos
  refine ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)) ⟨0, h⟩, ?_⟩
  rw [eigDesc_zero_eq A hA h]
  unfold Matrix.IsHermitian.eigenvalues
  simp

lemma psd_sub (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (c : ℝ)
    (hc : ∀ i, hA.eigenvalues i ≤ c) : (c • (1 : Matrix ι ι ℝ) - A).PosSemidef := by
  have h1 : c • (1 : Matrix ι ι ℝ) - A = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (diagonal (fun i => c - hA.eigenvalues i)) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_one (Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary), ← map_smul, ← map_sub]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [h1, Unitary.conjStarAlgAut_apply]
  have hd : (diagonal (fun i => c - hA.eigenvalues i)).PosSemidef :=
    PosSemidef.diagonal (fun i => by simpa using hc i)
  have := hd.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  simpa [Matrix.star_eq_conjTranspose] using this

lemma quad_form (A : Matrix ι ι ℝ) (c : ℝ) (v : ι → ℝ) :
    star v ⬝ᵥ ((c • (1 : Matrix ι ι ℝ) - A) *ᵥ v) = c * (v ⬝ᵥ v) - v ⬝ᵥ (A *ᵥ v) := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, star_trivial, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]

/-- For a symmetric entrywise-nonnegative matrix, the entrywise absolute value of a top
eigenvector is again a top eigenvector. -/
lemma abs_eigvec (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (hnn : ∀ i j, 0 ≤ A i j)
    (x : ι → ℝ) (hx : A *ᵥ x = eigDesc A 0 • x) :
    A *ᵥ (fun i => |x i|) = eigDesc A 0 • (fun i => |x i|) := by
  set c := eigDesc A 0
  have hB := psd_sub A hA c (eig_le_eigDesc A hA)
  set y : ι → ℝ := fun i => |x i|
  have hyy : y ⬝ᵥ y = x ⬝ᵥ x := by
    simp only [dotProduct, y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sq, ← sq, sq_abs]
  have hle : x ⬝ᵥ (A *ᵥ x) ≤ y ⬝ᵥ (A *ᵥ y) := by
    simp only [dotProduct, mulVec, y, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    calc x i * (A i j * x j) ≤ |x i * (A i j * x j)| := le_abs_self _
      _ = |x i| * (A i j * |x j|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hnn i j)]
  have hx0 : star x ⬝ᵥ ((c • (1 : Matrix ι ι ℝ) - A) *ᵥ x) = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hx, sub_self, dotProduct_zero]
  have hy0 : star y ⬝ᵥ ((c • (1 : Matrix ι ι ℝ) - A) *ᵥ y) = 0 := by
    apply le_antisymm
    · rw [quad_form, hyy]
      rw [quad_form] at hx0
      linarith
    · exact hB.dotProduct_mulVec_nonneg y
  have h3 := (hB.dotProduct_mulVec_zero_iff y).mp hy0
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h3
  exact h3.symm

end Spectral

/-! ## Token graph combinatorics -/

/-- Adjacency in the token graph: move one token along an edge of `G`. -/
lemma tokenGraph_adj_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (v w : KSet V k) :
    (tokenGraph G k).Adj v w ↔
      ∃ a ∈ v.1, ∃ b, b ∉ v.1 ∧ G.Adj a b ∧ w.1 = insert b (v.1.erase a) := by
  unfold tokenGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h⟩
    have h' : ∃ a b, symmDiff v.1 w.1 = {a, b} ∧ a ∈ v.1 ∧ b ∈ w.1 ∧ G.Adj a b := by
      rcases h with h | ⟨a, b, hab, ha, hb, hadj⟩
      · exact h
      · exact ⟨b, a, by rw [symmDiff_comm, hab, Finset.pair_comm], hb, ha, hadj.symm⟩
    obtain ⟨a, b, hab, ha, hb, hadj⟩ := h'
    have hmem : ∀ x, x ∈ symmDiff v.1 w.1 ↔ x = a ∨ x = b := by
      intro x
      rw [hab]
      simp
    have haw : a ∉ w.1 := by
      intro haw
      have := (hmem a).2 (Or.inl rfl)
      rw [Finset.mem_symmDiff] at this
      tauto
    have hbv : b ∉ v.1 := by
      intro hbv
      have := (hmem b).2 (Or.inr rfl)
      rw [Finset.mem_symmDiff] at this
      tauto
    refine ⟨a, ha, b, hbv, hadj, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hx
      by_cases hxv : x ∈ v.1
      · right
        refine ⟨?_, hxv⟩
        rintro rfl
        exact haw hx
      · left
        have h1 : x ∈ symmDiff v.1 w.1 := by
          rw [Finset.mem_symmDiff]
          exact Or.inr ⟨hx, hxv⟩
        rcases (hmem x).1 h1 with rfl | rfl
        · exact absurd ha hxv
        · rfl
    · rintro (rfl | ⟨hxa, hxv⟩)
      · exact hb
      · by_contra hxw
        have h1 : x ∈ symmDiff v.1 w.1 := by
          rw [Finset.mem_symmDiff]
          exact Or.inl ⟨hxv, hxw⟩
        rcases (hmem x).1 h1 with rfl | rfl
        · exact hxa rfl
        · exact hbv hxv
  · rintro ⟨a, ha, b, hb, hadj, hw⟩
    have hab : a ≠ b := by
      rintro rfl
      exact hb ha
    refine ⟨?_, Or.inl ⟨a, b, ?_, ha, ?_, hadj⟩⟩
    · intro hvw
      subst hvw
      have h2 := ha
      rw [hw] at h2
      simp [hab] at h2
    · rw [hw]
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      by_cases hxa : x = a
      · subst hxa
        simp [ha, hab]
      · by_cases hxb : x = b
        · subst hxb
          simp [hb, hxa]
        · simp [hxa, hxb]
    · rw [hw]
      exact Finset.mem_insert_self _ _

lemma card_move {V : Type*} [DecidableEq V] (s : Finset V) (a b : V) (ha : a ∈ s) (hb : b ∉ s) :
    (insert b (s.erase a)).card = s.card := by
  have hb' : b ∉ s.erase a := fun h => hb (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hb', Finset.card_erase_of_mem ha]
  have : 0 < s.card := Finset.card_pos.mpr ⟨a, ha⟩
  omega

/-- Move the token at `a` to the free vertex `b`. -/
def mv {L k : ℕ} (A : TokV L k) (a b : Fin L ⊕ Fin (L - 1)) (ha : a ∈ A.1) (hb : b ∉ A.1) :
    TokV L k :=
  ⟨insert b (A.1.erase a), by rw [card_move A.1 a b ha hb]; exact A.2⟩

lemma adj_mv {L k : ℕ} (A : TokV L k) (a b : Fin L ⊕ Fin (L - 1)) (ha : a ∈ A.1) (hb : b ∉ A.1)
    (hab : (KLL L).Adj a b) : (tokenGraph (KLL L) k).Adj A (mv A a b ha hb) :=
  (tokenGraph_adj_iff _ _ _ _).2 ⟨a, ha, b, hb, hab, rfl⟩

lemma KLL_adj_iff {L : ℕ} (x y : Fin L ⊕ Fin (L - 1)) :
    (KLL L).Adj x y ↔ x.isLeft ≠ y.isLeft := by
  rw [completeBipartiteGraph_adj]
  rcases x with x | x <;> rcases y with y | y <;> simp

/-- A property closed under adjacency is closed under arbitrary token moves. -/
lemma exch {L k : ℕ} (hL : 2 ≤ L) (P : TokV L k → Prop)
    (hP : ∀ A B, P A → (tokenGraph (KLL L) k).Adj A B → P B)
    (A : TokV L k) (hA : P A) (a b : Fin L ⊕ Fin (L - 1)) (ha : a ∈ A.1) (hb : b ∉ A.1) :
    P (mv A a b ha hb) := by
  by_cases hab : (KLL L).Adj a b
  · exact hP _ _ hA (adj_mv A a b ha hb hab)
  · rw [KLL_adj_iff, not_not] at hab
    -- a vertex on the other side
    obtain ⟨c, hca⟩ : ∃ c : Fin L ⊕ Fin (L - 1), c.isLeft ≠ a.isLeft := by
      rcases a with x | x
      · exact ⟨Sum.inr ⟨0, by omega⟩, by simp⟩
      · exact ⟨Sum.inl ⟨0, by omega⟩, by simp⟩
    have hcb : c.isLeft ≠ b.isLeft := hab ▸ hca
    have hac : a ≠ c := fun h => hca (h ▸ rfl)
    have hbc : b ≠ c := fun h => hcb (h ▸ rfl)
    have hab' : a ≠ b := fun h => hb (h ▸ ha)
    by_cases hcA : c ∈ A.1
    · -- first move `c` to `b`, then `a` to `c`
      have hP1 := hP _ _ hA (adj_mv A c b hcA hb ((KLL_adj_iff _ _).2 hcb))
      have ha1 : a ∈ (mv A c b hcA hb).1 := by
        simp [mv, Finset.mem_insert, Finset.mem_erase, hac, ha]
      have hc1 : c ∉ (mv A c b hcA hb).1 := by
        simp [mv, Finset.mem_insert, Finset.mem_erase, hbc.symm]
      have hP2 := hP _ _ hP1 (adj_mv _ a c ha1 hc1 ((KLL_adj_iff _ _).2 (Ne.symm hca)))
      have heq : mv (mv A c b hcA hb) a c ha1 hc1 = mv A a b ha hb := by
        apply Subtype.ext
        simp only [mv]
        ext x
        simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases hxa : x = a
        · subst hxa; simp [hac, hab']
        · by_cases hxc : x = c
          · subst hxc; simp [hcA, hbc.symm, Ne.symm hac]
          · tauto
      rw [← heq]; exact hP2
    · -- first move `a` to `c`, then `c` to `b`
      have hP1 := hP _ _ hA (adj_mv A a c ha hcA ((KLL_adj_iff _ _).2 (Ne.symm hca)))
      have hc1 : c ∈ (mv A a c ha hcA).1 := by
        simp [mv]
      have hb1 : b ∉ (mv A a c ha hcA).1 := by
        simp [mv, Finset.mem_insert, Finset.mem_erase, hbc, hb]
      have hP2 := hP _ _ hP1 (adj_mv _ c b hc1 hb1 ((KLL_adj_iff _ _).2 hcb))
      have heq : mv (mv A a c ha hcA) c b hc1 hb1 = mv A a b ha hb := by
        apply Subtype.ext
        simp only [mv]
        ext x
        simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases hxc : x = c
        · subst hxc; simp [hbc.symm, hcA]
        · tauto
      rw [← heq]; exact hP2

/-- The token graph of `K_{L,L-1}` is connected: a property closed under adjacency and true at
one vertex is true everywhere. -/
lemma conn {L k : ℕ} (hL : 2 ≤ L) (P : TokV L k → Prop)
    (hP : ∀ A B, P A → (tokenGraph (KLL L) k).Adj A B → P B) :
    ∀ n : ℕ, ∀ A B : TokV L k, P A → (A.1 \ B.1).card = n → P B := by
  intro n
  induction n with
  | zero =>
    intro A B hA h
    have hsub : A.1 ⊆ B.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h)
    have heq : A.1 = B.1 := Finset.eq_of_subset_of_card_le hsub (by rw [A.2, B.2])
    have : A = B := Subtype.ext heq
    exact this ▸ hA
  | succ n ih =>
    intro A B hA h
    obtain ⟨a, haS⟩ : (A.1 \ B.1).Nonempty := Finset.card_pos.mp (by omega)
    have hBA : (B.1 \ A.1).card = n + 1 := by
      rw [← h]
      exact Finset.card_sdiff_eq_card_sdiff_iff.mpr (by rw [A.2, B.2])
    obtain ⟨b, hbS⟩ : (B.1 \ A.1).Nonempty := Finset.card_pos.mp (by omega)
    rw [Finset.mem_sdiff] at haS hbS
    apply ih (mv A a b haS.1 hbS.2) B (exch hL P hP A hA a b haS.1 hbS.2)
    have hset : (mv A a b haS.1 hbS.2).1 \ B.1 = (A.1 \ B.1).erase a := by
      ext x
      simp only [mv, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hxa, hxA⟩, hxB⟩
        · exact absurd hbS.1 hxB
        · exact ⟨hxa, hxA, hxB⟩
      · rintro ⟨hxa, hxA, hxB⟩
        exact ⟨Or.inr ⟨hxa, hxA⟩, hxB⟩
    rw [hset, Finset.card_erase_of_mem (Finset.mem_sdiff.2 haS), h]
    rfl

lemma conn' {L k : ℕ} (hL : 2 ≤ L) (P : TokV L k → Prop)
    (hP : ∀ A B, P A → (tokenGraph (KLL L) k).Adj A B → P B) (A : TokV L k) (hA : P A)
    (B : TokV L k) : P B :=
  conn hL P hP _ A B hA rfl

/-! ## The matrix `M_{k,L}` -/

lemma Mmat_adj (a : ℝ) (L k : ℕ) (A B : TokV L k) (h : (tokenGraph (KLL L) k).Adj A B) :
    Mmat a L k A B = 1 := by
  unfold Mmat
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ h.ne,
    SimpleGraph.adjMatrix_apply, if_pos h]
  simp

lemma Mmat_nonneg (a : ℝ) (ha : 0 ≤ a) (L k : ℕ) (A B : TokV L k) : 0 ≤ Mmat a L k A B := by
  unfold Mmat
  rw [Matrix.add_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply]
  apply add_nonneg
  · rw [smul_eq_mul]
    apply mul_nonneg ha
    rw [Matrix.diagonal_apply]
    split_ifs <;> positivity
  · split_ifs <;> norm_num

lemma Mmat_herm (a : ℝ) (L k : ℕ) : (Mmat a L k).IsHermitian := by
  ext A B
  unfold Mmat
  simp only [conjTranspose_apply, star_trivial, Matrix.add_apply, Matrix.smul_apply,
    SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply]
  by_cases h : A = B
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    by_cases h' : (tokenGraph (KLL L) k).Adj A B
    · rw [if_pos h', if_pos h'.symm]
    · rw [if_neg h', if_neg (fun h'' => h' h''.symm)]

lemma prop_zero (a : ℝ) (ha : 0 ≤ a) (L k : ℕ) (y : TokV L k → ℝ) (hy : ∀ A, 0 ≤ y A) (c : ℝ)
    (hM : Mmat a L k *ᵥ y = c • y) (A B : TokV L k) (hA : y A = 0)
    (hAB : (tokenGraph (KLL L) k).Adj A B) : y B = 0 := by
  have h1 : (Mmat a L k *ᵥ y) A = 0 := by rw [hM]; simp [hA]
  rw [Matrix.mulVec, dotProduct] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun C _ => mul_nonneg (Mmat_nonneg a ha L k A C) (hy C))).mp h1 B (Finset.mem_univ _)
  rw [Mmat_adj _ _ _ _ _ hAB, one_mul] at h2
  exact h2

/-- A top eigenvector of `M_{k,L}` with a zero coordinate is zero. -/
lemma zero_of_zero (a : ℝ) (ha : 4 ≤ a) (L k : ℕ) (hL : 2 ≤ L) (x : TokV L k → ℝ)
    (hx : Mmat a L k *ᵥ x = eigDesc (Mmat a L k) 0 • x) (A0 : TokV L k) (h0 : x A0 = 0) :
    x = 0 := by
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have habs := abs_eigvec (Mmat a L k) (Mmat_herm a L k) (Mmat_nonneg a ha0 L k) x hx
  have key : ∀ B, |x B| = 0 :=
    conn' hL (fun A => |x A| = 0)
      (fun A B hA hAB => prop_zero a ha0 L k (fun i => |x i|) (fun i => abs_nonneg _) _ habs A B
        hA hAB) A0 (by simp [h0])
  funext B
  exact abs_eq_zero.mp (key B)


/-! ## Symmetry: same-side transpositions -/

lemma isLeft_swap {L : ℕ} (x y : Fin L ⊕ Fin (L - 1)) (h : x.isLeft = y.isLeft)
    (z : Fin L ⊕ Fin (L - 1)) : (Equiv.swap x y z).isLeft = z.isLeft := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; exact h.symm
  · subst h2; exact h
  · rfl

/-- The action of a vertex permutation on `k`-sets. -/
def pmap {L k : ℕ} (π : Equiv.Perm (Fin L ⊕ Fin (L - 1))) (A : TokV L k) : TokV L k :=
  ⟨A.1.map π.toEmbedding, by rw [Finset.card_map]; exact A.2⟩

lemma pmap_swap_invol {L k : ℕ} (x y : Fin L ⊕ Fin (L - 1)) (A : TokV L k) :
    pmap (Equiv.swap x y) (pmap (Equiv.swap x y) A) = A := by
  apply Subtype.ext
  ext z
  simp only [pmap, Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_self]

lemma pmap_adj {L k : ℕ} (π : Equiv.Perm (Fin L ⊕ Fin (L - 1)))
    (hπ : ∀ u w, (KLL L).Adj u w → (KLL L).Adj (π u) (π w)) (A B : TokV L k)
    (h : (tokenGraph (KLL L) k).Adj A B) :
    (tokenGraph (KLL L) k).Adj (pmap π A) (pmap π B) := by
  rw [tokenGraph_adj_iff] at h ⊢
  obtain ⟨a, ha, b, hb, hab, hB⟩ := h
  refine ⟨π a, ?_, π b, ?_, hπ a b hab, ?_⟩
  · simp only [pmap, Finset.mem_map_equiv, Equiv.symm_apply_apply]; exact ha
  · simp only [pmap, Finset.mem_map_equiv, Equiv.symm_apply_apply]; exact hb
  · simp only [pmap, hB, Finset.map_insert, Finset.map_erase]
    rfl

lemma swap_KLL {L : ℕ} (x y : Fin L ⊕ Fin (L - 1)) (h : x.isLeft = y.isLeft)
    (u w : Fin L ⊕ Fin (L - 1)) (huw : (KLL L).Adj u w) :
    (KLL L).Adj (Equiv.swap x y u) (Equiv.swap x y w) := by
  rw [KLL_adj_iff] at huw ⊢
  rw [isLeft_swap x y h, isLeft_swap x y h]
  exact huw

lemma pmap_swap_adj_iff {L k : ℕ} (x y : Fin L ⊕ Fin (L - 1)) (h : x.isLeft = y.isLeft)
    (A B : TokV L k) :
    (tokenGraph (KLL L) k).Adj (pmap (Equiv.swap x y) A) (pmap (Equiv.swap x y) B) ↔
      (tokenGraph (KLL L) k).Adj A B := by
  constructor
  · intro hAB
    have := pmap_adj _ (swap_KLL x y h) _ _ hAB
    rwa [pmap_swap_invol, pmap_swap_invol] at this
  · exact pmap_adj _ (swap_KLL x y h) A B

/-- A same-side transposition induces an automorphism of the token graph. -/
def swapIso {L k : ℕ} (x y : Fin L ⊕ Fin (L - 1)) (h : x.isLeft = y.isLeft) :
    tokenGraph (KLL L) k ≃g tokenGraph (KLL L) k where
  toFun := pmap (Equiv.swap x y)
  invFun := pmap (Equiv.swap x y)
  left_inv := pmap_swap_invol x y
  right_inv := pmap_swap_invol x y
  map_rel_iff' := pmap_swap_adj_iff x y h _ _

lemma deg_swap {L k : ℕ} (x y : Fin L ⊕ Fin (L - 1)) (h : x.isLeft = y.isLeft) (A : TokV L k)
    {i1 : Fintype ((tokenGraph (KLL L) k).neighborSet (pmap (Equiv.swap x y) A))}
    {i2 : Fintype ((tokenGraph (KLL L) k).neighborSet A)} :
    @SimpleGraph.degree _ (tokenGraph (KLL L) k) (pmap (Equiv.swap x y) A) i1 =
      @SimpleGraph.degree _ (tokenGraph (KLL L) k) A i2 :=
  @SimpleGraph.Iso.degree_eq _ _ _ _ (swapIso x y h) A i2 i1

lemma pmap_swap_inj {L k : ℕ} (x y : Fin L ⊕ Fin (L - 1)) (A B : TokV L k)
    (e : pmap (Equiv.swap x y) A = pmap (Equiv.swap x y) B) : A = B := by
  have := congrArg (pmap (Equiv.swap x y)) e
  rwa [pmap_swap_invol, pmap_swap_invol] at this

lemma Mmat_swap (a : ℝ) {L k : ℕ} (x y : Fin L ⊕ Fin (L - 1)) (h : x.isLeft = y.isLeft)
    (A B : TokV L k) :
    Mmat a L k (pmap (Equiv.swap x y) A) (pmap (Equiv.swap x y) B) = Mmat a L k A B := by
  unfold Mmat
  simp only [Matrix.add_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply]
  congr 1
  · by_cases hAB : A = B
    · subst hAB
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, deg_swap x y h]
    · rw [Matrix.diagonal_apply_ne _ hAB,
        Matrix.diagonal_apply_ne _ (fun e => hAB (pmap_swap_inj x y A B e))]
  · by_cases hadj : (tokenGraph (KLL L) k).Adj A B
    · rw [if_pos hadj, if_pos ((pmap_swap_adj_iff x y h A B).2 hadj)]
    · rw [if_neg hadj, if_neg (fun e => hadj ((pmap_swap_adj_iff x y h A B).1 e))]

lemma eig_swap (a : ℝ) {L k : ℕ} (x y : Fin L ⊕ Fin (L - 1)) (h : x.isLeft = y.isLeft) (c : ℝ)
    (v : TokV L k → ℝ) (hv : Mmat a L k *ᵥ v = c • v) :
    Mmat a L k *ᵥ (fun A => v (pmap (Equiv.swap x y) A)) =
      c • (fun A => v (pmap (Equiv.swap x y) A)) := by
  funext A
  have h1 := congrFun hv (pmap (Equiv.swap x y) A)
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1 ⊢
  rw [← h1]
  exact Fintype.sum_equiv (swapIso (k := k) x y h).toEquiv _ _
    (fun B => by
      show Mmat a L k A B * v (pmap (Equiv.swap x y) B) =
        Mmat a L k (pmap (Equiv.swap x y) A) (pmap (Equiv.swap x y) B) *
          v (pmap (Equiv.swap x y) B)
      rw [Mmat_swap a x y h A B])

/-- A top eigenvector is invariant under same-side transpositions. -/
lemma swap_invariant (a : ℝ) (ha : 4 ≤ a) {L k : ℕ} (hL : 2 ≤ L) (hk2 : k ≤ L - 1)
    (v : TokV L k → ℝ) (hv : Mmat a L k *ᵥ v = eigDesc (Mmat a L k) 0 • v)
    (x y : Fin L ⊕ Fin (L - 1)) (h : x.isLeft = y.isLeft) (A : TokV L k) :
    v (pmap (Equiv.swap x y) A) = v A := by
  obtain ⟨s, hs, hsk⟩ := Finset.exists_subset_card_eq
    (s := ((Finset.univ : Finset (Fin L ⊕ Fin (L - 1))).erase x).erase y) (n := k) (by
      have h1 := Finset.pred_card_le_card_erase
        (s := (Finset.univ : Finset (Fin L ⊕ Fin (L - 1))).erase x) (a := y)
      have h2 := Finset.pred_card_le_card_erase
        (s := (Finset.univ : Finset (Fin L ⊕ Fin (L - 1)))) (a := x)
      simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h1 h2
      omega)
  have hxs : x ∉ s := fun hx => by have := hs hx; simp at this
  have hys : y ∉ s := fun hy => by have := hs hy; simp at this
  set A0 : TokV L k := ⟨s, hsk⟩ with hA0def
  have hA0 : pmap (Equiv.swap x y) A0 = A0 := by
    apply Subtype.ext
    ext z
    simp only [pmap, hA0def, Finset.mem_map_equiv, Equiv.symm_swap]
    by_cases hzx : z = x
    · rw [hzx, Equiv.swap_apply_left]; simp [hxs, hys]
    · by_cases hzy : z = y
      · rw [hzy, Equiv.swap_apply_right]; simp [hxs, hys]
      · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
  set w : TokV L k → ℝ := (fun B => v (pmap (Equiv.swap x y) B)) - v with hwdef
  have hw : Mmat a L k *ᵥ w = eigDesc (Mmat a L k) 0 • w := by
    rw [hwdef, mulVec_sub, smul_sub, hv, eig_swap a x y h _ v hv]
  have hw0 : w A0 = 0 := by simp only [hwdef, Pi.sub_apply, hA0, sub_self]
  have := congrFun (zero_of_zero a ha L k hL w hw A0 hw0) A
  simp only [hwdef, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
  exact this

lemma pmap_swap_eq_mv {L k : ℕ} (A : TokV L k) (a b : Fin L ⊕ Fin (L - 1)) (ha : a ∈ A.1)
    (hb : b ∉ A.1) : pmap (Equiv.swap a b) A = mv A a b ha hb := by
  apply Subtype.ext
  ext z
  simp only [pmap, mv, Finset.mem_map_equiv, Equiv.symm_swap, Finset.mem_insert,
    Finset.mem_erase]
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  by_cases hza : z = a
  · rw [hza, Equiv.swap_apply_left]; simp [hb, hab]
  · by_cases hzb : z = b
    · rw [hzb, Equiv.swap_apply_right]; simp [ha]
    · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]; simp [hza, hzb]

lemma leftCount_pmap_swap {L k : ℕ} (x y : Fin L ⊕ Fin (L - 1)) (h : x.isLeft = y.isLeft)
    (A : TokV L k) : leftCount (pmap (Equiv.swap x y) A) = leftCount A := by
  unfold leftCount
  simp only [pmap, Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro z _
  simp [isLeft_swap x y h z]

/-- A function invariant under same-side transpositions is constant on the parts `C_{j,k}`. -/
lemma const_parts {L k : ℕ} (v : TokV L k → ℝ)
    (hswap : ∀ x y : Fin L ⊕ Fin (L - 1), x.isLeft = y.isLeft →
      ∀ A, v (pmap (Equiv.swap x y) A) = v A) :
    ∀ n : ℕ, ∀ A B : TokV L k, leftCount A = leftCount B → (A.1 \ B.1).card = n → v A = v B := by
  intro n
  induction n with
  | zero =>
    intro A B _ h
    have hsub : A.1 ⊆ B.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h)
    have heq : A.1 = B.1 := Finset.eq_of_subset_of_card_le hsub (by rw [A.2, B.2])
    rw [Subtype.ext heq]
  | succ n ih =>
    intro A B hAB h
    obtain ⟨a, b, haA, haB, hbB, hbA, hside⟩ : ∃ a b, a ∈ A.1 ∧ a ∉ B.1 ∧ b ∈ B.1 ∧ b ∉ A.1 ∧
        a.isLeft = b.isLeft := by
      have hS : (A.1 \ B.1).card = (B.1 \ A.1).card :=
        Finset.card_sdiff_eq_card_sdiff_iff.mpr (by rw [A.2, B.2])
      have hfilt : ((A.1 \ B.1).filter (fun z => z.isLeft = true)).card =
          ((B.1 \ A.1).filter (fun z => z.isLeft = true)).card := by
        have e1 : (A.1 \ B.1).filter (fun z => z.isLeft = true) =
            A.1.filter (fun z => z.isLeft = true) \ B.1.filter (fun z => z.isLeft = true) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
        have e2 : (B.1 \ A.1).filter (fun z => z.isLeft = true) =
            B.1.filter (fun z => z.isLeft = true) \ A.1.filter (fun z => z.isLeft = true) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
        rw [e1, e2]
        exact Finset.card_sdiff_eq_card_sdiff_iff.mpr hAB
      by_cases hne : ((A.1 \ B.1).filter (fun z => z.isLeft = true)).Nonempty
      · obtain ⟨a, ha⟩ := hne
        obtain ⟨b, hb⟩ : ((B.1 \ A.1).filter (fun z => z.isLeft = true)).Nonempty := by
          rw [← Finset.card_pos, ← hfilt]; exact Finset.card_pos.mpr ⟨a, ha⟩
        simp only [Finset.mem_filter, Finset.mem_sdiff] at ha hb
        exact ⟨a, b, ha.1.1, ha.1.2, hb.1.1, hb.1.2, by rw [ha.2, hb.2]⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hne2 : (B.1 \ A.1).filter (fun z => z.isLeft = true) = ∅ := by
          rw [← Finset.card_eq_zero, ← hfilt, hne, Finset.card_empty]
        obtain ⟨a, ha⟩ : (A.1 \ B.1).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨b, hb⟩ : (B.1 \ A.1).Nonempty := Finset.card_pos.mp (by omega)
        have ha' : ¬ a.isLeft = true := by
          intro hl
          have : a ∈ (A.1 \ B.1).filter (fun z => z.isLeft = true) := Finset.mem_filter.2 ⟨ha, hl⟩
          rw [hne] at this; simp at this
        have hb' : ¬ b.isLeft = true := by
          intro hl
          have : b ∈ (B.1 \ A.1).filter (fun z => z.isLeft = true) := Finset.mem_filter.2 ⟨hb, hl⟩
          rw [hne2] at this; simp at this
        rw [Finset.mem_sdiff] at ha hb
        refine ⟨a, b, ha.1, ha.2, hb.1, hb.2, ?_⟩
        simp only [Bool.not_eq_true] at ha' hb'
        rw [ha', hb']
    have h1 := hswap a b hside A
    rw [pmap_swap_eq_mv A a b haA hbA] at h1
    rw [← h1]
    apply ih
    · rw [← pmap_swap_eq_mv A a b haA hbA, leftCount_pmap_swap a b hside]
      exact hAB
    · have hset : (mv A a b haA hbA).1 \ B.1 = (A.1 \ B.1).erase a := by
        ext x
        simp only [mv, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hxa, hxA⟩, hxB⟩
          · exact absurd hbB hxB
          · exact ⟨hxa, hxA, hxB⟩
        · rintro ⟨hxa, hxA, hxB⟩
          exact ⟨Or.inr ⟨hxa, hxA⟩, hxB⟩
      rw [hset, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨haA, haB⟩), h]
      rfl

end P2M_254e6fa8

open P2M_254e6fa8

theorem solution (a : ℝ) (ha : 4 ≤ a) (L k : ℕ) (hL : 2 ≤ L) (hk1 : 1 ≤ k)
    (hk2 : k ≤ L - 1) (v : TokV L k → ℝ)
    (hv : Mmat a L k *ᵥ v = eigDesc (Mmat a L k) 0 • v) :
    v ∈ Wspan L k := by
  have hswap := swap_invariant a ha hL hk2 v hv
  have hconst : ∀ A B : TokV L k, leftCount A = leftCount B → v A = v B :=
    fun A B h => const_parts v hswap _ A B h rfl
  unfold Wspan
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun j => if hj : ∃ A : TokV L k, leftCount A = j.val then v (Classical.choose hj)
    else 0, ?_⟩
  funext A
  have hlt : leftCount A < k + 1 := by
    have : leftCount A ≤ k := by
      unfold leftCount
      calc _ ≤ A.1.card := Finset.card_filter_le _ _
        _ = k := A.2
    omega
  rw [Finset.sum_apply, Finset.sum_eq_single ⟨leftCount A, hlt⟩]
  · simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs with h1
    · rw [mul_one]
      exact hconst _ _ (Classical.choose_spec h1)
    · exact absurd ⟨A, rfl⟩ h1
  · intro j _ hj
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [if_neg, mul_zero]
    intro h
    apply hj
    ext
    exact h.symm
  · intro h
    exact absurd (Finset.mem_univ _) h
