-- Prove2me | solution 1 for PottsCIZeroFree.proposition_4_12
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T09:33:47.007486+00:00
-- url     : https://prove2.me/submissions/88e10131-2387-4ef4-adfe-deebf2a40b48
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_7b.hex_7a.Def_mm_transport
import Definitions.hex_dc.hex_43.Def_PottsCIZeroFree_normPinnedPoly
import Definitions.hex_5e.hex_59.Def_PottsCIZeroFree_CouplingIndependent
import Definitions.hex_1c.hex_a1.Def_PottsCIZeroFree_softKernel
import Theorems.hex_35.hex_6f.Thm_PottsCIZeroFree_lemma_2_1
import Theorems.hex_ce.hex_ef.Thm_PottsCIZeroFree_lemma_4_2
import Theorems.hex_da.hex_e2.Thm_PottsCIZeroFree_lemma_4_3
import Theorems.hex_f1.hex_15.Thm_PottsCIZeroFree_lemma_4_7
import Theorems.hex_05.hex_e0.Thm_PottsCIZeroFree_lemma_4_9
import Theorems.hex_90.hex_13.Thm_PottsCIZeroFree_lemma_4_11

open Classical

set_option linter.unusedSectionVars false

namespace PottsCIZeroFree

open MarkovMixing

/-! ### Transportation-distance lemmas (adapted from the proved Lemma 4.2 solution) -/

section p412_transport

variable {V : Type*} [Fintype V]

theorem p412_W_le_cost {ρ : V → V → ℝ} (hρ : ∀ a b, 0 ≤ ρ a b) {μ ν : V → ℝ}
    {q : V × V → ℝ} (hq : IsCoupling μ ν q) :
    transportDist ρ μ ν ≤ ∑ p : V × V, ρ p.1 p.2 * q p := by
  unfold transportDist
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro e ⟨q', hq', rfl⟩
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hρ _ _) (hq'.1.1 p)
  · exact ⟨q, hq, rfl⟩

theorem p412_prod_coupling {μ ν : V → ℝ} (hμ : IsDist μ) (hν : IsDist ν) :
    IsCoupling μ ν (fun p => μ p.1 * ν p.2) := by
  refine ⟨⟨fun p => mul_nonneg (hμ.1 _) (hν.1 _), ?_⟩, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, hν.2, hμ.2]
  · intro x
    simp [← Finset.mul_sum, hν.2]
  · intro y
    simp [← Finset.sum_mul, hμ.2]

theorem p412_exists_coupling_lt (ρ : V → V → ℝ) {μ ν : V → ℝ} (hμ : IsDist μ)
    (hν : IsDist ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : V × V → ℝ, IsCoupling μ ν q ∧
      ∑ p : V × V, ρ p.1 p.2 * q p < transportDist ρ μ ν + ε := by
  have hne : ({e : ℝ | ∃ q : V × V → ℝ, IsCoupling μ ν q ∧
      e = ∑ p : V × V, ρ p.1 p.2 * q p}).Nonempty :=
    ⟨_, _, p412_prod_coupling hμ hν, rfl⟩
  obtain ⟨e, ⟨q, hq, rfl⟩, he⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  exact ⟨q, hq, he⟩

theorem p412_glue_left {μ lam ν : V → ℝ} {q₁ q₂ : V × V → ℝ} (h₁ : IsCoupling μ lam q₁)
    (h₂ : IsCoupling lam ν q₂) (x y : V) :
    ∑ z, q₁ (x, y) * q₂ (y, z) / lam y = q₁ (x, y) := by
  rw [← Finset.sum_div, ← Finset.mul_sum, h₂.2.1 y]
  by_cases hy : lam y = 0
  · have : q₁ (x, y) = 0 := by
      have hs := h₁.2.2 y
      rw [hy] at hs
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h₁.1.1 (i, y))).1 hs x
        (Finset.mem_univ _)
    simp [this]
  · field_simp

theorem p412_glue_right {μ lam ν : V → ℝ} {q₁ q₂ : V × V → ℝ} (h₁ : IsCoupling μ lam q₁)
    (h₂ : IsCoupling lam ν q₂) (y z : V) :
    ∑ x, q₁ (x, y) * q₂ (y, z) / lam y = q₂ (y, z) := by
  rw [← Finset.sum_div, ← Finset.sum_mul, h₁.2.2 y]
  by_cases hy : lam y = 0
  · have : q₂ (y, z) = 0 := by
      have hs := h₂.2.1 y
      rw [hy] at hs
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h₂.1.1 (y, i))).1 hs z
        (Finset.mem_univ _)
    simp [this]
  · field_simp

theorem p412_glue_coupling {μ lam ν : V → ℝ} {q₁ q₂ : V × V → ℝ} (h₁ : IsCoupling μ lam q₁)
    (h₂ : IsCoupling lam ν q₂) :
    IsCoupling μ ν (fun p => ∑ y, q₁ (p.1, y) * q₂ (y, p.2) / lam y) := by
  have hlam : ∀ y, 0 ≤ lam y := fun y => by
    rw [← h₁.2.2 y]; exact Finset.sum_nonneg fun i _ => h₁.1.1 _
  have hm1 : ∀ x, ∑ z, ∑ y, q₁ (x, y) * q₂ (y, z) / lam y = μ x := by
    intro x
    rw [Finset.sum_comm]
    simp only [p412_glue_left h₁ h₂]
    exact h₁.2.1 x
  have hm2 : ∀ z, ∑ x, ∑ y, q₁ (x, y) * q₂ (y, z) / lam y = ν z := by
    intro z
    rw [Finset.sum_comm]
    simp only [p412_glue_right h₁ h₂]
    exact h₂.2.2 z
  refine ⟨⟨fun p => Finset.sum_nonneg fun y _ =>
    div_nonneg (mul_nonneg (h₁.1.1 _) (h₂.1.1 _)) (hlam y), ?_⟩, hm1, hm2⟩
  rw [Fintype.sum_prod_type]
  simp only [hm1]
  rw [← h₁.1.2, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => (h₁.2.1 x).symm

theorem p412_three_sum_le {ρ : V → V → ℝ} (hρ : ∀ a b c, ρ a c ≤ ρ a b + ρ b c)
    (r : V → V → V → ℝ) (hr0 : ∀ x y z, 0 ≤ r x y z) (a b : V → V → ℝ)
    (hL : ∀ x y, ∑ z, r x y z = a x y) (hR : ∀ y z, ∑ x, r x y z = b y z) :
    ∑ x, ∑ z, ρ x z * ∑ y, r x y z ≤
      ∑ x, ∑ y, ρ x y * a x y + ∑ y, ∑ z, ρ y z * b y z := by
  calc ∑ x, ∑ z, ρ x z * ∑ y, r x y z
      = ∑ x, ∑ z, ∑ y, ρ x z * r x y z := by simp only [Finset.mul_sum]
    _ ≤ ∑ x, ∑ z, ∑ y, (ρ x y * r x y z + ρ y z * r x y z) := by
        gcongr with x _ z _ y _
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right (hρ x y z) (hr0 x y z)
    _ = ∑ x, ∑ z, ∑ y, ρ x y * r x y z + ∑ x, ∑ z, ∑ y, ρ y z * r x y z := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ x, ∑ y, ∑ z, ρ x y * r x y z + ∑ y, ∑ z, ∑ x, ρ y z * r x y z := by
        congr 1
        · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          rw [Finset.sum_congr rfl fun z _ => Finset.sum_comm]
          exact Finset.sum_comm
    _ = ∑ x, ∑ y, ρ x y * a x y + ∑ y, ∑ z, ρ y z * b y z := by
        simp only [← Finset.mul_sum, hL, hR]

theorem p412_glue_cost {ρ : V → V → ℝ} (hρ : ∀ a b c, ρ a c ≤ ρ a b + ρ b c)
    {μ lam ν : V → ℝ} {q₁ q₂ : V × V → ℝ} (h₁ : IsCoupling μ lam q₁)
    (h₂ : IsCoupling lam ν q₂) :
    ∑ p : V × V, ρ p.1 p.2 * (∑ y, q₁ (p.1, y) * q₂ (y, p.2) / lam y) ≤
      ∑ p : V × V, ρ p.1 p.2 * q₁ p + ∑ p : V × V, ρ p.1 p.2 * q₂ p := by
  have hlam : ∀ y, 0 ≤ lam y := fun y => by
    rw [← h₁.2.2 y]; exact Finset.sum_nonneg fun i _ => h₁.1.1 _
  have := p412_three_sum_le hρ (fun x y z => q₁ (x, y) * q₂ (y, z) / lam y)
    (fun x y z => div_nonneg (mul_nonneg (h₁.1.1 _) (h₂.1.1 _)) (hlam y))
    (fun x y => q₁ (x, y)) (fun y z => q₂ (y, z)) (p412_glue_left h₁ h₂)
    (p412_glue_right h₁ h₂)
  simpa only [Fintype.sum_prod_type] using this

/-- Triangle inequality for the transportation distance. -/
theorem p412_W_triangle {ρ : V → V → ℝ} (hρ0 : ∀ a b, 0 ≤ ρ a b)
    (hρ : ∀ a b c, ρ a c ≤ ρ a b + ρ b c) {μ lam ν : V → ℝ} (hμ : IsDist μ)
    (hlam : IsDist lam) (hν : IsDist ν) :
    transportDist ρ μ ν ≤ transportDist ρ μ lam + transportDist ρ lam ν := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨q₁, h₁, c₁⟩ := p412_exists_coupling_lt ρ hμ hlam (half_pos hε)
  obtain ⟨q₂, h₂, c₂⟩ := p412_exists_coupling_lt ρ hlam hν (half_pos hε)
  calc transportDist ρ μ ν ≤ _ := p412_W_le_cost hρ0 (p412_glue_coupling h₁ h₂)
    _ ≤ _ := p412_glue_cost hρ h₁ h₂
    _ < _ := by linarith

/-- Symmetry of the transportation distance for a symmetric cost (swap a coupling). -/
theorem p412_W_symm {ρ : V → V → ℝ} (hρ : ∀ a b, ρ a b = ρ b a) (μ ν : V → ℝ) :
    transportDist ρ μ ν = transportDist ρ ν μ := by
  have key : ∀ μ ν : V → ℝ,
      {e : ℝ | ∃ q : V × V → ℝ, IsCoupling μ ν q ∧ e = ∑ p : V × V, ρ p.1 p.2 * q p} ⊆
      {e : ℝ | ∃ q : V × V → ℝ, IsCoupling ν μ q ∧ e = ∑ p : V × V, ρ p.1 p.2 * q p} := by
    rintro μ ν e ⟨q, hq, he⟩
    refine ⟨fun p => q p.swap, ⟨⟨fun p => hq.1.1 _, ?_⟩, fun x => hq.2.2 x, fun y => hq.2.1 y⟩,
      ?_⟩
    · rw [← hq.1.2]
      exact Fintype.sum_equiv (Equiv.prodComm V V) _ _ (fun p => rfl)
    · rw [he]
      refine Fintype.sum_equiv (Equiv.prodComm V V) _ _ (fun p => ?_)
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Prod.swap_swap]
      rw [hρ p.1 p.2]
  unfold transportDist
  exact congrArg sInf (Set.Subset.antisymm (key μ ν) (key ν μ))

end p412_transport

/-! ### The Hamming metric and the Hamming graph -/

section p412_ham

variable {α : Type*} [Fintype α] {q : ℕ}

theorem p412_ham_nonneg (X Y : α → Fin q) : 0 ≤ ham X Y := Nat.cast_nonneg _

theorem p412_ham_comm (X Y : α → Fin q) : ham X Y = ham Y X := by
  unfold ham
  rw [show {u : α | X u ≠ Y u} = {u | Y u ≠ X u} from Set.ext fun u => ne_comm]

theorem p412_ham_self (X : α → Fin q) : ham X X = 0 := by simp [ham]

theorem p412_ham_eq_zero {X Y : α → Fin q} (h : ham X Y = 0) : X = Y := by
  unfold ham at h
  have h' : {u : α | X u ≠ Y u}.ncard = 0 := by exact_mod_cast h
  rw [Set.ncard_eq_zero (Set.toFinite _)] at h'
  funext u
  by_contra hu
  have hmem : u ∈ {u : α | X u ≠ Y u} := hu
  rw [h'] at hmem
  exact hmem

theorem p412_ham_triangle (X Y Z : α → Fin q) : ham X Z ≤ ham X Y + ham Y Z := by
  unfold ham
  have hsub : {u : α | X u ≠ Z u} ⊆ {u | X u ≠ Y u} ∪ {u | Y u ≠ Z u} := by
    intro u hu
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, ne_eq, not_not] at h
    exact hu (h.1.trans h.2)
  have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  exact_mod_cast this

theorem p412_ham_update (X Y : α → Fin q) (u : α) (hu : X u ≠ Y u) :
    ham X (Function.update X u (Y u)) = 1 := by
  unfold ham
  have : {v : α | X v ≠ Function.update X u (Y u) v} = {u} := by
    ext v
    by_cases hv : v = u
    · subst hv; simp [hu]
    · simp [hv]
  rw [this, Set.ncard_singleton]
  norm_num

theorem p412_ncard_update (X Y : α → Fin q) (u : α) (hu : X u ≠ Y u) :
    {v : α | Function.update X u (Y u) v ≠ Y v}.ncard = {v : α | X v ≠ Y v}.ncard - 1 := by
  have : {v : α | Function.update X u (Y u) v ≠ Y v} = {v : α | X v ≠ Y v} \ {u} := by
    ext v
    by_cases hv : v = u
    · subst hv; simp
    · simp [hv]
  rw [this, Set.ncard_sdiff_singleton_of_mem (show u ∈ {v : α | X v ≠ Y v} from hu)]

variable (α q) in
/-- The Hamming graph on `[q]^α`: two colorings are adjacent iff they differ at exactly one
coordinate. -/
def p412_hamGraph : SimpleGraph (α → Fin q) where
  Adj X Y := ham X Y = 1
  symm := ⟨fun X Y (h : ham X Y = 1) => show ham Y X = 1 by rw [p412_ham_comm]; exact h⟩
  loopless := ⟨fun X (h : ham X X = 1) => by rw [p412_ham_self] at h; norm_num at h⟩

theorem p412_walkLength_nil (X : α → Fin q) :
    walkLength (fun _ _ => (1 : ℝ)) (SimpleGraph.Walk.nil : (p412_hamGraph α q).Walk X X) = 0 := by
  simp [walkLength]

theorem p412_walkLength_cons {X Y Z : α → Fin q} (h : (p412_hamGraph α q).Adj X Y)
    (w : (p412_hamGraph α q).Walk Y Z) :
    walkLength (fun _ _ => (1 : ℝ)) (SimpleGraph.Walk.cons h w) =
      1 + walkLength (fun _ _ => (1 : ℝ)) w := by
  simp [walkLength]

theorem p412_walkLength_nonneg {X Y : α → Fin q} (w : (p412_hamGraph α q).Walk X Y) :
    0 ≤ walkLength (fun _ _ => (1 : ℝ)) w := by
  induction w with
  | nil => rw [p412_walkLength_nil]
  | cons h w ih => rw [p412_walkLength_cons]; linarith

theorem p412_ham_le_walk {X Y : α → Fin q} (w : (p412_hamGraph α q).Walk X Y) :
    ham X Y ≤ walkLength (fun _ _ => (1 : ℝ)) w := by
  induction w with
  | nil => rw [p412_walkLength_nil, p412_ham_self]
  | @cons u v w' h p ih =>
    rw [p412_walkLength_cons]
    have h1 : ham u v = 1 := h
    have := p412_ham_triangle u v w'
    linarith

theorem p412_exists_walk (Y : α → Fin q) : ∀ n : ℕ, ∀ X : α → Fin q,
    {v | X v ≠ Y v}.ncard = n →
      ∃ w : (p412_hamGraph α q).Walk X Y, walkLength (fun _ _ => (1 : ℝ)) w ≤ n := by
  intro n
  induction n with
  | zero =>
    intro X hX
    have : X = Y := p412_ham_eq_zero (by unfold ham; rw [hX]; simp)
    subst this
    exact ⟨SimpleGraph.Walk.nil, by rw [p412_walkLength_nil]; simp⟩
  | succ n ih =>
    intro X hX
    obtain ⟨u, hu⟩ : ∃ u, X u ≠ Y u := by
      by_contra h
      push Not at h
      have : X = Y := funext h
      subst this
      simp at hX
    obtain ⟨w, hw⟩ := ih (Function.update X u (Y u))
      (by rw [p412_ncard_update X Y u hu, hX]; simp)
    have hadj : (p412_hamGraph α q).Adj X (Function.update X u (Y u)) :=
      p412_ham_update X Y u hu
    refine ⟨SimpleGraph.Walk.cons hadj w, ?_⟩
    rw [p412_walkLength_cons]
    push_cast
    linarith

theorem p412_connected (hq : 0 < q) : (p412_hamGraph α q).Connected := by
  have : Nonempty (α → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
  exact SimpleGraph.Connected.mk (fun X Y => ⟨(p412_exists_walk Y _ X rfl).choose⟩)

/-- With unit edge lengths, the path metric of the Hamming graph is the Hamming distance. -/
theorem p412_pathMetric_eq (hq : 0 < q) :
    pathMetric (p412_hamGraph α q) (fun _ _ => (1 : ℝ)) = fun X Y => ham X Y := by
  funext X Y
  apply le_antisymm
  · obtain ⟨w, hw⟩ := p412_exists_walk Y _ X rfl
    refine le_trans ?_ hw
    exact csInf_le ⟨0, by rintro r ⟨w, rfl⟩; exact p412_walkLength_nonneg w⟩ ⟨w, rfl⟩
  · apply le_csInf
    · obtain ⟨w⟩ := (p412_connected (α := α) hq).preconnected X Y
      exact ⟨_, w, rfl⟩
    · rintro r ⟨w, rfl⟩
      exact p412_ham_le_walk w

/-- If there are no free vertices, every transport cost vanishes. -/
theorem p412_W_empty [Fintype (α → Fin q)] (hα : Fintype.card α = 0) (μ ν : (α → Fin q) → ℝ) :
    transportDist (fun X Y => ham X Y) μ ν ≤ 0 := by
  have : IsEmpty α := Fintype.card_eq_zero_iff.mp hα
  have h0 : ∀ X Y : α → Fin q, ham X Y = 0 := fun X Y => by
    rw [show X = Y from funext fun u => isEmptyElim u, p412_ham_self]
  apply Real.sInf_nonpos
  rintro e ⟨π, -, rfl⟩
  simp [h0]

end p412_ham

/-! ### Pinned systems: Gibbs laws, profile, relabeling -/

section p412_pinned

theorem p412_gibbs_isDist {V : Type*} [Fintype V] (G : SimpleGraph V) (Λ : Set V) {q : ℕ}
    (hq : 0 < q) (τ : V → Fin q) {x : ℝ} (hx : 0 < x) : IsDist (pinnedGibbs G Λ τ x) := by
  have hZ : 0 < normPinnedAt G Λ τ x := by
    unfold normPinnedAt
    have : Nonempty ({v // v ∉ Λ} → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
    exact Finset.sum_pos (fun φ _ => pow_pos hx _) Finset.univ_nonempty
  refine ⟨fun φ => div_nonneg (pow_pos hx _).le hZ.le, ?_⟩
  unfold pinnedGibbs
  rw [← Finset.sum_div]
  exact div_self hZ.ne'

theorem p412_vigoda_large (t : ℕ) : vigodaProfile (t + 7) = 0 := by
  unfold vigodaProfile
  split <;> first | rfl | omega

theorem p412_isProfile : IsProfile vigodaProfile := by
  intro s hs
  by_cases h6 : s ≤ 6
  · interval_cases s <;> norm_num [vigodaProfile]
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 7 := ⟨s - 7, by omega⟩
    rw [p412_vigoda_large]
    norm_num

theorem p412_hR : ∀ s : ℕ, 1 ≤ s → (s : ℝ) * vigodaProfile s ≤ 1 := by
  intro s hs
  by_cases h6 : s ≤ 6
  · interval_cases s <;> norm_num [vigodaProfile]
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 7 := ⟨s - 7, by omega⟩
    rw [p412_vigoda_large]
    norm_num

/-- The transportation distance does not depend on the `Fintype` instance. -/
theorem p412_W_inst {Ω : Type*} (i₁ i₂ : Fintype Ω) (ρ : Ω → Ω → ℝ) (μ ν : Ω → ℝ) :
    @transportDist Ω i₁ ρ μ ν = @transportDist Ω i₂ ρ μ ν := by
  rw [Subsingleton.elim i₁ i₂]

/-- Relabeling the free–pinned constraints along an equivalence does not change the soft
kernel. -/
theorem p412_softKernel_reindex {W : Type*} [Fintype W] {q : ℕ} {ι ι' : Type*} [Fintype ι]
    [Fintype ι'] (ρ : ℕ → ℝ) (x : ℝ) (E : SimpleGraph W) (lab : ι' → W × Fin q)
    (e : ι ≃ ι') : softKernel ρ x E (lab ∘ e) = softKernel ρ x E lab := by
  ext X Y
  unfold softKernel
  refine Fintype.sum_equiv ((Equiv.refl (Finset (Sym2 W))).prodCongr (Equiv.finsetCongr e)) _ _ ?_
  rintro ⟨A1, A2⟩
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Equiv.finsetCongr_apply]
  have hsat : satLabels (lab ∘ e) X = (satLabels lab X).map e.symm.toEmbedding := by
    ext i
    simp [satLabels]
  have hsub : A2 ⊆ satLabels (lab ∘ e) X ↔ A2.map e.toEmbedding ⊆ satLabels lab X := by
    simp only [Finset.subset_iff, satLabels, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Equiv.coe_toEmbedding, Function.comp_apply]
    constructor
    · rintro h _ ⟨i, hi, rfl⟩
      exact h hi
    · intro h i hi
      exact h ⟨i, hi, rfl⟩
  have hlist : activeList (lab ∘ e) A2 = activeList lab (A2.map e.toEmbedding) := by
    funext u
    ext c
    simp only [activeList, Set.mem_ofPred_eq]
    constructor
    · intro h j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact h i hi
    · intro h i hi
      exact h (e i) (Finset.mem_map_of_mem _ hi)
  have hcard : (satLabels (lab ∘ e) X).card = (satLabels lab X).card := by
    rw [hsat, Finset.card_map]
  unfold actProb
  dsimp only
  rw [hlist, hcard, Finset.card_map]
  by_cases h : A1 ⊆ satEdges E X ∧ A2 ⊆ satLabels (lab ∘ e) X
  · rw [if_pos h, if_pos ⟨h.1, hsub.mp h.2⟩]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, hsub.mpr h'.2⟩)]

variable {V : Type*} [Fintype V]

/-- The middle graph `G - r`: all edges at `r` deleted. -/
def p412_G0 (G : SimpleGraph V) (r : V) : SimpleGraph V where
  Adj u w := G.Adj u w ∧ u ≠ r ∧ w ≠ r
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

theorem p412_G0_adj {G : SimpleGraph V} {r u w : V} :
    (p412_G0 G r).Adj u w ↔ G.Adj u w ∧ u ≠ r ∧ w ≠ r := Iff.rfl

theorem p412_ne_of_free {Λ : Set V} {r u : V} (hu : u ∉ childSet Λ r) : u ≠ r :=
  fun h => hu (by rw [h]; exact Set.mem_insert r Λ)

theorem p412_freeGraph_G0 (G : SimpleGraph V) (Λ : Set V) (r : V) :
    freeGraph (p412_G0 G r) (childSet Λ r) = freeGraph G (childSet Λ r) := by
  ext u w
  simp only [freeGraph, SimpleGraph.comap_adj, p412_G0_adj]
  exact ⟨fun h => h.1, fun h => ⟨h, p412_ne_of_free u.2, p412_ne_of_free w.2⟩⟩

/-- The free neighbors of `r` (the free–pinned edges created by pinning `r`). -/
abbrev p412_Nbr (G : SimpleGraph V) (Λ : Set V) (r : V) : Type _ :=
  {u : V // u ∉ childSet Λ r ∧ G.Adj u r}

/-- The free–pinned edges of `(G, Λ ∪ {r})` split into those of `(G - r, Λ ∪ {r})` (pinned
endpoint in `Λ`) and those ending at `r`. -/
noncomputable def p412_split (G : SimpleGraph V) (Λ : Set V) (r : V) :
    FPEdge G (childSet Λ r) ≃ FPEdge (p412_G0 G r) (childSet Λ r) ⊕ p412_Nbr G Λ r where
  toFun f := if h : f.1.2 = r then Sum.inr ⟨f.1.1, f.2.1, by have h' := f.2.2.2; rwa [h] at h'⟩
    else Sum.inl ⟨f.1, f.2.1, f.2.2.1, p412_G0_adj.mpr ⟨f.2.2.2, p412_ne_of_free f.2.1, h⟩⟩
  invFun s := Sum.elim (fun g => ⟨g.1, g.2.1, g.2.2.1, (p412_G0_adj.mp g.2.2.2).1⟩)
    (fun u => ⟨(u.1, r), u.2.1, Set.mem_insert r Λ, u.2.2⟩) s
  left_inv := by
    rintro ⟨⟨u, p⟩, hu, hp, hadj⟩
    by_cases h : p = r
    · subst h
      simp
    · simp [h]
  right_inv := by
    rintro (⟨⟨u, p⟩, hu, hp, hadj⟩ | ⟨u, hu, hadj⟩)
    · have hpr : p ≠ r := (p412_G0_adj.mp hadj).2.2
      simp [hpr]
    · simp

theorem p412_label (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (r : V)
    (c : Fin q) (f : FPEdge G (childSet Λ r)) :
    fpLabel G (childSet Λ r) (childPin τ r c) f =
      Sum.elim (fpLabel (p412_G0 G r) (childSet Λ r) τ)
        (fun u : p412_Nbr G Λ r => ((⟨u.1, u.2.1⟩ : {v // v ∉ childSet Λ r}), c))
        (p412_split G Λ r f) := by
  rcases f with ⟨⟨u, p⟩, hu, hp, hadj⟩
  by_cases h : p = r
  · subst h
    simp [p412_split, fpLabel, childPin]
  · simp [p412_split, fpLabel, childPin, h]

theorem p412_card_nbr (G : SimpleGraph V) (Λ : Set V) (r : V) {Δ : ℕ} (hG : MaxDegLE G Δ) :
    Fintype.card (p412_Nbr G Λ r) ≤ Δ := by
  refine le_trans ?_ (hG r)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective (fun u => ⟨u.1, G.adj_symm u.2.2⟩)
    (fun u v h => Subtype.ext (congrArg (Subtype.val : G.neighborSet r → V) h))

end p412_pinned

/-! ### The newly pinned law versus the middle law -/

/-- Row comparison (Lemma 4.9, extra-label clause): the child kernel and the middle kernel of
`(G - r, τ)` differ by at most `Δ` labeled free–pinned constraints. -/
theorem p412_row (q Δ : ℕ) (hq : 0 < q) {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : MaxDegLE G Δ) (Λ : Set V) (τ : V → Fin q) (r : V) (c : Fin q) (x : ℝ)
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hm1 : 1 ≤ Fintype.card {v // v ∉ childSet Λ r})
    (σ : {v // v ∉ childSet Λ r} → Fin q) :
    transportDist (fun X Y => ham X Y)
        (pinnedSoftKernel vigodaProfile x (p412_G0 G r) (childSet Λ r) τ σ)
        (pinnedSoftKernel vigodaProfile x G (childSet Λ r) (childPin τ r c) σ) ≤
      Δ * ((1 - x) * 1 / ((Fintype.card {v // v ∉ childSet Λ r} : ℝ) * q)) := by
  have hQ : pinnedSoftKernel vigodaProfile x (p412_G0 G r) (childSet Λ r) τ =
      softKernel vigodaProfile x (freeGraph G (childSet Λ r))
        (fpLabel (p412_G0 G r) (childSet Λ r) τ) := by
    unfold pinnedSoftKernel
    rw [p412_freeGraph_G0]
  let eS := Fintype.equivFin (p412_Nbr G Λ r)
  let extra : Fin (Fintype.card (p412_Nbr G Λ r)) → {v // v ∉ childSet Λ r} × Fin q :=
    fun i => (⟨(eS.symm i).1, (eS.symm i).2.1⟩, c)
  have hlab : fpLabel G (childSet Λ r) (childPin τ r c) =
      Sum.elim (fpLabel (p412_G0 G r) (childSet Λ r) τ) extra ∘
        ((p412_split G Λ r).trans ((Equiv.refl _).sumCongr eS)) := by
    funext f
    rw [p412_label, Function.comp_apply, Equiv.trans_apply]
    generalize p412_split G Λ r f = s
    rcases s with g | u
    · simp
    · simp [extra]
  have hP : pinnedSoftKernel vigodaProfile x G (childSet Λ r) (childPin τ r c) =
      softKernel vigodaProfile x (freeGraph G (childSet Λ r))
        (Sum.elim (fpLabel (p412_G0 G r) (childSet Λ r) τ) extra) := by
    unfold pinnedSoftKernel
    rw [hlab, p412_softKernel_reindex]
  rw [hP, hQ]
  have h49 := (lemma_4_9 q hq (Fintype.card {v // v ∉ childSet Λ r}) rfl hm1
    (freeGraph G (childSet Λ r)) (fpLabel (p412_G0 G r) (childSet Λ r) τ) vigodaProfile
    p412_isProfile 1 p412_hR).2.2.1 (Fintype.card (p412_Nbr G Λ r))
    (Fin (Fintype.card (p412_Nbr G Λ r))) (Fintype.card_fin _) extra x hx σ
  refine le_trans (le_of_eq (p412_W_inst _ _ _ _ _))
    (h49.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast p412_card_nbr G Λ r hG) ?_))
  apply div_nonneg
  · linarith [hx.2]
  · positivity

/-- `W₁(µ^{τ^{r=c}}, µ_mid) ≤ (1 - x)Δ / (q - (11/6)(1 - x)Δ)` via stationary comparison. -/
theorem p412_child_mid (q Δ : ℕ) (hq : 0 < q) (hΔ : 2 ≤ Δ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : MaxDegLE G Δ) (Λ : Set V) (τ : V → Fin q) (r : V)
    (c : Fin q) (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hqx : (11 / 6 : ℝ) * (1 - x) * Δ < q)
    (hm1 : 1 ≤ Fintype.card {v // v ∉ childSet Λ r}) :
    transportDist (fun X Y => ham X Y) (childLaw G Λ τ r c x)
        (pinnedGibbs (p412_G0 G r) (childSet Λ r) τ x) ≤
      (1 - x) * Δ / (q - 11 / 6 * (1 - x) * Δ) := by
  have hmpos : (0 : ℝ) < (Fintype.card {v // v ∉ childSet Λ r} : ℝ) := by exact_mod_cast hm1
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
  have hden : 0 < (q : ℝ) - 11 / 6 * (1 - x) * Δ := by linarith
  have h47P := lemma_4_7 q hq G (childSet Λ r) (childPin τ r c) vigodaProfile p412_isProfile x hx
  have h47Q := lemma_4_7 q hq (p412_G0 G r) (childSet Λ r) τ vigodaProfile p412_isProfile x hx
  obtain ⟨hκx, hcon⟩ :=
    (lemma_4_11 q Δ hq (by omega) G hG (childSet Λ r) (childPin τ r c) x hx hm1).2 hqx
  have hpm := p412_pathMetric_eq (α := {v // v ∉ childSet Λ r}) hq
  have hκ1 : ((q : ℝ) - 11 / 6 * (1 - x) * Δ) / q /
      (Fintype.card {v // v ∉ childSet Λ r} : ℝ) ≤ 1 := by
    rw [div_le_one hmpos]
    refine le_trans ((div_le_one hqpos).mpr ?_) (by exact_mod_cast hm1)
    nlinarith [hx.2]
  have hC : (0 : ℝ) ≤ Δ * ((1 - x) * 1 / ((Fintype.card {v // v ∉ childSet Λ r} : ℝ) * q)) := by
    apply mul_nonneg hΔpos.le
    apply div_nonneg
    · linarith [hx.2]
    · positivity
  have h42 := lemma_4_2 (p412_hamGraph {v // v ∉ childSet Λ r} q) (p412_connected hq)
    (fun _ _ => (1 : ℝ)) (fun _ _ _ => one_pos) (fun _ _ _ => rfl)
    (pinnedSoftKernel vigodaProfile x G (childSet Λ r) (childPin τ r c))
    (pinnedSoftKernel vigodaProfile x (p412_G0 G r) (childSet Λ r) τ) h47P.1 h47Q.1
    (childLaw G Λ τ r c x) (pinnedGibbs (p412_G0 G r) (childSet Λ r) τ x) h47P.2.2.1 h47Q.2.2.1
    ((((q : ℝ) - 11 / 6 * (1 - x) * Δ) / q) / (Fintype.card {v // v ∉ childSet Λ r} : ℝ))
    (Δ * ((1 - x) * 1 / ((Fintype.card {v // v ∉ childSet Λ r} : ℝ) * q)))
    (div_pos hκx hmpos) hκ1 hC
    (by intro ξ ξ' _; rw [hpm]; exact hcon ξ ξ')
    (by
      rw [hpm]
      calc ∑ ξ, pinnedGibbs (p412_G0 G r) (childSet Λ r) τ x ξ *
            transportDist (fun X Y => ham X Y)
              (pinnedSoftKernel vigodaProfile x G (childSet Λ r) (childPin τ r c) ξ)
              (pinnedSoftKernel vigodaProfile x (p412_G0 G r) (childSet Λ r) τ ξ)
          ≤ ∑ ξ, pinnedGibbs (p412_G0 G r) (childSet Λ r) τ x ξ *
            (Δ * ((1 - x) * 1 / ((Fintype.card {v // v ∉ childSet Λ r} : ℝ) * q))) := by
            refine Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left ?_ (h47Q.2.2.1.1.1 ξ)
            rw [p412_W_symm (fun X Y => p412_ham_comm X Y)]
            exact p412_row q Δ hq G hG Λ τ r c x hx hm1 ξ
        _ = Δ * ((1 - x) * 1 / ((Fintype.card {v // v ∉ childSet Λ r} : ℝ) * q)) := by
            rw [← Finset.sum_mul, h47Q.2.2.1.1.2, one_mul])
  rw [hpm] at h42
  refine h42.trans (le_of_eq ?_)
  have h1 := hmpos.ne'
  have h2 := hqpos.ne'
  have h3 := hden.ne'
  field_simp

/-! ### Proposition 4.12 -/

theorem p412_part1 (q Δ : ℕ) (hq : 0 < q) (hΔ : 2 ≤ Δ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : MaxDegLE G Δ) (Λ : Set V) (τ : V → Fin q) (r : V)
    (a b : Fin q) (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    (hqx : (11 / 6 : ℝ) * (1 - x) * Δ < q) :
    childW1 G Λ τ r a b x ≤ 2 * (1 - x) * Δ / (q - 11 / 6 * (1 - x) * Δ) := by
  have hden : 0 < (q : ℝ) - 11 / 6 * (1 - x) * Δ := by linarith
  have hrhs : 0 ≤ 2 * (1 - x) * Δ / (q - 11 / 6 * (1 - x) * Δ) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hx.2])) (Nat.cast_nonneg _))
      hden.le
  by_cases hm : Fintype.card {v // v ∉ childSet Λ r} = 0
  · exact (p412_W_empty hm _ _).trans hrhs
  have hm1 : 1 ≤ Fintype.card {v // v ∉ childSet Λ r} := Nat.one_le_iff_ne_zero.mpr hm
  have ha := p412_child_mid q Δ hq hΔ G hG Λ τ r a x hx hqx hm1
  have hb := p412_child_mid q Δ hq hΔ G hG Λ τ r b x hx hqx hm1
  have hda := p412_gibbs_isDist G (childSet Λ r) hq (childPin τ r a) hx.1
  have hdb := p412_gibbs_isDist G (childSet Λ r) hq (childPin τ r b) hx.1
  have hdm := p412_gibbs_isDist (p412_G0 G r) (childSet Λ r) hq τ hx.1
  unfold childW1
  calc transportDist (fun X Y => ham X Y) (childLaw G Λ τ r a x) (childLaw G Λ τ r b x)
      ≤ transportDist (fun X Y => ham X Y) (childLaw G Λ τ r a x)
          (pinnedGibbs (p412_G0 G r) (childSet Λ r) τ x) +
        transportDist (fun X Y => ham X Y) (pinnedGibbs (p412_G0 G r) (childSet Λ r) τ x)
          (childLaw G Λ τ r b x) :=
        p412_W_triangle (fun X Y => p412_ham_nonneg X Y) (fun X Y Z => p412_ham_triangle X Y Z)
          hda hdm hdb
    _ = transportDist (fun X Y => ham X Y) (childLaw G Λ τ r a x)
          (pinnedGibbs (p412_G0 G r) (childSet Λ r) τ x) +
        transportDist (fun X Y => ham X Y) (childLaw G Λ τ r b x)
          (pinnedGibbs (p412_G0 G r) (childSet Λ r) τ x) := by
        rw [p412_W_symm (fun X Y => p412_ham_comm X Y)
          (pinnedGibbs (p412_G0 G r) (childSet Λ r) τ x)]
    _ ≤ (1 - x) * Δ / (q - 11 / 6 * (1 - x) * Δ) + (1 - x) * Δ / (q - 11 / 6 * (1 - x) * Δ) :=
        add_le_add ha hb
    _ = 2 * (1 - x) * Δ / (q - 11 / 6 * (1 - x) * Δ) := by ring

/-- The right-hand side of (36) as a function of `x`. -/
noncomputable def p412_B (Δ q : ℕ) (x : ℝ) : ℝ := 2 * (1 - x) * Δ / (q - 11 / 6 * (1 - x) * Δ)

theorem p412_part2 (q Δ : ℕ) (hq : 0 < q) (hΔ : 2 ≤ Δ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : MaxDegLE G Δ) (Λ : Set V) (τ : V → Fin q) (r : V)
    (a b : Fin q) (hqΔ : (11 / 6 : ℝ) * Δ < q) :
    childW1 G Λ τ r a b 0 ≤ 2 * Δ / (q - 11 / 6 * Δ) := by
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
  have hqD : Δ + 1 ≤ q := by
    have h1 : (11 : ℝ) * Δ < 6 * q := by linarith
    have h2 : 11 * Δ < 6 * q := by exact_mod_cast h1
    omega
  have h43 := lemma_4_3 (Ω := {v // v ∉ childSet Λ r} → Fin q)
    (fun x φ => x ^ pinExp G (childSet Λ r) (childPin τ r a) φ)
    (fun x φ => x ^ pinExp G (childSet Λ r) (childPin τ r b) φ)
    (fun x hx φ => pow_nonneg hx _) (fun x hx φ => pow_nonneg hx _)
    (fun φ => (continuous_pow (pinExp G (childSet Λ r) (childPin τ r a) φ)).continuousWithinAt)
    (fun φ => (continuous_pow (pinExp G (childSet Λ r) (childPin τ r b) φ)).continuousWithinAt)
    (lemma_2_1 q Δ (by omega) hqD G hG _ _).2 (lemma_2_1 q Δ (by omega) hqD G hG _ _).2
  dsimp only at h43
  obtain ⟨-, -, h3⟩ := h43
  have hev : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      childW1 G Λ τ r a b x ≤ p412_B Δ q x := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hx1 : (1 : ℝ) - x ≤ 1 := by linarith [hx.1]
    exact p412_part1 q Δ hq hΔ G hG Λ τ r a b x ⟨hx.1, hx.2.le⟩
      (by nlinarith [mul_le_mul_of_nonneg_right hx1 hΔpos.le])
  have hlim := (h3 (fun X Y => ham X Y) p412_ham_self (fun _ _ h => p412_ham_eq_zero h)
    p412_ham_comm p412_ham_triangle).2 (p412_B Δ q) hev
  have hcont : ContinuousAt (p412_B Δ q) 0 := by
    show ContinuousAt (fun x : ℝ => 2 * (1 - x) * (Δ : ℝ) / ((q : ℝ) - 11 / 6 * (1 - x) * Δ)) 0
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · simp only [sub_zero, mul_one]
      exact (sub_pos.mpr hqΔ).ne'
  have hBl : Filter.liminf (fun x => ((p412_B Δ q x : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) =
      ((p412_B Δ q 0 : ℝ) : EReal) :=
    Filter.Tendsto.liminf_eq
      (continuous_coe_real_ereal.continuousAt.tendsto.comp
        (hcont.tendsto.mono_left nhdsWithin_le_nhds))
  rw [hBl, EReal.coe_le_coe_iff] at hlim
  have hB0 : p412_B Δ q 0 = 2 * Δ / (q - 11 / 6 * Δ) := by
    simp [p412_B]
  exact hlim.trans_eq hB0

end PottsCIZeroFree

open PottsCIZeroFree in
theorem solution (q Δ : ℕ) (hq : 0 < q) (hΔ : 2 ≤ Δ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : MaxDegLE G Δ) (Λ : Set V) (τ : V → Fin q) (r : V) (hr : r ∉ Λ)
    (a b : Fin q) :
    (∀ x ∈ Set.Ioc (0 : ℝ) 1, (11 / 6 : ℝ) * (1 - x) * Δ < q →
      childW1 G Λ τ r a b x ≤ 2 * (1 - x) * Δ / (q - 11 / 6 * (1 - x) * Δ)) ∧
    ((11 / 6 : ℝ) * Δ < q →
      childW1 G Λ τ r a b 0 ≤ 2 * Δ / (q - 11 / 6 * Δ)) := by
  exact ⟨fun x hx hqx => p412_part1 q Δ hq hΔ G hG Λ τ r a b x hx hqx,
    fun hqΔ => p412_part2 q Δ hq hΔ G hG Λ τ r a b hqΔ⟩

