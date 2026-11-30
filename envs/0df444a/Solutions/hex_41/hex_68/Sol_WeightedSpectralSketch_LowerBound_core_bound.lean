-- Prove2me | solution 1 for WeightedSpectralSketch.LowerBound.core_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:46:30.81999+00:00
-- url     : https://prove2.me/submissions/0cc9d3f2-a375-414e-9bac-fd1d33b6a16b

import Mathlib
import Definitions.hex_fd.hex_be.Def_WeightedSpectralSketch_LowerBound_Graph
import Definitions.hex_d0.hex_58.Def_WeightedSpectralSketch_LowerBound_Leverage
import Definitions.hex_b8.hex_7a.Def_WeightedSpectralSketch_LowerBound_Stat
import Definitions.hex_cf.hex_84.Def_WeightedSpectralSketch_LowerBound_Anchor
import Definitions.hex_63.hex_6a.Def_WeightedSpectralSketch_LowerBound_Reserve
import Theorems.hex_56.hex_7a.Thm_WeightedSpectralSketch_LowerBound_anchor_good_prob
import Theorems.hex_e9.hex_97.Thm_WeightedSpectralSketch_LowerBound_anchor_decomposition
import Theorems.hex_a1.hex_2e.Thm_WeightedSpectralSketch_LowerBound_lifting
import Theorems.hex_fd.hex_92.Thm_WeightedSpectralSketch_LowerBound_expected_incidence_dim
import Theorems.hex_a8.hex_16.Thm_WeightedSpectralSketch_LowerBound_query_representation
open MeasureTheory Matrix
open scoped ENNReal
namespace WeightedSpectralSketch.LowerBound.CORAux
open WeightedSpectralSketch.LowerBound
variable {ℓ b : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
theorem mem_anchorSet (π : AnchSlot ℓ b ≃ V) (v : V) :
    v ∈ anchorSet π ↔ (π.symm v).isLeft = true := by
  classical
  unfold anchorSet; simp
theorem inl_mem_anchorSet (π : AnchSlot ℓ b ≃ V) (i : Fin (ℓ * b)) :
    π (.inl i) ∈ anchorSet π := by
  rw [mem_anchorSet]; simp
theorem inr_not_mem_anchorSet (π : AnchSlot ℓ b ≃ V) (p : Fin ℓ × Fin b) :
    π (.inr p) ∉ anchorSet π := by
  rw [mem_anchorSet]; simp
noncomputable def ringLab (π : AnchSlot ℓ b ≃ V) (C : Finset V) (h : anchorSet π = C) :
    Fin ℓ × Fin b ≃ {v // v ∉ C} :=
  Equiv.ofBijective (fun p => ⟨π (.inr p), h ▸ inr_not_mem_anchorSet π p⟩) (by
    constructor
    · intro p p' hp
      have := congrArg Subtype.val hp
      simpa using this
    · rintro ⟨v, hv⟩
      rw [← h, mem_anchorSet] at hv
      rcases hπ : π.symm v with i | p
      · rw [hπ] at hv; simp at hv
      · refine ⟨p, ?_⟩
        apply Subtype.ext
        simp only
        rw [← hπ]; simp)
@[simp] theorem ringLab_apply (π : AnchSlot ℓ b ≃ V) (C : Finset V) (h : anchorSet π = C)
    (p : Fin ℓ × Fin b) : ((ringLab π C h p : {v // v ∉ C}) : V) = π (.inr p) := rfl
noncomputable def anchLab (π : AnchSlot ℓ b ≃ V) (C : Finset V) (h : anchorSet π = C) :
    Fin (ℓ * b) ≃ {v // v ∈ C} :=
  Equiv.ofBijective (fun i => ⟨π (.inl i), h ▸ inl_mem_anchorSet π i⟩) (by
    constructor
    · intro p p' hp
      have := congrArg Subtype.val hp
      simpa using this
    · rintro ⟨v, hv⟩
      rw [← h, mem_anchorSet] at hv
      rcases hπ : π.symm v with i | p
      · refine ⟨i, ?_⟩
        apply Subtype.ext
        simp only
        rw [← hπ]; simp
      · rw [hπ] at hv; simp at hv)
@[simp] theorem anchLab_apply (π : AnchSlot ℓ b ≃ V) (C : Finset V) (h : anchorSet π = C)
    (i : Fin (ℓ * b)) : ((anchLab π C h i : {v // v ∈ C}) : V) = π (.inl i) := rfl
noncomputable def mkLab (C : Finset V) (α : Fin (ℓ * b) ≃ {v // v ∈ C})
    (σ : Fin ℓ × Fin b ≃ {v // v ∉ C}) : AnchSlot ℓ b ≃ V :=
  (Equiv.sumCongr α σ).trans (Equiv.sumCompl (fun v => v ∈ C))
theorem anchorSet_mkLab (C : Finset V) (α : Fin (ℓ * b) ≃ {v // v ∈ C})
    (σ : Fin ℓ × Fin b ≃ {v // v ∉ C}) : anchorSet (mkLab C α σ) = C := by
  ext v
  rw [mem_anchorSet]
  unfold mkLab
  by_cases hv : v ∈ C
  · simp [Equiv.sumCompl_symm_apply_of_pos hv, hv]
  · simp [Equiv.sumCompl_symm_apply_of_neg hv, hv]
theorem ringLab_mkLab (C : Finset V) (α : Fin (ℓ * b) ≃ {v // v ∈ C})
    (σ : Fin ℓ × Fin b ≃ {v // v ∉ C}) (h : anchorSet (mkLab C α σ) = C) :
    ringLab (mkLab C α σ) C h = σ := by
  ext p
  simp [mkLab]
theorem mkLab_injective (C : Finset V) :
    Function.Injective (fun x : (Fin (ℓ * b) ≃ {v // v ∈ C}) × (Fin ℓ × Fin b ≃ {v // v ∉ C}) =>
      mkLab C x.1 x.2) := by
  rintro ⟨α, σ⟩ ⟨α', σ'⟩ hx
  simp only at hx
  have h1 : α = α' := by
    ext i
    have := congrArg (fun π : AnchSlot ℓ b ≃ V => π (.inl i)) hx
    simpa [mkLab] using this
  have h2 : σ = σ' := by
    ext p
    have := congrArg (fun π : AnchSlot ℓ b ≃ V => π (.inr p)) hx
    simpa [mkLab] using this
  rw [h1, h2]
theorem mkLab_surj (π : AnchSlot ℓ b ≃ V) (C : Finset V) (h : anchorSet π = C) :
    mkLab C (anchLab π C h) (ringLab π C h) = π := by
  ext x
  rcases x with i | p
  · simp [mkLab]
  · simp [mkLab]
theorem card_anchorSet (π : AnchSlot ℓ b ≃ V) : (anchorSet π).card = ℓ * b := by
  have : anchorSet π = (Finset.univ : Finset (Fin (ℓ * b))).map
      ((Function.Embedding.inl).trans π.toEmbedding) := by
    ext v
    rw [mem_anchorSet]
    constructor
    · intro hv
      rcases hπ : π.symm v with i | p
      · refine Finset.mem_map.2 ⟨i, Finset.mem_univ _, ?_⟩
        simp only [Function.Embedding.trans_apply, Function.Embedding.inl_apply,
          Equiv.coe_toEmbedding]
        rw [← hπ]; simp
      · rw [hπ] at hv; simp at hv
    · intro hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
      simp
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
theorem card_compl_sub (C : Finset V) : Fintype.card {v // v ∉ C} = Fintype.card V - C.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]
theorem fiber_sum (hV : Fintype.card V = 2 * (ℓ * b)) (C : Finset V) (hC : C.card = ℓ * b)
    (F : (Fin ℓ × Fin b ≃ {v // v ∉ C}) → ℝ) :
    (∑ π : AnchSlot ℓ b ≃ V, if h : anchorSet π = C then F (ringLab π C h) else 0) =
      (ℓ * b).factorial * ∑ σ, F σ := by
  classical
  have hsum : (∑ x : (Fin (ℓ * b) ≃ {v // v ∈ C}) × (Fin ℓ × Fin b ≃ {v // v ∉ C}), F x.2) =
      (ℓ * b).factorial * ∑ σ, F σ := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hC]))]
    simp
  rw [← hsum]
  symm
  apply Finset.sum_of_injOn (fun x => mkLab C x.1 x.2)
  · intro x _ y _ hxy; exact mkLab_injective C hxy
  · intro x _; simp
  · intro π _ hπ
    rw [dif_neg]
    intro h
    apply hπ
    exact ⟨(anchLab π C h, ringLab π C h), by simp, mkLab_surj π C h⟩
  · intro x _
    rw [dif_pos (anchorSet_mkLab C x.1 x.2), ringLab_mkLab]
theorem avg_decomp (hV : Fintype.card V = 2 * (ℓ * b))
    (F : (C : Finset V) → (Fin ℓ × Fin b ≃ {v // v ∉ C}) → ℝ) :
    avg (fun π : AnchSlot ℓ b ≃ V => F (anchorSet π) (ringLab π (anchorSet π) rfl)) =
      (∑ C ∈ Finset.powersetCard (ℓ * b) (Finset.univ : Finset V), avg (F C)) /
        (Finset.powersetCard (ℓ * b) (Finset.univ : Finset V)).card := by
  classical
  unfold avg
  have h1 : ∀ π : AnchSlot ℓ b ≃ V, F (anchorSet π) (ringLab π (anchorSet π) rfl) =
      ∑ C ∈ Finset.powersetCard (ℓ * b) (Finset.univ : Finset V),
        if h : anchorSet π = C then F C (ringLab π C h) else 0 := by
    intro π
    rw [Finset.sum_dite_eq]
    rw [if_pos]
    simp [Finset.mem_powersetCard, card_anchorSet]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ C ∈ Finset.powersetCard (ℓ * b) (Finset.univ : Finset V),
      (∑ π : AnchSlot ℓ b ≃ V, if h : anchorSet π = C then F C (ringLab π C h) else 0) =
        (ℓ * b).factorial * ∑ σ, F C σ := by
    intro C hC
    rw [Finset.mem_powersetCard] at hC
    exact fiber_sum hV C hC.2 (F C)
  rw [Finset.sum_congr rfl h2]
  have hcR : ∀ C ∈ Finset.powersetCard (ℓ * b) (Finset.univ : Finset V),
      Fintype.card (Fin ℓ × Fin b ≃ {v // v ∉ C}) = (ℓ * b).factorial := by
    intro C hC
    rw [Finset.mem_powersetCard] at hC
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by
      rw [card_compl_sub, hV, hC.2]; simp; omega))]
    simp
  have hR : (∑ C ∈ Finset.powersetCard (ℓ * b) (Finset.univ : Finset V),
      (∑ σ, F C σ) / (Fintype.card (Fin ℓ × Fin b ≃ {v // v ∉ C}) : ℝ)) =
      ∑ C ∈ Finset.powersetCard (ℓ * b) (Finset.univ : Finset V),
        (∑ σ, F C σ) / ((ℓ * b).factorial : ℝ) :=
    Finset.sum_congr rfl (fun C hC => by rw [hcR C hC])
  rw [hR]
  have hπ : Fintype.card (AnchSlot ℓ b ≃ V) = (2 * (ℓ * b)).factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hV]; omega))]
    simp; ring_nf
  rw [hπ, Finset.card_powersetCard, Finset.card_univ, hV]
  have hfac : ((2 * (ℓ * b)).factorial : ℝ) =
      ((2 * (ℓ * b)).choose (ℓ * b) : ℝ) * (ℓ * b).factorial * (ℓ * b).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * (ℓ * b)) (k := ℓ * b) (by omega)
    rw [show 2 * (ℓ * b) - ℓ * b = ℓ * b by omega] at this
    exact_mod_cast this.symm
  rw [hfac, ← Finset.mul_sum, ← Finset.sum_div]
  have hf : ((ℓ * b).factorial : ℝ) ≠ 0 := by positivity
  have hc : (((2 * (ℓ * b)).choose (ℓ * b) : ℕ) : ℝ) ≠ 0 := by
    have := Nat.choose_pos (n := 2 * (ℓ * b)) (k := ℓ * b) (by omega); positivity
  field_simp
end WeightedSpectralSketch.LowerBound.CORAux
namespace WeightedSpectralSketch.LowerBound.CORAux
open WeightedSpectralSketch.LowerBound
theorem lev_le_of_inj {ι κ m : Type*} [Fintype ι] [Fintype κ] (φ : ι → κ)
    (hφ : Function.Injective φ) (U : κ → m → ℝ) (v : m → ℝ) (g : ι → ℝ)
    (hg : ∑ i, g i • U (φ i) = v) :
    lev U v ≤ ENNReal.ofReal (∑ i, g i ^ 2) := by
  classical
  let d : κ → ℝ := fun k => ∑ i ∈ Finset.univ.filter (fun i => φ i = k), g i
  have hd : ∀ i, d (φ i) = g i := by
    intro i
    simp only [d]
    rw [Finset.sum_eq_single i]
    · intro j hj hji
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact absurd (hφ hj) hji
    · intro h; simp at h
  have hd0 : ∀ k, k ∉ φ '' (Finset.univ : Finset ι) → d k = 0 := by
    intro k hk
    simp only [d]
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact absurd ⟨i, by simp, hi⟩ hk
  have h1 : ∑ k, d k • U k = v := by
    rw [← hg]
    symm
    apply Finset.sum_of_injOn φ (hφ.injOn) (fun _ _ => Finset.mem_univ _)
    · intro k _ hk; rw [hd0 k hk, zero_smul]
    · intro i _; rw [hd]
  have h2 : ∑ k, d k ^ 2 = ∑ i, g i ^ 2 := by
    symm
    apply Finset.sum_of_injOn φ (hφ.injOn) (fun _ _ => Finset.mem_univ _)
    · intro k _ hk; rw [hd0 k hk]; ring
    · intro i _; rw [hd]
  calc lev U v ≤ ENNReal.ofReal (∑ k, d k ^ 2) := by
        unfold lev
        exact iInf₂_le d h1
    _ = _ := by rw [h2]
theorem halfBlock_ne_zero {ℓ : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ) : halfBlock ℓ ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp only [halfBlock, Fin.val_ofNat, Fin.val_zero] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega
theorem cycDist_pos {ℓ : ℕ} (i j : Fin ℓ) (hij : i ≠ j) : 1 ≤ cycDist ℓ i j := by
  unfold cycDist
  have h1 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have hi := i.2
  have hj := j.2
  have hd : Nat.dist i j < ℓ := by
    unfold Nat.dist; omega
  have hd1 : 1 ≤ Nat.dist i j := by
    unfold Nat.dist; omega
  omega
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem symm_inr_ringLab {ℓ b : ℕ} (π : AnchSlot ℓ b ≃ V) (C : Finset V) (h : anchorSet π = C)
    (u : {v // v ∉ C}) : π.symm u.1 = .inr ((ringLab π C h).symm u) := by
  rw [Equiv.symm_apply_eq]
  have := congrArg Subtype.val ((ringLab π C h).apply_symm_apply u)
  rw [ringLab_apply] at this
  exact this.symm
theorem wt_ring {ℓ b : ℕ} (π : AnchSlot ℓ b ≃ V) (u v : {x // x ∉ anchorSet π})
    (huv : ¬ (s(u, v)).IsDiag) :
    anchBaseWeight ℓ b π (liftEdge (anchorSet π) ⟨s(u, v), huv⟩) =
      slotWeight ℓ b (((2 * ℓ * b : ℕ) : ℝ) ^ 2)
        ((ringLab π (anchorSet π) rfl).symm u) ((ringLab π (anchorSet π) rfl).symm v) := by
  unfold anchBaseWeight liftEdge
  simp only [Sym2.map_mk]
  rw [symm_inr_ringLab π _ rfl u, symm_inr_ringLab π _ rfl v]
  simp [anchSlotWeight]
theorem wt_anchor {ℓ b : ℕ} (π : AnchSlot ℓ b ≃ V) (k : anchorEdges (anchorSet π)) :
    anchBaseWeight ℓ b π k.1 = (((2 * ℓ * b : ℕ) : ℝ) ^ 2) := by
  obtain ⟨⟨e, he⟩, hk⟩ := k
  induction e using Sym2.ind with
  | _ u v =>
    have hu : u ∈ anchorSet π := hk u (Sym2.mem_mk_left u v)
    have hv : v ∈ anchorSet π := hk v (Sym2.mem_mk_right u v)
    rw [mem_anchorSet] at hu hv
    unfold anchBaseWeight
    simp only [Sym2.map_mk]
    rcases h1 : π.symm u with i | p
    · rcases h2 : π.symm v with j | p'
      · simp [anchSlotWeight]
      · rw [h2] at hv; simp at hv
    · rw [h1] at hu; simp at hu
theorem ring_edge_bound {ℓ b : ℕ} (hℓ : 1 ≤ ℓ) (hb : 1 ≤ b) (π : AnchSlot ℓ b ≃ V)
    (e : EdgeSlot {x // x ∉ anchorSet π}) (x : ℝ) :
    anchBaseWeight ℓ b π (liftEdge (anchorSet π) e) ≠ 0 ∧
    (x / anchBaseWeight ℓ b π (liftEdge (anchorSet π) e)) ^ 2 ≤
      x ^ 2 / ((((2 * ℓ * b : ℕ) : ℝ) ^ 2) ^ 2) + 256 * (b : ℝ) ^ 4 / (ℓ : ℝ) ^ 2 *
        (if (e.1.map (blockOf (ringLab π (anchorSet π) rfl))).IsDiag then 0 else
          ((symDist ℓ (e.1.map (blockOf (ringLab π (anchorSet π) rfl))) : ℝ) ^ 8 * x ^ 2)) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ u v =>
    rw [wt_ring π u v he]
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, symDist, Sym2.lift_mk, blockOf]
    have hwint : (0 : ℝ) < (((2 * ℓ * b : ℕ) : ℝ) ^ 2) := by
      have : 0 < 2 * ℓ * b := by positivity
      positivity
    unfold slotWeight
    by_cases hij : ((ringLab π (anchorSet π) rfl).symm u).1 = ((ringLab π (anchorSet π) rfl).symm v).1
    · rw [if_pos hij, if_pos hij]
      refine ⟨hwint.ne', ?_⟩
      rw [div_pow]; simp
    · rw [if_neg hij, if_neg hij]
      have hL := cycDist_pos _ _ hij
      have hLpos : (0 : ℝ) < (cycDist ℓ ((ringLab π (anchorSet π) rfl).symm u).1
          ((ringLab π (anchorSet π) rfl).symm v).1 : ℝ) := by exact_mod_cast hL
      have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
      have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
      refine ⟨by positivity, ?_⟩
      set L : ℝ := (cycDist ℓ ((ringLab π (anchorSet π) rfl).symm u).1
          ((ringLab π (anchorSet π) rfl).symm v).1 : ℝ)
      have h0 : 0 ≤ x ^ 2 / ((((2 * ℓ * b : ℕ) : ℝ) ^ 2) ^ 2) := by positivity
      have heq : (x / ((ℓ : ℝ) / (16 * (b : ℝ) ^ 2) / L ^ 4)) ^ 2 =
          256 * (b : ℝ) ^ 4 / (ℓ : ℝ) ^ 2 * (L ^ 8 * x ^ 2) := by
        field_simp; ring
      rw [heq]; linarith
theorem anchorMat_mulVec {N : ℕ} (A : Matrix (Fin N) (EdgeSlot V) ℝ) (C : Finset V)
    (c : anchorEdges C → ℝ) : anchorMat A C *ᵥ c = ∑ k, c k • Aᵀ k.1 := by
  ext r
  simp [mulVec, dotProduct, anchorMat, Finset.sum_apply, mul_comm]
set_option maxHeartbeats 1000000 in
theorem lev_bound_good {ℓ t s : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ) (π : AnchSlot ℓ (t + s + 1) ≃ V)
    {N : ℕ} (A : Matrix (Fin N) (EdgeSlot V) ℝ) {K : ℕ}
    (B : Matrix (Fin K) (EdgeSlot {v // v ∉ anchorSet π}) ℝ) (T : Matrix (Fin N) (Fin K) ℝ)
    (c : EdgeSlot {v // v ∉ anchorSet π} → anchorEdges (anchorSet π) → ℝ)
    (h1 : ∀ e, AnchorGood A (anchorSet π) (liftEdge (anchorSet π) e).1 →
      Aᵀ (liftEdge (anchorSet π) e) = T *ᵥ Bᵀ e + anchorMat A (anchorSet π) *ᵥ c e ∧
        ∑ k, c e k ^ 2 ≤ 3)
    (h2 : ∀ e, ¬ AnchorGood A (anchorSet π) (liftEdge (anchorSet π) e).1 → Bᵀ e = 0 ∧ c e = 0)
    (f : {e : EdgeSlot {v // v ∉ anchorSet π} //
      e.1 ≠ querySym (ringLab π (anchorSet π) rfl)} → ℝ)
    (hrep : colS B (querySym (ringLab π (anchorSet π) rfl)) = ∑ e, f e • Bᵀ e.1)
    (hf0 : ∀ e, Bᵀ e.1 = 0 → f e = 0)
    (hfn : ∑ e, f e ^ 2 ≤ 2 * (ℓ : ℝ) * (t + s + 1 : ℕ))
    (hcard : Fintype.card {v // v ∉ anchorSet π} = ℓ * (t + s + 1))
    (hAG : AnchorGood A (anchorSet π) (anchQuery π (Fin.last (t + s)) (Fin.last (t + s)))) :
    lev (fun e : {e : EdgeSlot V // e.1 ≠ anchQuery π (Fin.last (t + s)) (Fin.last (t + s))} =>
          anchBaseWeight ℓ (t + s + 1) π e.1 • Aᵀ e.1)
        (colS A (anchQuery π (Fin.last (t + s)) (Fin.last (t + s)))) ≤
      ENNReal.ofReal (1 / ((ℓ : ℝ) * (t + s + 1 : ℕ)) +
        256 * ((t + s + 1 : ℕ) : ℝ) ^ 4 / (ℓ : ℝ) ^ 2 *
        ∑ e : {e : EdgeSlot {v // v ∉ anchorSet π} //
            e.1 ≠ querySym (ringLab π (anchorSet π) rfl)},
          if (e.1.1.map (blockOf (ringLab π (anchorSet π) rfl))).IsDiag then 0 else
            ((symDist ℓ (e.1.1.map (blockOf (ringLab π (anchorSet π) rfl))) : ℝ) ^ 8 *
              f e ^ 2)) := by
  classical
  have hnd : ¬ (querySym (ringLab π (anchorSet π) rfl)).IsDiag := by
    unfold querySym spareX spareY
    rw [Sym2.mk_isDiag_iff]
    intro h
    have := (ringLab π (anchorSet π) rfl).injective h
    simp only [Prod.mk.injEq, and_true] at this
    exact halfBlock_ne_zero hℓ this.symm
  let q' : EdgeSlot {v // v ∉ anchorSet π} := ⟨querySym (ringLab π (anchorSet π) rfl), hnd⟩
  have hlift : (liftEdge (anchorSet π) q').1 = anchQuery π (Fin.last (t + s)) (Fin.last (t + s)) := by
    simp [q', liftEdge, querySym, spareX, spareY, anchQuery, Sym2.map_mk]
  have hAG' : AnchorGood A (anchorSet π) (liftEdge (anchorSet π) q').1 := by rw [hlift]; exact hAG
  let eqv : {e : EdgeSlot {v // v ∉ anchorSet π} // e ≠ q'} ≃
      {e : EdgeSlot {v // v ∉ anchorSet π} // e.1 ≠ querySym (ringLab π (anchorSet π) rfl)} :=
    Equiv.subtypeEquivRight (fun e => not_congr Subtype.ext_iff)
  let f' : {e : EdgeSlot {v // v ∉ anchorSet π} // e ≠ q'} → ℝ := fun e => f (eqv e)
  have hBq : Bᵀ q' = ∑ e, f' e • Bᵀ e.1 := by
    have : colS B (querySym (ringLab π (anchorSet π) rfl)) = Bᵀ q' := by
      unfold colS; rw [dif_neg hnd]
    rw [← this, hrep]
    exact (Equiv.sum_comp eqv (fun y => f y • Bᵀ y.1)).symm
  have hf0' : ∀ e, Bᵀ e.1 = 0 → f' e = 0 := fun e he => hf0 (eqv e) he
  obtain ⟨c', hA, hc'⟩ := lifting A (anchorSet π) B T c h1 h2 q' hAG' f' hBq hf0'
  have hcol : colS A (anchQuery π (Fin.last (t + s)) (Fin.last (t + s))) =
      Aᵀ (liftEdge (anchorSet π) q') := by
    rw [← hlift]; unfold colS; rw [dif_neg (liftEdge (anchorSet π) q').2]
  have hinj : Function.Injective (liftEdge (anchorSet π)) := by
    intro e e' h
    apply Subtype.ext
    exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)
  obtain ⟨wint, hwint⟩ : ∃ w : ℝ, w = (((2 * ℓ * (t + s + 1) : ℕ) : ℝ) ^ 2) := ⟨_, rfl⟩
  have hwpos : 0 < wint := by
    have : 0 < 2 * ℓ * (t + s + 1) := by positivity
    rw [hwint]; positivity
  let φ : ({e : EdgeSlot {v // v ∉ anchorSet π} // e ≠ q'} ⊕ anchorEdges (anchorSet π)) →
      {e : EdgeSlot V // e.1 ≠ anchQuery π (Fin.last (t + s)) (Fin.last (t + s))} :=
    Sum.elim
      (fun e => ⟨liftEdge (anchorSet π) e.1, by
        rw [← hlift]; intro h; exact e.2 (hinj (Subtype.ext h))⟩)
      (fun k => ⟨k.1, by
        intro h
        have := k.2 (π (.inr (0, Fin.last (t + s)))) (by
          rw [h]; exact Sym2.mem_mk_left _ _)
        exact inr_not_mem_anchorSet π _ this⟩)
  have hφ : Function.Injective φ := by
    rintro (e | k) (e' | k') h
    · have := congrArg Subtype.val h
      simp only [φ, Sum.elim_inl] at this
      rw [Subtype.ext (hinj this)]
    · exfalso
      have := congrArg Subtype.val h
      simp only [φ, Sum.elim_inl, Sum.elim_inr] at this
      have hu := Sym2.out_fst_mem e.1.1
      have hmem : (e.1.1.out.1 : V) ∈ k'.1.1 := by
        rw [← this]; exact Sym2.mem_map.2 ⟨_, hu, rfl⟩
      exact e.1.1.out.1.2 (k'.2 _ hmem)
    · exfalso
      have := congrArg Subtype.val h
      simp only [φ, Sum.elim_inl, Sum.elim_inr] at this
      have hu := Sym2.out_fst_mem e'.1.1
      have hmem : (e'.1.1.out.1 : V) ∈ k.1.1 := by
        rw [this]; exact Sym2.mem_map.2 ⟨_, hu, rfl⟩
      exact e'.1.1.out.1.2 (k.2 _ hmem)
    · have := congrArg Subtype.val h
      simp only [φ, Sum.elim_inr] at this
      rw [Subtype.ext this]
  let g : ({e : EdgeSlot {v // v ∉ anchorSet π} // e ≠ q'} ⊕ anchorEdges (anchorSet π)) → ℝ :=
    Sum.elim (fun e => f' e / anchBaseWeight ℓ (t + s + 1) π (liftEdge (anchorSet π) e.1))
      (fun k => c' k / wint)
  have hwne : ∀ e : EdgeSlot {v // v ∉ anchorSet π},
      anchBaseWeight ℓ (t + s + 1) π (liftEdge (anchorSet π) e) ≠ 0 :=
    fun e => (ring_edge_bound (by omega) (by omega) π e 0).1
  have hg : ∑ i, g i • (fun e : {e : EdgeSlot V // e.1 ≠ anchQuery π (Fin.last (t + s))
      (Fin.last (t + s))} => anchBaseWeight ℓ (t + s + 1) π e.1 • Aᵀ e.1) (φ i) =
      colS A (anchQuery π (Fin.last (t + s)) (Fin.last (t + s))) := by
    rw [hcol, hA, anchorMat_mulVec, Fintype.sum_sum_type]
    congr 1
    · apply Finset.sum_congr rfl
      intro e _
      simp only [g, φ, Sum.elim_inl, smul_smul]
      rw [div_mul_cancel₀ _ (hwne e.1)]
    · apply Finset.sum_congr rfl
      intro k _
      simp only [g, φ, Sum.elim_inr, smul_smul]
      rw [wt_anchor π k, ← hwint, div_mul_cancel₀ _ hwpos.ne']
  refine (lev_le_of_inj φ hφ _ _ g hg).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Fintype.sum_sum_type]
  simp only [g, Sum.elim_inl, Sum.elim_inr]
  have hring : ∀ e : {e : EdgeSlot {v // v ∉ anchorSet π} // e ≠ q'},
      (f' e / anchBaseWeight ℓ (t + s + 1) π (liftEdge (anchorSet π) e.1)) ^ 2 ≤
        f' e ^ 2 / wint ^ 2 + 256 * ((t + s + 1 : ℕ) : ℝ) ^ 4 / (ℓ : ℝ) ^ 2 *
          (if (e.1.1.map (blockOf (ringLab π (anchorSet π) rfl))).IsDiag then 0 else
            ((symDist ℓ (e.1.1.map (blockOf (ringLab π (anchorSet π) rfl))) : ℝ) ^ 8 *
              f' e ^ 2)) :=
    fun e => by rw [hwint]; exact (ring_edge_bound (by omega) (by omega) π e.1 (f' e)).2
  have hsum1 := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => hring e)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hsum1
  have hre1 : ∑ e, f' e ^ 2 = ∑ e, f e ^ 2 := Equiv.sum_comp eqv (fun y => f y ^ 2)
  have hre2 : (∑ e : {e : EdgeSlot {v // v ∉ anchorSet π} // e ≠ q'},
      (if (e.1.1.map (blockOf (ringLab π (anchorSet π) rfl))).IsDiag then 0 else
            ((symDist ℓ (e.1.1.map (blockOf (ringLab π (anchorSet π) rfl))) : ℝ) ^ 8 *
              f' e ^ 2))) =
      ∑ e : {e : EdgeSlot {v // v ∉ anchorSet π} //
            e.1 ≠ querySym (ringLab π (anchorSet π) rfl)},
          if (e.1.1.map (blockOf (ringLab π (anchorSet π) rfl))).IsDiag then 0 else
            ((symDist ℓ (e.1.1.map (blockOf (ringLab π (anchorSet π) rfl))) : ℝ) ^ 8 *
              f e ^ 2) :=
    Equiv.sum_comp eqv (fun y => if (y.1.1.map (blockOf (ringLab π (anchorSet π) rfl))).IsDiag
      then 0 else ((symDist ℓ (y.1.1.map (blockOf (ringLab π (anchorSet π) rfl))) : ℝ) ^ 8 *
              f y ^ 2))
  rw [hre1, hre2] at hsum1
  have hsum2 : ∑ k, (c' k / wint) ^ 2 = (∑ k, c' k ^ 2) / wint ^ 2 := by
    rw [Finset.sum_div]; congr 1; ext k; rw [div_pow]
  rw [hsum2]
  rw [hcard, hre1] at hc'
  set M : ℝ := (ℓ : ℝ) * ((t + s + 1 : ℕ) : ℝ) with hM
  have hM2 : 2 ≤ M := by
    have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    have : (1 : ℝ) ≤ ((t + s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t + s + 1)
    rw [hM]; nlinarith
  have hwM : wint = (2 * M) ^ 2 := by rw [hwint, hM]; push_cast; ring
  have hcardM : ((ℓ * (t + s + 1) : ℕ) : ℝ) = M := by rw [hM]; push_cast; ring
  rw [hcardM] at hc'
  have hfn' : ∑ e, f e ^ 2 ≤ 2 * M := by rw [hM]; linarith
  have hSc : ∑ k, c' k ^ 2 ≤ 6 * (1 + M ^ 2 * (2 * M)) := by
    have : M ^ 2 * ∑ e, f e ^ 2 ≤ M ^ 2 * (2 * M) := by
      apply mul_le_mul_of_nonneg_left hfn' (by positivity)
    linarith
  have hfin : (∑ e, f e ^ 2) / wint ^ 2 + (∑ k, c' k ^ 2) / wint ^ 2 ≤ 1 / M := by
    rw [← add_div, hwM, div_le_div_iff₀ (by positivity) (by positivity)]
    have hM0 : 0 ≤ M := by linarith
    have hsum : (∑ e, f e ^ 2 + ∑ k, c' k ^ 2) * M ≤ (2 * M + 6 * (1 + M ^ 2 * (2 * M))) * M :=
      mul_le_mul_of_nonneg_right (by linarith) hM0
    have hM22 : 2 * M ≤ M ^ 2 := by nlinarith
    have hM4 : 4 * M ^ 2 ≤ M ^ 4 := by nlinarith
    nlinarith
  linarith
end WeightedSpectralSketch.LowerBound.CORAux
namespace WeightedSpectralSketch.LowerBound.CORAux
open WeightedSpectralSketch.LowerBound
theorem avg_add' {S : Type*} [Fintype S] (f g : S → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  unfold avg; rw [Finset.sum_add_distrib, add_div]
theorem avg_mono {S : Type*} [Fintype S] {f g : S → ℝ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (by positivity)
theorem avg_const' {S : Type*} [Fintype S] [Nonempty S] (c : ℝ) : avg (fun _ : S => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card S : ℝ) ≠ 0 := by have := Fintype.card_pos (α := S); positivity
  field_simp
theorem avg_mul' {S : Type*} [Fintype S] (c : ℝ) (f : S → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  unfold avg; rw [← Finset.mul_sum, mul_div_assoc]
theorem avg_ind {S : Type*} [Fintype S] (P : S → Prop) [DecidablePred P] :
    avg (fun x => if P x then (1 : ℝ) else 0) = prob P := by
  classical
  unfold avg prob
  rw [Finset.sum_boole]
  congr 2
  all_goals first | rfl | (congr 1; ext x; simp) | simp | (norm_cast; congr 1; ext x; simp)
theorem avg_ind_compl {S : Type*} [Fintype S] [Nonempty S] (P : S → Prop) [DecidablePred P] :
    avg (fun x => if P x then (0 : ℝ) else 1) = 1 - prob P := by
  have h := avg_add' (fun x => if P x then (1 : ℝ) else 0) (fun x => if P x then (0 : ℝ) else 1)
  have h1 : (fun x => (if P x then (1 : ℝ) else 0) + (if P x then (0 : ℝ) else 1)) =
      fun _ => (1 : ℝ) := by
    funext x; split_ifs <;> simp
  rw [h1, avg_const', avg_ind] at h
  linarith
theorem avg_cond_le {S : Type*} [Fintype S] (E : S → Prop) [DecidablePred E] (c : S → ℝ)
    (hc : ∀ x, 0 ≤ c x) (B : ℝ) (hB : condAvg E c ≤ B) :
    avg (fun x => if E x then c x else 0) ≤ B := by
  unfold avg
  rw [← Finset.sum_filter]
  have hB' : (∑ x ∈ Finset.univ.filter E, c x) / ((Finset.univ.filter E).card : ℝ) ≤ B := by
    have e : condAvg E c =
        (∑ x ∈ Finset.univ.filter E, c x) / ((Finset.univ.filter E).card : ℝ) := by
      first
        | (unfold condAvg; congr; done)
        | (unfold condAvg; simp only [Finset.filter_congr_decidable]; done)
        | (unfold condAvg; congr 1 <;> congr 1 <;> ext <;> simp; done)
        | (unfold condAvg; convert rfl)
    rw [← e]; exact hB
  have hS : 0 ≤ ∑ x ∈ Finset.univ.filter E, c x := Finset.sum_nonneg (fun x _ => hc x)
  have hcard : (Finset.univ.filter E).card ≤ Fintype.card S := by
    rw [← Finset.card_univ]; exact Finset.card_filter_le _ _
  rcases Nat.eq_zero_or_pos (Finset.univ.filter E).card with h0 | hpos
  · have hz : (∑ x ∈ Finset.univ.filter E, c x) = 0 := by
      rw [Finset.card_eq_zero.1 h0, Finset.sum_empty]
    rw [hz, zero_div] at hB' ⊢
    exact hB'
  · refine le_trans ?_ hB'
    exact div_le_div_of_nonneg_left hS (by exact_mod_cast hpos) (by exact_mod_cast hcard)
theorem prob_not {S : Type*} [Fintype S] [Nonempty S] (P : S → Prop) :
    prob (fun x => ¬ P x) = 1 - prob P := by
  classical
  rw [← avg_ind, ← avg_ind_compl]
  congr 1; funext x; by_cases h : P x <;> simp [h]
theorem toReal_min_le_one (x : ℝ≥0∞) : (min 1 x).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)
theorem toReal_min_nonneg (x : ℝ≥0∞) : 0 ≤ (min 1 x).toReal := ENNReal.toReal_nonneg
variable {V : Type*} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 4000000 in
theorem core_main {t ℓ b : ℕ} [NeZero ℓ] (ht : 0 < t) (hb : b = t + 10 ^ 8 * t + 1)
    (hℓ : ℓ = 10 ^ 7 * b ^ 4)
    (hV : Fintype.card V = 2 * (ℓ * b)) (jx jy : Fin b) (hjx : (jx : ℕ) = b - 1)
    (hjy : (jy : ℕ) = b - 1) {N : ℕ} (A : Matrix (Fin N) (EdgeSlot V) ℝ)
    (hN : (N : ℝ) ≤ (2 * (ℓ * b) : ℕ) * (t : ℝ) / 10 ^ 12) :
    avg (fun π : AnchSlot ℓ b ≃ V =>
      (min 1 (lev (fun e : {e : EdgeSlot V // e.1 ≠ anchQuery π jx jy} =>
          anchBaseWeight ℓ b π e.1 • Aᵀ e.1)
        (colS A (anchQuery π jx jy)))).toReal) < 1 / 100 := by
  classical
  subst hb
  have hjx' : jx = Fin.last _ := Fin.ext (by simp [hjx])
  have hjy' : jy = Fin.last _ := Fin.ext (by simp [hjy])
  subst hjx' hjy'
  have hb2 : 2 ≤ t + 10 ^ 8 * t + 1 := by omega
  have hℓ10 : 10 ≤ ℓ := by
    have h1 : 1 ≤ (t + 10 ^ 8 * t + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    rw [hℓ]
    calc 10 ≤ 10 ^ 7 := by norm_num
      _ ≤ 10 ^ 7 * (t + 10 ^ 8 * t + 1) ^ 4 := Nat.le_mul_of_pos_right _ h1
  have hℓe : Even ℓ := by
    rw [hℓ]; exact ⟨5 * 10 ^ 6 * (t + 10 ^ 8 * t + 1) ^ 4, by ring⟩
  have hNe : Nonempty (AnchSlot ℓ (t + 10 ^ 8 * t + 1) ≃ V) :=
    ⟨Fintype.equivOfCardEq (by simp [hV]; omega)⟩
  choose Bm Tm cm hInc hgood hbad using fun C : Finset V => anchor_decomposition A C
  have key : ∀ C : Finset V, ∃ (E : (Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ {v // v ∉ C}) → Prop)
      (f : ∀ σ : Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ {v // v ∉ C},
        {e : EdgeSlot {v // v ∉ C} // e.1 ≠ querySym σ} → ℝ),
      C.card = ℓ * (t + 10 ^ 8 * t + 1) →
      (KDim A C : ℝ) ≤ (ℓ : ℝ) * (t + 10 ^ 8 * t + 1 : ℕ) * t / 10 ^ 9 →
        999 / 1000 ≤ prob E ∧
        (∀ σ, E σ → colS (Bm C) (querySym σ) = ∑ e, f σ e • (Bm C)ᵀ e.1) ∧
        (∀ σ e, (Bm C)ᵀ e.1 = 0 → f σ e = 0) ∧
        (∀ σ, ∑ e, f σ e ^ 2 ≤ 2 * (ℓ : ℝ) * (t + 10 ^ 8 * t + 1 : ℕ)) ∧
        condAvg E (fun σ => ∑ e : {e : EdgeSlot {v // v ∉ C} // e.1 ≠ querySym σ},
          if (e.1.1.map (blockOf σ)).IsDiag then 0 else
          ((symDist ℓ (e.1.1.map (blockOf σ)) : ℝ) ^ 8 * f σ e ^ 2)) ≤ 25 * ℓ := by
    intro C
    by_cases hC : C.card = ℓ * (t + 10 ^ 8 * t + 1) ∧
        (KDim A C : ℝ) ≤ (ℓ : ℝ) * (t + 10 ^ 8 * t + 1 : ℕ) * t / 10 ^ 9
    · have hR : Fintype.card {v // v ∉ C} = ℓ * (t + 10 ^ 8 * t + 1) := by
        rw [card_compl_sub, hV, hC.1]; omega
      obtain ⟨E, f, h1, -, h3, h4, h5, h6⟩ :=
        query_representation hℓ10 hℓe ht hR (Bm C) (hInc C) hC.2
      exact ⟨E, f, fun _ _ => ⟨h1, h3, h4, h5, h6⟩⟩
    · exact ⟨fun _ => False, fun _ _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hC⟩
  choose E f hEf using key
  set bR : ℝ := ((t + 10 ^ 8 * t + 1 : ℕ) : ℝ) with hbR
  set κ : ℝ := 256 * bR ^ 4 / (ℓ : ℝ) ^ 2 with hκ
  set thr : ℝ := (ℓ : ℝ) * bR * t / 10 ^ 9 with hthr
  let small : Finset V → Prop := fun C => (KDim A C : ℝ) ≤ thr
  let cost : (C : Finset V) → (Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ {v // v ∉ C}) → ℝ :=
    fun C σ => ∑ e : {e : EdgeSlot {v // v ∉ C} // e.1 ≠ querySym σ},
      if (e.1.1.map (blockOf σ)).IsDiag then 0 else
      ((symDist ℓ (e.1.1.map (blockOf σ)) : ℝ) ^ 8 * f C σ e ^ 2)
  have hcost0 : ∀ C σ, 0 ≤ cost C σ := by
    intro C σ
    apply Finset.sum_nonneg
    intro e _
    split_ifs
    · exact le_refl _
    · positivity
  let F : (C : Finset V) → (Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ {v // v ∉ C}) → ℝ :=
    fun C σ => ((if small C then 0 else 1) + (if small C ∧ ¬ E C σ then 1 else 0)) +
      κ * (if small C ∧ E C σ then cost C σ else 0)
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hpt : ∀ π : AnchSlot ℓ (t + 10 ^ 8 * t + 1) ≃ V,
      (min 1 (lev (fun e : {e : EdgeSlot V // e.1 ≠ anchQuery π (Fin.last _) (Fin.last _)} =>
          anchBaseWeight ℓ (t + 10 ^ 8 * t + 1) π e.1 • Aᵀ e.1)
        (colS A (anchQuery π (Fin.last _) (Fin.last _))))).toReal ≤
      ((if AnchorGood A (anchorSet π) (anchQuery π (Fin.last _) (Fin.last _)) then 0 else 1) +
        F (anchorSet π) (ringLab π (anchorSet π) rfl)) + 1 / ((ℓ : ℝ) * bR) := by
    intro π
    have hm0 : 0 ≤ 1 / ((ℓ : ℝ) * bR) := by positivity
    have hg1 := toReal_min_le_one (lev (fun e : {e : EdgeSlot V // e.1 ≠ anchQuery π
      (Fin.last _) (Fin.last _)} => anchBaseWeight ℓ (t + 10 ^ 8 * t + 1) π e.1 • Aᵀ e.1)
        (colS A (anchQuery π (Fin.last _) (Fin.last _))))
    have hF0 : 0 ≤ F (anchorSet π) (ringLab π (anchorSet π) rfl) := by
      simp only [F]
      have := hcost0 (anchorSet π) (ringLab π (anchorSet π) rfl)
      have h1 : 0 ≤ (if small (anchorSet π) then (0 : ℝ) else 1) := by split_ifs <;> norm_num
      have h2 : 0 ≤ (if small (anchorSet π) ∧ ¬ E (anchorSet π) (ringLab π (anchorSet π) rfl)
        then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have h3 : 0 ≤ (if small (anchorSet π) ∧ E (anchorSet π) (ringLab π (anchorSet π) rfl)
        then cost (anchorSet π) (ringLab π (anchorSet π) rfl) else 0) := by
        split_ifs <;> linarith
      have := mul_nonneg hκ0 h3
      linarith
    have hc0 := hcost0 (anchorSet π) (ringLab π (anchorSet π) rfl)
    by_cases hAG : AnchorGood A (anchorSet π) (anchQuery π (Fin.last _) (Fin.last _))
    · rw [if_pos hAG]
      by_cases hs : small (anchorSet π)
      · by_cases hE : E (anchorSet π) (ringLab π (anchorSet π) rfl)
        · have hcardC := card_anchorSet π
          obtain ⟨-, hrep, hf0, hfn, -⟩ := hEf (anchorSet π) hcardC hs
          have hR : Fintype.card {v // v ∉ anchorSet π} = ℓ * (t + 10 ^ 8 * t + 1) := by
            rw [card_compl_sub, hV, hcardC]; omega
          have hlev := lev_bound_good (t := t) (s := 10 ^ 8 * t) (by omega) π A
            (Bm (anchorSet π)) (Tm (anchorSet π)) (cm (anchorSet π)) (hgood (anchorSet π))
            (hbad (anchorSet π)) (f (anchorSet π) (ringLab π (anchorSet π) rfl))
            (hrep _ hE) (hf0 _) (hfn _) hR hAG
          have hle := ENNReal.toReal_le_of_le_ofReal
            (add_nonneg (by positivity) (mul_nonneg (by positivity) hc0))
            ((min_le_right (1 : ℝ≥0∞) _).trans hlev)
          have hFeq : F (anchorSet π) (ringLab π (anchorSet π) rfl) =
              κ * cost (anchorSet π) (ringLab π (anchorSet π) rfl) := by
            simp only [F, hs, hE, true_and, not_true_eq_false, and_false, if_true, if_false,
              ↓reduceIte]
            ring
          rw [hFeq]
          have h1 : (1 / ((ℓ : ℝ) * ((t + 10 ^ 8 * t + 1 : ℕ) : ℝ))) = 1 / ((ℓ : ℝ) * bR) := by
            rw [hbR]
          have h2 : 256 * ((t + 10 ^ 8 * t + 1 : ℕ) : ℝ) ^ 4 / (ℓ : ℝ) ^ 2 = κ := by
            rw [hκ, hbR]
          rw [h1, h2] at hle
          exact le_trans hle (by linarith)
        · have hFge : 1 ≤ F (anchorSet π) (ringLab π (anchorSet π) rfl) := by
            simp only [F, hs, hE, true_and, not_false_eq_true, and_false, and_true, if_true,
              if_false, ↓reduceIte]
            linarith
          linarith
      · have hFge : 1 ≤ F (anchorSet π) (ringLab π (anchorSet π) rfl) := by
          simp only [F, hs, false_and, if_true, if_false, ↓reduceIte]
          linarith
        linarith
    · rw [if_neg hAG]; linarith
  have hstep1 := avg_mono hpt
  rw [avg_add', avg_add', avg_const', avg_ind_compl, avg_decomp hV F] at hstep1
  have hAGp := anchor_good_prob (ℓ := ℓ) (b := t + 10 ^ 8 * t + 1) hb2 (by omega) hℓe hV
    (Fin.last _) (Fin.last _) A
  have hAGp' : 1 - prob (fun π : AnchSlot ℓ (t + 10 ^ 8 * t + 1) ≃ V =>
      AnchorGood A (anchorSet π) (anchQuery π (Fin.last _) (Fin.last _))) ≤
      2 * (N : ℝ) / ((ℓ * (t + 10 ^ 8 * t + 1) + 2).choose 2 : ℕ) := by
    have hpn := prob_not (fun π : AnchSlot ℓ (t + 10 ^ 8 * t + 1) ≃ V =>
      AnchorGood A (anchorSet π) (anchQuery π (Fin.last _) (Fin.last _)))
    linarith [hpn, hAGp]
  have hC : ∀ C ∈ Finset.powersetCard (ℓ * (t + 10 ^ 8 * t + 1)) (Finset.univ : Finset V),
      avg (F C) ≤ (if small C then 0 else 1) + 1 / 1000 + κ * (25 * ℓ) := by
    intro C hCm
    rw [Finset.mem_powersetCard] at hCm
    have hRne : Nonempty (Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ {v // v ∉ C}) :=
      ⟨Fintype.equivOfCardEq (by rw [card_compl_sub, hV, hCm.2]; simp; omega)⟩
    simp only [F]
    rw [avg_add', avg_add', avg_const', avg_mul']
    by_cases hs : small C
    · obtain ⟨hpE, -, -, -, hcE⟩ := hEf C hCm.2 hs
      have e1 : avg (fun σ : Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ {v // v ∉ C} =>
          if small C ∧ ¬ E C σ then (1 : ℝ) else 0) ≤ 1 / 1000 := by
        have : (fun σ : Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ {v // v ∉ C} =>
            if small C ∧ ¬ E C σ then (1 : ℝ) else 0) = fun σ => if E C σ then 0 else 1 := by
          funext σ; by_cases h : E C σ <;> simp [h, hs]
        rw [this, avg_ind_compl]; linarith
      have e2 : avg (fun σ : Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ {v // v ∉ C} =>
          if small C ∧ E C σ then cost C σ else 0) ≤ 25 * ℓ := by
        have : (fun σ : Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ {v // v ∉ C} =>
            if small C ∧ E C σ then cost C σ else 0) = fun σ => if E C σ then cost C σ else 0 := by
          funext σ; by_cases h : E C σ <;> simp [h, hs]
        rw [this]
        exact avg_cond_le (E C) (cost C) (hcost0 C) _ hcE
      rw [if_pos hs]
      have := mul_le_mul_of_nonneg_left e2 hκ0
      linarith
    · have e1 : (fun σ : Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ {v // v ∉ C} =>
          if small C ∧ ¬ E C σ then (1 : ℝ) else 0) = fun _ => 0 := by
        funext σ; simp [hs]
      have e2 : (fun σ : Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ {v // v ∉ C} =>
          if small C ∧ E C σ then cost C σ else 0) = fun _ => 0 := by
        funext σ; simp [hs]
      rw [e1, e2, avg_const', if_neg hs]
      have : (0 : ℝ) ≤ κ * (25 * ℓ) := by positivity
      linarith
  have hpC : 0 < (Finset.powersetCard (ℓ * (t + 10 ^ 8 * t + 1)) (Finset.univ : Finset V)).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, hV]
    exact Nat.choose_pos (by omega)
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hbR1 : bR = t + 10 ^ 8 * t + 1 := by rw [hbR]; push_cast; ring
  have hℓR : (ℓ : ℝ) = 10 ^ 7 * bR ^ 4 := by rw [hℓ, hbR]; push_cast; ring
  have hbRpos : (10 : ℝ) ^ 8 + 2 ≤ bR := by rw [hbR1]; nlinarith
  have hℓpos : (0 : ℝ) < ℓ := by rw [hℓR]; positivity
  have hthr0 : 0 < thr := by rw [hthr]; have : (0:ℝ) < bR := by linarith
                             positivity
  have hEID := expected_incidence_dim (ℓ := ℓ) (b := t + 10 ^ 8 * t + 1) hV A
  have hsumC : (∑ C ∈ Finset.powersetCard (ℓ * (t + 10 ^ 8 * t + 1)) (Finset.univ : Finset V),
        avg (F C)) /
      (Finset.powersetCard (ℓ * (t + 10 ^ 8 * t + 1)) (Finset.univ : Finset V)).card ≤
      4 * N / thr + 1 / 1000 + κ * (25 * ℓ) := by
    have hpCR : (0 : ℝ) < (Finset.powersetCard (ℓ * (t + 10 ^ 8 * t + 1))
        (Finset.univ : Finset V)).card := by exact_mod_cast hpC
    rw [div_le_iff₀ hpCR]
    have h1 := Finset.sum_le_sum hC
    have h2 : ∀ C ∈ Finset.powersetCard (ℓ * (t + 10 ^ 8 * t + 1)) (Finset.univ : Finset V),
        (if small C then (0 : ℝ) else 1) + 1 / 1000 + κ * (25 * ℓ) ≤
          (KDim A C : ℝ) / thr + (1 / 1000 + κ * (25 * ℓ)) := by
      intro C _
      by_cases hs : small C
      · rw [if_pos hs]
        have : 0 ≤ (KDim A C : ℝ) / thr := by positivity
        linarith
      · rw [if_neg hs]
        have : 1 ≤ (KDim A C : ℝ) / thr := by
          rw [le_div_iff₀ hthr0]; simp only [small, not_le] at hs; linarith
        linarith
    have h3 := le_trans h1 (Finset.sum_le_sum h2)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div] at h3
    rw [div_le_iff₀ hpCR] at hEID
    have h4 : (∑ C ∈ Finset.powersetCard (ℓ * (t + 10 ^ 8 * t + 1)) (Finset.univ : Finset V),
        (KDim A C : ℝ)) / thr ≤ 4 * N * (Finset.powersetCard (ℓ * (t + 10 ^ 8 * t + 1))
          (Finset.univ : Finset V)).card / thr := by
      apply div_le_div_of_nonneg_right hEID hthr0.le
    have : 4 * (N : ℝ) * (Finset.powersetCard (ℓ * (t + 10 ^ 8 * t + 1))
          (Finset.univ : Finset V)).card / thr =
        4 * N / thr * (Finset.powersetCard (ℓ * (t + 10 ^ 8 * t + 1))
          (Finset.univ : Finset V)).card := by ring
    have h5 : (∑ C ∈ Finset.powersetCard (ℓ * (t + 10 ^ 8 * t + 1)) (Finset.univ : Finset V),
        (KDim A C : ℝ)) / thr ≤ 4 * N / thr * (Finset.powersetCard (ℓ * (t + 10 ^ 8 * t + 1))
          (Finset.univ : Finset V)).card := by rw [← this]; exact h4
    linarith [h3, h5]
  set m : ℝ := (ℓ : ℝ) * bR with hm
  have hmb : bR ≤ m := by
    rw [hm]; have : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
    have : 0 ≤ bR := by linarith
    nlinarith
  have htb : (t : ℝ) ≤ bR := by rw [hbR1]; nlinarith
  have hNm : (N : ℝ) ≤ 2 * m * t / 10 ^ 12 := by
    have hc2 : ((2 * (ℓ * (t + 10 ^ 8 * t + 1)) : ℕ) : ℝ) = 2 * m := by
      rw [hm, hbR1]; push_cast; ring
    rw [hc2] at hN; exact hN
  have hT1 : 4 * N / thr ≤ 8 / 1000 := by
    rw [div_le_iff₀ hthr0, hthr]
    have : 0 ≤ (N : ℝ) := by positivity
    nlinarith
  have hT2 : 2 * (N : ℝ) / ((ℓ * (t + 10 ^ 8 * t + 1) + 2).choose 2 : ℕ) ≤ 8 / 10 ^ 12 := by
    rw [Nat.cast_choose_two]
    have hmc : ((ℓ * (t + 10 ^ 8 * t + 1) + 2 : ℕ) : ℝ) = m + 2 := by
      rw [hm, hbR]; push_cast; ring
    rw [hmc]
    have hm1 : (10 : ℝ) ^ 8 ≤ m := by linarith
    rw [div_le_iff₀ (by nlinarith)]
    have : 0 ≤ (N : ℝ) := by positivity
    have h5 : (N : ℝ) ≤ 2 * m * m / 10 ^ 12 := by
      refine hNm.trans ?_
      have : (t : ℝ) ≤ m := htb.trans hmb
      have : 0 ≤ m := by linarith
      apply div_le_div_of_nonneg_right _ (by norm_num)
      nlinarith
    nlinarith
  have hT3 : 1 / m ≤ 1 / 10 ^ 8 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have hT4 : κ * (25 * ℓ) = 6400 / 10 ^ 7 := by
    have hb0 : bR ≠ 0 := by linarith
    rw [hκ, hℓR]; field_simp; ring
  have hfinal := hstep1
  linarith
end WeightedSpectralSketch.LowerBound.CORAux
open WeightedSpectralSketch.LowerBound in
theorem solution {t ℓ b : ℕ} [NeZero ℓ] (ht : 0 < t) (hb : b = t + 10 ^ 8 * t + 1)
    (hℓ : ℓ = 10 ^ 7 * b ^ 4) {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 2 * (ℓ * b)) (jx jy : Fin b) (hjx : (jx : ℕ) = b - 1)
    (hjy : (jy : ℕ) = b - 1) {N : ℕ} (A : Matrix (Fin N) (EdgeSlot V) ℝ)
    (hN : (N : ℝ) ≤ (2 * (ℓ * b) : ℕ) * (t : ℝ) / 10 ^ 12) :
    avg (fun π : AnchSlot ℓ b ≃ V =>
      (min 1 (lev (fun e : {e : EdgeSlot V // e.1 ≠ anchQuery π jx jy} =>
          anchBaseWeight ℓ b π e.1 • Aᵀ e.1)
        (colS A (anchQuery π jx jy)))).toReal) < 1 / 100 :=
  WeightedSpectralSketch.LowerBound.CORAux.core_main ht hb hℓ hV jx jy hjx hjy A hN
