-- Prove2me | solution 1 for GraphTensorCP.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:28:19.409834+00:00
-- url     : https://prove2.me/submissions/fa6726fd-94e7-41c8-8366-fa8afa6286da

import Mathlib
import Definitions.hex_70.hex_e3.Def_GraphTensorCP_IsDimMatrix
import Definitions.hex_8a.hex_f8.Def_GraphTensorCP_wt
import Definitions.hex_06.hex_92.Def_GraphTensorCP_maxCut
import Definitions.hex_95.hex_78.Def_mme_flattening

universe u

open GraphTensorCP

namespace P2M_2ee797d2

open PiTensorProduct TensorProduct MME Module

section Combinatorics

variable {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℕ) (σ : MME.Split (Fin n))

abbrev Lab := (i : Fin n) → (j : Fin n) → Fin (Q i j)
abbrev RS := (i : σ.S) → (j : Fin n) → Fin (Q i j)
abbrev RSc := (i : MME.Sc σ) → (j : Fin n) → Fin (Q i j)
abbrev Pat := (a : σ.S) → (b : MME.Sc σ) → Fin (Q a b)

instance : Fintype (RS Q σ) := inferInstance
instance : Fintype (RSc Q σ) := inferInstance
instance : Fintype (Pat Q σ) := inferInstance

variable {Q σ}

def restrS (lab : Lab Q) : RS Q σ := fun i => lab i
def restrSc (lab : Lab Q) : RSc Q σ := fun i => lab i

lemma mem_Sc {i : Fin n} (h : i ∉ σ.S) : i ∈ MME.Sc σ := Finset.mem_compl.mpr h

lemma not_mem_S {i : Fin n} (h : i ∈ MME.Sc σ) : i ∉ σ.S := Finset.mem_compl.mp h

def merge (r : RS Q σ) (c : RSc Q σ) : Lab Q := fun i =>
  if h : i ∈ σ.S then r ⟨i, h⟩ else c ⟨i, mem_Sc h⟩

def symS (r : RS Q σ) : Prop := ∀ a b : σ.S, (r a b : ℕ) = r b a
def symSc (c : RSc Q σ) : Prop := ∀ a b : MME.Sc σ, (c a b : ℕ) = c b a

def pat (r : RS Q σ) : Pat Q σ := fun a b => r a b

def inC (p : Pat Q σ) (c : RSc Q σ) : Prop :=
  symSc c ∧ ∀ (a : σ.S) (b : MME.Sc σ), (c b a : ℕ) = (p a b : ℕ)

lemma merge_S (r : RS Q σ) (c : RSc Q σ) (i : σ.S) : merge r c i = r i := by
  simp [merge, i.2]

lemma merge_Sc (r : RS Q σ) (c : RSc Q σ) (i : MME.Sc σ) : merge r c i = c i := by
  simp [merge, not_mem_S i.2]

lemma eq_merge_iff (lab : Lab Q) (r : RS Q σ) (c : RSc Q σ) :
    lab = merge r c ↔ restrS lab = r ∧ restrSc lab = c := by
  constructor
  · rintro rfl
    refine ⟨funext fun i => merge_S r c i, funext fun i => merge_Sc r c i⟩
  · rintro ⟨h1, h2⟩
    funext i
    by_cases h : i ∈ σ.S
    · have := congrFun h1 ⟨i, h⟩
      simp only [restrS] at this
      rw [this]; simp [merge, h]
    · have := congrFun h2 ⟨i, mem_Sc h⟩
      simp only [restrSc] at this
      rw [this]; simp [merge, h]

lemma merge_S' (r : RS Q σ) (c : RSc Q σ) (i : Fin n) (hi : i ∈ σ.S) (j : Fin n) :
    (merge r c i j : ℕ) = r ⟨i, hi⟩ j := by
  simp [merge, hi]

lemma merge_Sc' (r : RS Q σ) (c : RSc Q σ) (i : Fin n) (hi : i ∉ σ.S) (j : Fin n) :
    (merge r c i j : ℕ) = c ⟨i, mem_Sc hi⟩ j := by
  simp [merge, hi]

lemma symm_merge_iff (r : RS Q σ) (c : RSc Q σ) :
    IsSymmLabel (merge r c) ↔ symS r ∧ inC (pat r) c := by
  constructor
  · intro h
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
    · have := h a b
      rwa [merge_S' r c a a.2, merge_S' r c b b.2] at this
    · have := h a b
      rwa [merge_Sc' r c a (not_mem_S a.2), merge_Sc' r c b (not_mem_S b.2)] at this
    · have := h a b
      rw [merge_S' r c a a.2, merge_Sc' r c b (not_mem_S b.2)] at this
      simp only [pat]
      exact this.symm
  · rintro ⟨hS, hSc, hX⟩ i j
    by_cases hi : i ∈ σ.S <;> by_cases hj : j ∈ σ.S
    · rw [merge_S' r c i hi j, merge_S' r c j hj i]
      exact hS ⟨i, hi⟩ ⟨j, hj⟩
    · rw [merge_S' r c i hi j, merge_Sc' r c j hj i]
      have := hX ⟨i, hi⟩ ⟨j, mem_Sc hj⟩
      simp only [pat] at this
      exact this.symm
    · rw [merge_Sc' r c i hi j, merge_S' r c j hj i]
      have := hX ⟨j, hj⟩ ⟨i, mem_Sc hi⟩
      simp only [pat] at this
      exact this
    · rw [merge_Sc' r c i hi j, merge_Sc' r c j hj i]
      exact hSc ⟨i, mem_Sc hi⟩ ⟨j, mem_Sc hj⟩

def rOf (hQ1 : ∀ i j, 1 ≤ Q i j) (p : Pat Q σ) : RS Q σ := fun a j =>
  if h : j ∈ σ.S then ⟨0, by have := hQ1 a j; omega⟩ else p a ⟨j, mem_Sc h⟩

lemma rOf_symS (hQ1 : ∀ i j, 1 ≤ Q i j) (p : Pat Q σ) : symS (rOf hQ1 p) := by
  intro a b
  simp [rOf, a.2, b.2]

lemma pat_rOf (hQ1 : ∀ i j, 1 ≤ Q i j) (p : Pat Q σ) : pat (rOf hQ1 p) = p := by
  funext a b
  simp [pat, rOf, not_mem_S b.2]

def cOf (hQs : ∀ i j, Q i j = Q j i) (hQ1 : ∀ i j, 1 ≤ Q i j) (p : Pat Q σ) : RSc Q σ :=
  fun b j =>
    if h : j ∈ σ.S then ⟨(p ⟨j, h⟩ b : ℕ), by
      have h1 : (p ⟨j, h⟩ b : ℕ) < Q j b := (p ⟨j, h⟩ b).isLt
      have h2 := hQs j b
      omega⟩
    else ⟨0, by have := hQ1 b j; omega⟩

lemma inC_cOf (hQs : ∀ i j, Q i j = Q j i) (hQ1 : ∀ i j, 1 ≤ Q i j) (p : Pat Q σ) :
    inC p (cOf hQs hQ1 p) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · simp [cOf, not_mem_S a.2, not_mem_S b.2]
  · simp [cOf, a.2]

lemma eq_of_inC_cOf (hQs : ∀ i j, Q i j = Q j i) (hQ1 : ∀ i j, 1 ≤ Q i j) (p p' : Pat Q σ)
    (h : inC p' (cOf hQs hQ1 p)) : p' = p := by
  funext a b
  have := h.2 a b
  simp [cOf, a.2] at this
  exact Fin.ext this.symm

end Combinatorics

section Tensor

variable (K : Type u) [Field K] {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℕ) (σ : MME.Split (Fin n))

open scoped Classical in
noncomputable def symmSet : Finset (Lab Q) :=
  Finset.univ.filter (fun lab : (i : Fin n) → (j : Fin n) → Fin (Q i j) => IsSymmLabel lab)

omit [Field K] in
lemma mem_symmSet (lab : Lab Q) : lab ∈ symmSet Q ↔ IsSymmLabel lab := by
  simp [symmSet]

noncomputable def bS : Basis (RS Q σ) K (PiTensorProduct K (fun i : σ.S => (wt K Q).V i)) :=
  Basis.piTensorProduct (fun i : σ.S => Pi.basisFun K ((j : Fin n) → Fin (Q i j)))

noncomputable def bSc :
    Basis (RSc Q σ) K (PiTensorProduct K (fun i : MME.Sc σ => (wt K Q).V i)) :=
  Basis.piTensorProduct (fun i : MME.Sc σ => Pi.basisFun K ((j : Fin n) → Fin (Q i j)))

lemma wt_t : (wt K Q).t = ∑ lab ∈ symmSet Q,
    tprod K (fun v => (Pi.single (lab v) (1 : K) : ((j : Fin n) → Fin (Q v j)) → K)) := rfl

lemma split_wt : splitTensorEquiv σ (wt K Q).t =
    ∑ lab ∈ symmSet Q, bS K Q σ (restrS lab) ⊗ₜ[K] bSc K Q σ (restrSc lab) := by
  have h1 : splitTensorEquiv σ (wt K Q).t = ∑ lab ∈ symmSet Q, splitTensorEquiv σ
      (tprod K (fun v => (Pi.single (lab v) (1 : K) : ((j : Fin n) → Fin (Q v j)) → K)) :
        PiTensorProduct K (wt K Q).V) := by
    rw [wt_t]
    exact map_sum (splitTensorEquiv σ) _ (symmSet Q)
  rw [h1]
  refine Finset.sum_congr rfl (fun lab _ => ?_)
  refine (splitTensorEquiv_tprod σ _).trans ?_
  congr 1
  · rw [bS]; erw [Basis.piTensorProduct_apply]
    congr 1; funext s; exact (Pi.basisFun_apply K _ (lab s)).symm
  · rw [bSc]; erw [Basis.piTensorProduct_apply]
    congr 1; funext s; exact (Pi.basisFun_apply K _ (lab s)).symm

lemma flat_apply (f : Module.Dual K (PiTensorProduct K (fun i : σ.S => (wt K Q).V i))) :
    flatteningMap σ (wt K Q) f =
      ∑ lab ∈ symmSet Q, f (bS K Q σ (restrS lab)) • bSc K Q σ (restrSc lab) := by
  unfold flatteningMap
  rw [split_wt, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun lab _ => ?_)
  rw [tensorToDualHom_tmul]

open scoped Classical in
lemma repr_flat_coord (r : RS Q σ) (c : RSc Q σ) :
    (bSc K Q σ).repr (flatteningMap σ (wt K Q) ((bS K Q σ).coord r)) c =
      if IsSymmLabel (merge r c) then 1 else 0 := by
  rw [flat_apply, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, Basis.repr_self, Basis.coord_apply, smul_eq_mul,
    Finsupp.single_apply]
  by_cases hsym : IsSymmLabel (merge r c)
  · rw [if_pos hsym]
    rw [Finset.sum_eq_single_of_mem (merge r c) ((mem_symmSet Q _).mpr hsym)]
    · have := (eq_merge_iff (merge r c) r c).mp rfl
      rw [if_pos this.1, if_pos this.2, mul_one]
    · intro b _ hne
      split_ifs with h1 h2
      · exact absurd ((eq_merge_iff b r c).mpr ⟨h1, h2⟩) hne
      all_goals simp
  · rw [if_neg hsym]
    apply Finset.sum_eq_zero
    intro b hb
    have hne : b ≠ merge r c := fun h => hsym (h ▸ (mem_symmSet Q b).mp hb)
    split_ifs with h1 h2
    · exact absurd ((eq_merge_iff b r c).mpr ⟨h1, h2⟩) hne
    all_goals simp

open scoped Classical in
noncomputable def w (p : Pat Q σ) : PiTensorProduct K (fun i : MME.Sc σ => (wt K Q).V i) :=
  ∑ c ∈ Finset.univ.filter (fun c => inC p c), bSc K Q σ c

open scoped Classical in
lemma repr_w (p : Pat Q σ) (c : RSc Q σ) :
    (bSc K Q σ).repr (w K Q σ p) c = if inC p c then 1 else 0 := by
  rw [w, map_sum, Finsupp.finsetSum_apply]
  simp only [Basis.repr_self, Finsupp.single_apply]
  by_cases hc : inC p c
  · rw [if_pos hc, Finset.sum_eq_single_of_mem c (by simp [Finset.mem_filter, hc])]
    · rw [if_pos rfl]
    · intro b _ hne; rw [if_neg hne]
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro b hb
    have : b ≠ c := fun h => hc (h ▸ (Finset.mem_filter.mp hb).2)
    rw [if_neg this]

open scoped Classical in
lemma flat_coord (r : RS Q σ) :
    flatteningMap σ (wt K Q) ((bS K Q σ).coord r) = if symS r then w K Q σ (pat r) else 0 := by
  apply (bSc K Q σ).ext_elem
  intro c
  rw [repr_flat_coord, symm_merge_iff]
  by_cases hs : symS r
  · rw [if_pos hs, repr_w]
    by_cases hc : inC (pat r) c
    · rw [if_pos ⟨hs, hc⟩, if_pos hc]
    · rw [if_neg (fun h => hc h.2), if_neg hc]
  · rw [if_neg hs, if_neg (fun h => hs h.1), map_zero, Finsupp.zero_apply]

lemma range_flat (hQ1 : ∀ i j, 1 ≤ Q i j) :
    LinearMap.range (flatteningMap σ (wt K Q)) = Submodule.span K (Set.range (w K Q σ)) := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    rw [← (bS K Q σ).sum_dual_apply_smul_coord f, map_sum]
    apply Submodule.sum_mem
    intro r _
    rw [map_smul, flat_coord]
    split_ifs
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · rw [smul_zero]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine ⟨(bS K Q σ).coord (rOf hQ1 p), ?_⟩
    rw [flat_coord, if_pos (rOf_symS hQ1 p), pat_rOf]

lemma w_linInd (hQs : ∀ i j, Q i j = Q j i) (hQ1 : ∀ i j, 1 ≤ Q i j) :
    LinearIndependent K (w K Q σ) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have h := congrArg (fun x => (bSc K Q σ).repr x (cOf hQs hQ1 p)) hg
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, repr_w,
    smul_eq_mul, map_zero, Finsupp.zero_apply] at h
  rw [Finset.sum_eq_single p] at h
  · rw [if_pos (inC_cOf hQs hQ1 p), mul_one] at h; exact h
  · intro p' _ hp'
    rw [if_neg (fun hh => hp' (eq_of_inC_cOf hQs hQ1 p p' hh)), mul_zero]
  · intro hp; exact absurd (Finset.mem_univ p) hp

lemma flatRank_eq (hQs : ∀ i j, Q i j = Q j i) (hQ1 : ∀ i j, 1 ≤ Q i j) :
    flatteningRank σ (wt K Q) = Fintype.card (Pat Q σ) := by
  unfold flatteningRank
  rw [range_flat K Q σ hQ1, finrank_span_eq_card (w_linInd K Q σ hQs hQ1)]

end Tensor

section Final

variable {n : ℕ}

lemma card_pat (Q : Matrix (Fin n) (Fin n) ℕ) (σ : MME.Split (Fin n)) :
    Fintype.card (Pat Q σ) = ∏ a ∈ σ.S, ∏ b ∈ σ.Sᶜ, Q a b := by
  rw [Fintype.card_pi, ← Finset.prod_coe_sort σ.S]
  apply Finset.prod_congr rfl
  intro a _
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact Finset.prod_coe_sort σ.Sᶜ (fun b => Q a b)

lemma prod_sub (S : Finset (Fin n)) (g : Fin n → Fin n → ℕ) :
    (∏ a ∈ S, ∏ b ∈ Sᶜ, g a b) = ∏ i, ∏ j, if (i ∈ S ∧ j ∉ S) then g i j else 1 := by
  have h1 : ∀ i, (∏ j, if (i ∈ S ∧ j ∉ S) then g i j else 1) =
      if i ∈ S then ∏ j ∈ Sᶜ, g i j else 1 := by
    intro i
    by_cases hi : i ∈ S
    · rw [if_pos hi]
      have hc : ∀ j ∈ Finset.univ, (if (i ∈ S ∧ j ∉ S) then g i j else 1) =
          if j ∉ S then g i j else 1 := by
        intro j _
        by_cases hj : j ∈ S
        · rw [if_neg (fun h => h.2 hj), if_neg (not_not.mpr hj)]
        · rw [if_pos ⟨hi, hj⟩, if_pos hj]
      rw [Finset.prod_congr rfl hc]
      rw [← Finset.prod_filter]
      congr 1
      ext j; simp
    · rw [if_neg hi]
      apply Finset.prod_eq_one
      intro j _
      rw [if_neg (fun h => hi h.1)]
  rw [Finset.prod_congr rfl (fun i _ => h1 i), ← Finset.prod_filter]
  congr 1
  ext i; simp

lemma prod_cross (Q : Fin n → Fin n → ℕ) (hQs : ∀ i j, Q i j = Q j i) (S : Finset (Fin n)) :
    (∏ a ∈ S, ∏ b ∈ Sᶜ, Q a b) = ∏ i, ∏ j, if i < j ∧ (i ∈ S ↔ j ∉ S) then Q i j else 1 := by
  rw [prod_sub]
  let u : Fin n → Fin n → ℕ := fun i j => if i < j ∧ i ∈ S ∧ j ∉ S then Q i j else 1
  let v : Fin n → Fin n → ℕ := fun i j => if i < j ∧ i ∉ S ∧ j ∈ S then Q i j else 1
  have hg : ∀ i j, (if i < j ∧ (i ∈ S ↔ j ∉ S) then Q i j else 1) = u i j * v i j := by
    intro i j
    simp only [u, v]
    by_cases h1 : i < j <;> by_cases h2 : i ∈ S <;> by_cases h3 : j ∈ S <;> simp [h1, h2, h3]
  have hh : ∀ i j, (if (i ∈ S ∧ j ∉ S) then Q i j else 1) = u i j * v j i := by
    intro i j
    simp only [u, v]
    rcases lt_trichotomy i j with h | h | h
    · have h' : ¬ j < i := not_lt.mpr h.le
      by_cases h2 : i ∈ S <;> by_cases h3 : j ∈ S <;> simp [h, h', h2, h3]
    · subst h
      by_cases h2 : i ∈ S <;> simp [h2]
    · have h' : ¬ i < j := not_lt.mpr h.le
      by_cases h2 : i ∈ S <;> by_cases h3 : j ∈ S <;> simp [h, h', h2, h3, hQs i j]
  rw [Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => hh i j)),
    Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => hg i j))]
  simp only [Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_comm

end Final

end P2M_2ee797d2

open P2M_2ee797d2 in
theorem solution {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (Q : Matrix (Fin n) (Fin n) ℕ)
    (hQ : IsDimMatrix Q) (σ : MME.Split (Fin n)) :
    MME.flatteningRank σ (wt K Q) =
        (∏ i, ∏ j, if i < j ∧ (i ∈ σ.S ↔ j ∉ σ.S) then Q i j else 1) ∧
      (MME.flatteningRank σ (wt K Q) : ℝ) = (2 : ℝ) ^ cutWeight (logWeight Q) σ.S ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (q : ℕ), 0 < q →
        MME.flatteningRank σ (wt K (graphDim G q)) =
          q ^ (Finset.univ.filter (fun p : Fin n × Fin n =>
            p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ (p.1 ∈ σ.S ↔ p.2 ∉ σ.S))).card := by
  have key : ∀ (Q : Matrix (Fin n) (Fin n) ℕ), IsDimMatrix Q → MME.flatteningRank σ (wt K Q) =
      (∏ i, ∏ j, if i < j ∧ (i ∈ σ.S ↔ j ∉ σ.S) then Q i j else 1) := by
    intro Q hQ
    have hQs : ∀ i j, Q i j = Q j i := fun i j => (hQ.1.apply i j).symm
    exact (flatRank_eq K Q σ hQs hQ.2.1).trans ((card_pat Q σ).trans (prod_cross Q hQs σ.S))
  refine ⟨key Q hQ, ?_, ?_⟩
  · rw [key Q hQ]
    unfold cutWeight logWeight
    rw [Real.rpow_sum_of_pos (by norm_num)]
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    rw [Real.rpow_sum_of_pos (by norm_num)]
    apply Finset.prod_congr rfl
    intro j _
    split_ifs with h
    · have hpos : (0:ℝ) < (Q i j : ℝ) := by
        have := hQ.2.1 i j
        exact_mod_cast (show 0 < Q i j by omega)
      rw [Real.rpow_logb (by norm_num) (by norm_num) hpos]
    · simp
  · intro G _ q hq
    have hG : IsDimMatrix (graphDim G q) := by
      refine ⟨Matrix.IsSymm.ext (fun i j => ?_), fun i j => ?_, fun i => ?_⟩
      · simp only [graphDim, G.adj_comm]
      · simp only [graphDim]; split_ifs <;> omega
      · simp [graphDim]
    rw [key _ hG]
    have h1 : ∀ i j : Fin n, (if i < j ∧ (i ∈ σ.S ↔ j ∉ σ.S) then graphDim G q i j else 1) =
        if (i < j ∧ G.Adj i j ∧ (i ∈ σ.S ↔ j ∉ σ.S)) then q else 1 := by
      intro i j
      rw [show graphDim G q i j = if G.Adj i j then q else 1 from rfl]
      by_cases hA : i < j ∧ (i ∈ σ.S ↔ j ∉ σ.S)
      · rw [if_pos hA]
        by_cases hG : G.Adj i j
        · rw [if_pos hG, if_pos ⟨hA.1, hG, hA.2⟩]
        · rw [if_neg hG, if_neg (fun h => hG h.2.1)]
      · rw [if_neg hA, if_neg (fun h => hA ⟨h.1, h.2.2⟩)]
    rw [Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => h1 i j))]
    rw [← Fintype.prod_prod_type' (fun i j =>
      if (i < j ∧ G.Adj i j ∧ (i ∈ σ.S ↔ j ∉ σ.S)) then q else 1)]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
