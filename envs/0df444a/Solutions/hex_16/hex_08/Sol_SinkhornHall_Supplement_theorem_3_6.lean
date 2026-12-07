-- Prove2me | solution 1 for SinkhornHall.Supplement.theorem_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:05:32.799484+00:00
-- url     : https://prove2.me/submissions/471c0789-37c7-42a4-8ca7-04e06c131238

import Mathlib
import Definitions.hex_14.hex_24.Def_SinkhornHall_Model
import Definitions.hex_db.hex_e9.Def_SinkhornHall_Analysis
import Definitions.hex_b8.hex_23.Def_SinkhornHall_Supplement_KL
import Definitions.hex_bd.hex_f7.Def_SinkhornHall_Supplement_Extreme

open Finset Filter Topology

open SinkhornHall
open SinkhornHall.Supplement

/-- **Theorem 3.6 (the Sinkhorn limit).**
Hayashi–Hirai–Sakabe, arXiv:2204.07425v2, Theorem 3.6, (3.11), p.14: "The Sinkhorn limit (M*, N*)
is given by M* = ⊕_{κ∈[θ], α∈[α_κ]} R_κ B_{κ,α}, N* = ⊕_{κ∈[θ], α∈[α_κ]} C_κ B_{κ,α}, where
B_{κ,α} denotes the (unique) (r^{κ,α}/R_κ, c^{κ,α}/C_κ)-scaling of A[I_{κ,α}, J_{κ,α}]."

Setting of §2 and §3 (pp.4–5, p.8, p.10): `A` is a nonnegative `n × m` matrix with neither zero
rows nor zero columns, `r`, `c` are positive vectors, `R := Σ r_i`, `C := Σ c_j`; `R = C` is not
assumed. `S` is the family of stable sets of `G(A)`.
The blocks `I_{κ,α} × J_{κ,α}` come from a maximal chain in each `S_κ` (pp.13–14, (3.10)).

**Formalization Note.** The conclusion has three parts: the objects of pp.12–14 exist (an
`ExtremeChain` with a `RefinedChain`); for every such choice every block has an
`(r^{κ,α}/R_κ, c^{κ,α}/C_κ)`-scaling; and for every family `B` of such scalings, `M_k` converges to
`⊕ R_κ B_{κ,α}` and `N_k` to `⊕ C_κ B_{κ,α}` (entries outside the diagonal blocks are `0`). This
covers "(unique)": the limit does not depend on the chosen scalings. The row set is nonempty (the
paper's `[n]`, p.4). -/
theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∃ j, 0 < A i j) (hcol : ∀ j, ∃ i, 0 < A i j) (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j) :
    (∃ ch : ExtremeChain A r c, Nonempty (RefinedChain ch)) ∧
      ∀ (ch : ExtremeChain A r c) (rc : RefinedChain ch),
        (∀ (k : Fin ch.θ) (a : Fin (rc.α k)),
          Scalable (fun (i : {i // i ∈ rc.I k a}) (j : {j // j ∈ rc.J k a}) => A i j)
            (fun i => r i / ch.Rk k) (fun j => c j / ch.Ck k)) ∧
        ∀ B : (k : Fin ch.θ) → (a : Fin (rc.α k)) →
            Matrix {i // i ∈ rc.I k a} {j // j ∈ rc.J k a} ℝ,
          (∀ (k : Fin ch.θ) (a : Fin (rc.α k)),
            IsScaling (fun (i : {i // i ∈ rc.I k a}) (j : {j // j ∈ rc.J k a}) => A i j)
              (fun i => r i / ch.Rk k) (fun j => c j / ch.Ck k) (B k a)) →
          Tendsto (sinkhornM A r c) atTop (𝓝 (blockDiag rc ch.Rk B)) ∧
            Tendsto (sinkhornN A r c) atTop (𝓝 (blockDiag rc ch.Ck B)) := by
              set_option maxHeartbeats 0 in
              have partA1 : ((∀ (X : Finset ι) (Y : Finset κ), IsExtremeStable A r c X Y ↔ ∃ t ∈ Set.Icc (0:ℝ) 1, (X, Y) ∈ paramMaximizers A r c t ∧ ∀ Q ∈ paramMaximizers A r c t, Q = (X, Y))) := by
                classical
                have : Nonempty κ := ⟨(hrow (Classical.arbitrary ι)).choose⟩
                -- general helpers
                have hsubeq_r : ∀ s t : Finset ι, s ⊆ t → ∑ i ∈ s, r i = ∑ i ∈ t, r i → s = t := by
                  intro s t hst heq
                  by_contra hne
                  obtain ⟨i, hit, his⟩ : ∃ i ∈ t, i ∉ s := by
                    by_contra h
                    push Not at h
                    exact hne (Finset.Subset.antisymm hst h)
                  have := Finset.sum_lt_sum_of_subset hst hit his (hr i) (fun j _ _ => (hr j).le)
                  exact absurd heq this.ne
                have hsubeq_c : ∀ s t : Finset κ, s ⊆ t → ∑ j ∈ s, c j = ∑ j ∈ t, c j → s = t := by
                  intro s t hst heq
                  by_contra hne
                  obtain ⟨i, hit, his⟩ : ∃ i ∈ t, i ∉ s := by
                    by_contra h
                    push Not at h
                    exact hne (Finset.Subset.antisymm hst h)
                  have := Finset.sum_lt_sum_of_subset hst hit his (hc i) (fun j _ _ => (hc j).le)
                  exact absurd heq this.ne
                have hR : 0 < ∑ i : ι, r i := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
                have hC : 0 < ∑ j : κ, c j := Finset.sum_pos (fun j _ => hc j) Finset.univ_nonempty
                have hrnn : ∀ s : Finset ι, 0 ≤ ∑ i ∈ s, r i := fun s => Finset.sum_nonneg (fun i _ => (hr i).le)
                have hcnn : ∀ s : Finset κ, 0 ≤ ∑ j ∈ s, c j := fun s => Finset.sum_nonneg (fun j _ => (hc j).le)
                have hrle : ∀ s : Finset ι, ∑ i ∈ s, r i ≤ ∑ i : ι, r i := fun s =>
                  Finset.sum_le_univ_sum_of_nonneg (fun i => (hr i).le)
                have hcle : ∀ s : Finset κ, ∑ j ∈ s, c j ≤ ∑ j : κ, c j := fun s =>
                  Finset.sum_le_univ_sum_of_nonneg (fun j => (hc j).le)
                have hst_univ_empty : SinkhornHall.IsStable A (Finset.univ : Finset ι) (∅ : Finset κ) := by
                  intro i _ j hj; exact (Finset.notMem_empty _ hj).elim
                have hst_empty_univ : SinkhornHall.IsStable A (∅ : Finset ι) (Finset.univ : Finset κ) := by
                  intro i hi; exact (Finset.notMem_empty _ hi).elim
                have hst_univ : ∀ Y : Finset κ, SinkhornHall.IsStable A Finset.univ Y → Y = ∅ := by
                  intro Y hY
                  rw [Finset.eq_empty_iff_forall_notMem]
                  intro j hj
                  obtain ⟨i, hi⟩ := hcol j
                  exact hY i (Finset.mem_univ _) j hj hi
                have hst_univ' : ∀ X : Finset ι, SinkhornHall.IsStable A X Finset.univ → X = ∅ := by
                  intro X hX
                  rw [Finset.eq_empty_iff_forall_notMem]
                  intro i hi
                  obtain ⟨j, hj⟩ := hrow i
                  exact hX i hi j (Finset.mem_univ _) hj
                have hSfin : (stablePoints A r c).Finite := by
                  apply (Set.finite_range (fun P : Finset ι × Finset κ =>
                    ((∑ i ∈ P.1, r i, ∑ j ∈ P.2, c j) : ℝ × ℝ))).subset
                  rintro z ⟨X, Y, _, rfl⟩
                  exact ⟨(X, Y), rfl⟩
                have hmemS : ∀ (X : Finset ι) (Y : Finset κ), SinkhornHall.IsStable A X Y →
                    ((∑ i ∈ X, r i, ∑ j ∈ Y, c j) : ℝ × ℝ) ∈ stablePoints A r c :=
                  fun X Y h => ⟨X, Y, h, rfl⟩
                have hmemC : ∀ (X : Finset ι) (Y : Finset κ), SinkhornHall.IsStable A X Y →
                    ((∑ i ∈ X, r i, ∑ j ∈ Y, c j) : ℝ × ℝ) ∈ convS A r c :=
                  fun X Y h => subset_convexHull ℝ _ (hmemS X Y h)
                intro X Y
                constructor
                · intro hE
                  obtain ⟨hst, hne, hext⟩ := hE
                  set p : ℝ × ℝ := (∑ i ∈ X, r i, ∑ j ∈ Y, c j) with hp
                  have hextC := hext
                  rw [mem_extremePoints] at hext
                  obtain ⟨_, hext2⟩ := hext
                  have hst00 : SinkhornHall.IsStable A (∅ : Finset ι) (∅ : Finset κ) := by
                    intro i hi; exact (Finset.notMem_empty _ hi).elim
                  -- same point lemma
                  have hsame : ∀ (X' : Finset ι) (Y' : Finset κ), SinkhornHall.IsStable A X' Y' →
                      ∑ i ∈ X', r i = ∑ i ∈ X, r i → ∑ j ∈ Y', c j = ∑ j ∈ Y, c j → X' = X ∧ Y' = Y := by
                    intro X' Y' h' e1 e2
                    have hU : SinkhornHall.IsStable A (X ∪ X') (Y ∩ Y') := by
                      intro i hi j hj
                      rcases Finset.mem_union.1 hi with hi | hi
                      · exact hst i hi j (Finset.mem_inter.1 hj).1
                      · exact h' i hi j (Finset.mem_inter.1 hj).2
                    have hW : SinkhornHall.IsStable A (X ∩ X') (Y ∪ Y') := by
                      intro i hi j hj
                      rcases Finset.mem_union.1 hj with hj | hj
                      · exact hst i (Finset.mem_inter.1 hi).1 j hj
                      · exact h' i (Finset.mem_inter.1 hi).2 j hj
                    have sr := Finset.sum_union_inter (s₁ := X) (s₂ := X') (f := r)
                    have sc := Finset.sum_union_inter (s₁ := Y) (s₂ := Y') (f := c)
                    have hseg : p ∈ openSegment ℝ ((∑ i ∈ X ∪ X', r i, ∑ j ∈ Y ∩ Y', c j) : ℝ × ℝ)
                        ((∑ i ∈ X ∩ X', r i, ∑ j ∈ Y ∪ Y', c j) : ℝ × ℝ) := by
                      refine ⟨1/2, 1/2, one_half_pos, one_half_pos, add_halves 1, ?_⟩
                      rw [hp]
                      refine Prod.ext ?_ ?_
                      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
                        linarith only [sr, e1]
                      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                        linarith only [sc, e2]
                    obtain ⟨hU1, hW1⟩ := hext2 _ (hmemC _ _ hU) _ (hmemC _ _ hW) hseg
                    have a1 : ∑ i ∈ X ∪ X', r i = ∑ i ∈ X, r i := congrArg Prod.fst hU1
                    have a2 : ∑ j ∈ Y ∩ Y', c j = ∑ j ∈ Y, c j := congrArg Prod.snd hU1
                    have a3 : ∑ i ∈ X ∩ X', r i = ∑ i ∈ X, r i := congrArg Prod.fst hW1
                    have a4 : ∑ j ∈ Y ∪ Y', c j = ∑ j ∈ Y, c j := congrArg Prod.snd hW1
                    have b1 := hsubeq_r X (X ∪ X') Finset.subset_union_left a1.symm
                    have b2 := hsubeq_c (Y ∩ Y') Y Finset.inter_subset_left a2
                    have b3 := hsubeq_r (X ∩ X') X Finset.inter_subset_left a3
                    have b4 := hsubeq_c Y (Y ∪ Y') Finset.subset_union_left a4.symm
                    constructor
                    · apply Finset.Subset.antisymm
                      · calc X' ⊆ X ∪ X' := Finset.subset_union_right
                          _ = X := b1.symm
                      · calc X = X ∩ X' := b3.symm
                          _ ⊆ X' := Finset.inter_subset_right
                    · apply Finset.Subset.antisymm
                      · calc Y' ⊆ Y ∪ Y' := Finset.subset_union_right
                          _ = Y := b4.symm
                      · calc Y = Y ∩ Y' := b2.symm
                          _ ⊆ Y' := Finset.inter_subset_right
                  have hp1 : 0 ≤ ∑ i ∈ X, r i := hrnn X
                  have hp2 : 0 ≤ ∑ j ∈ Y, c j := hcnn Y
                  rcases hp2.lt_or_eq with hp2' | hp2'
                  · rcases hp1.lt_or_eq with hp1' | hp1'
                    · -- main case
                      have hpext : p ∈ (convS A r c).extremePoints ℝ := hextC
                      have hconv : Convex ℝ (convS A r c) := convex_convexHull ℝ _
                      rw [hconv.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff] at hpext
                      have hnot : p ∉ convexHull ℝ (stablePoints A r c \ {p}) := by
                        intro h
                        apply hpext.2
                        exact convexHull_mono (Set.sdiff_subset_sdiff_left (subset_convexHull ℝ _)) h
                      have hK : IsCompact (convexHull ℝ (stablePoints A r c \ {p})) :=
                        (hSfin.subset Set.sdiff_subset).isCompact_convexHull (𝕜 := ℝ)
                      obtain ⟨φ, u, hφ1, hφ2⟩ :=
                        geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hK.isClosed hnot
                      have hφS : ∀ z ∈ stablePoints A r c, z ≠ p → φ z < φ p := fun z hz hzp =>
                        (hφ1 z (subset_convexHull ℝ _ ⟨hz, hzp⟩)).trans hφ2
                      set α : ℝ := φ ((1:ℝ), (0:ℝ)) with hα
                      set β : ℝ := φ ((0:ℝ), (1:ℝ)) with hβ
                      have hφform : ∀ z : ℝ × ℝ, φ z = z.1 * α + z.2 * β := by
                        intro z
                        have hz : z = z.1 • ((1:ℝ), (0:ℝ)) + z.2 • ((0:ℝ), (1:ℝ)) := by
                          refine Prod.ext ?_ ?_
                          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, mul_zero, add_zero]
                          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, zero_add]
                        conv_lhs => rw [hz]
                        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
                      have hβpos : 0 < β := by
                        have hstX : SinkhornHall.IsStable A X ∅ := by
                          intro i _ j hj; exact (Finset.notMem_empty _ hj).elim
                        have hz := hφS _ (hmemS X ∅ hstX) (by
                          intro h
                          have h' : (∑ j ∈ (∅ : Finset κ), c j) = ∑ j ∈ Y, c j := congrArg Prod.snd h
                          rw [Finset.sum_empty] at h'
                          linarith only [h', hp2'])
                        rw [hφform, hφform, hp] at hz
                        simp only [Finset.sum_empty, zero_mul, add_zero] at hz
                        have h0 : 0 < (∑ j ∈ Y, c j) * β := by linarith only [hz]
                        exact pos_of_mul_pos_right h0 hp2
                      have hαpos : 0 < α := by
                        have hstY : SinkhornHall.IsStable A ∅ Y := by
                          intro i hi; exact (Finset.notMem_empty _ hi).elim
                        have hz := hφS _ (hmemS ∅ Y hstY) (by
                          intro h
                          have h' : (∑ i ∈ (∅ : Finset ι), r i) = ∑ i ∈ X, r i := congrArg Prod.fst h
                          rw [Finset.sum_empty] at h'
                          linarith only [h', hp1'])
                        rw [hφform, hφform, hp] at hz
                        simp only [Finset.sum_empty, zero_mul, zero_add] at hz
                        have h0 : 0 < (∑ i ∈ X, r i) * α := by linarith only [hz]
                        exact pos_of_mul_pos_right h0 hp1
                      have hαβ : 0 < α + β := by linarith only [hαpos, hβpos]
                      have hform : ∀ a b : ℝ, (1 - β / (α + β)) * a + β / (α + β) * b =
                          (a * α + b * β) / (α + β) := by
                        intro a b
                        have h1t : 1 - β / (α + β) = α / (α + β) := by
                          rw [eq_div_iff hαβ.ne', sub_mul, one_mul, div_mul_cancel₀ _ hαβ.ne']; ring
                        rw [h1t, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, mul_comm α,
                          mul_comm β]
                      refine ⟨β / (α + β), ⟨(div_pos hβpos hαβ).le, by rw [div_le_one hαβ]; linarith only [hαpos]⟩, ⟨hst, ?_⟩, ?_⟩
                      · intro X' Y' h'
                        simp only
                        rw [hform, hform]
                        apply div_le_div_of_nonneg_right _ hαβ.le
                        by_cases hq : ((∑ i ∈ X', r i, ∑ j ∈ Y', c j) : ℝ × ℝ) = p
                        · have e1 : ∑ i ∈ X', r i = ∑ i ∈ X, r i := congrArg Prod.fst hq
                          have e2 : ∑ j ∈ Y', c j = ∑ j ∈ Y, c j := congrArg Prod.snd hq
                          rw [e1, e2]
                        · have := hφS _ (hmemS X' Y' h') hq
                          rw [hφform, hφform, hp] at this
                          simp only at this
                          exact this.le
                      · rintro ⟨X', Y'⟩ ⟨hQs, hQm⟩
                        have hle := hQm X Y hst
                        simp only at hle hQs
                        rw [hform, hform] at hle
                        by_cases hq : ((∑ i ∈ X', r i, ∑ j ∈ Y', c j) : ℝ × ℝ) = p
                        · obtain ⟨e1, e2⟩ := hsame X' Y' hQs (congrArg Prod.fst hq) (congrArg Prod.snd hq)
                          rw [e1, e2]
                        · exfalso
                          have := hφS _ (hmemS X' Y' hQs) hq
                          rw [hφform, hφform, hp] at this
                          simp only at this
                          have h2 := div_lt_div_of_pos_right this hαβ
                          linarith only [h2, hle]
                    · -- p1 = 0 : X = ∅, Y = univ, t = 1
                      have hX : X = ∅ := (hsubeq_r ∅ X (Finset.empty_subset _) (by rw [Finset.sum_empty]; exact hp1')).symm
                      have hY : Y = Finset.univ := by
                        by_contra hY
                        have hlt : ∑ j ∈ Y, c j < ∑ j : κ, c j :=
                          lt_of_le_of_ne (hcle Y) (fun h => hY (hsubeq_c _ _ (Finset.subset_univ _) h))
                        have hseg : p ∈ openSegment ℝ ((∑ i ∈ (∅ : Finset ι), r i, ∑ j ∈ (∅ : Finset κ), c j) : ℝ × ℝ)
                            ((∑ i ∈ (∅ : Finset ι), r i, ∑ j ∈ (Finset.univ : Finset κ), c j) : ℝ × ℝ) := by
                          refine ⟨1 - (∑ j ∈ Y, c j) / (∑ j : κ, c j), (∑ j ∈ Y, c j) / (∑ j : κ, c j), ?_, ?_,
                            sub_add_cancel 1 _, ?_⟩
                          · rw [sub_pos, div_lt_one hC]; exact hlt
                          · exact div_pos hp2' hC
                          · rw [hp]
                            refine Prod.ext ?_ ?_
                            · simp only [Prod.fst_add, Prod.smul_fst, Finset.sum_empty, smul_zero, add_zero]
                              exact hp1'
                            · simp only [Prod.snd_add, Prod.smul_snd, Finset.sum_empty, smul_eq_mul,
                                mul_zero, zero_add]
                              exact div_mul_cancel₀ _ hC.ne'
                        have h0 := (hext2 _ (hmemC _ _ hst00) _ (hmemC _ _ hst_empty_univ) hseg).1
                        have h' : (∑ j ∈ (∅ : Finset κ), c j) = ∑ j ∈ Y, c j := congrArg Prod.snd h0
                        rw [Finset.sum_empty] at h'
                        linarith only [h', hp2']
                      refine ⟨1, ⟨zero_le_one, le_refl _⟩, ⟨hst, ?_⟩, ?_⟩
                      · intro X' Y' _
                        simp only [sub_self, one_mul, zero_mul, zero_add]
                        rw [hY]; exact hcle Y'
                      · rintro ⟨X', Y'⟩ ⟨hQs, hQm⟩
                        have hle := hQm X Y hst
                        simp only [sub_self, one_mul, zero_mul, zero_add] at hle
                        rw [hY] at hle
                        have hY' : Y' = Finset.univ :=
                          hsubeq_c Y' Finset.univ (Finset.subset_univ _) (le_antisymm (hcle _) hle)
                        have hQs' := hQs
                        simp only at hQs'
                        rw [hY'] at hQs'
                        have hX' := hst_univ' X' hQs'
                        rw [hX', hY', hX, hY]
                  · -- p2 = 0 : Y = ∅, X = univ, t = 0
                    have hY : Y = ∅ := (hsubeq_c ∅ Y (Finset.empty_subset _) (by rw [Finset.sum_empty]; exact hp2')).symm
                    have hp1pos : 0 < ∑ i ∈ X, r i := by
                      rcases hp1.lt_or_eq with h | h
                      · exact h
                      · exact absurd (Prod.ext h.symm hp2'.symm) hne
                    have hX : X = Finset.univ := by
                      by_contra hX
                      have hlt : ∑ i ∈ X, r i < ∑ i : ι, r i :=
                        lt_of_le_of_ne (hrle X) (fun h => hX (hsubeq_r _ _ (Finset.subset_univ _) h))
                      have hseg : p ∈ openSegment ℝ ((∑ i ∈ (∅ : Finset ι), r i, ∑ j ∈ (∅ : Finset κ), c j) : ℝ × ℝ)
                          ((∑ i ∈ (Finset.univ : Finset ι), r i, ∑ j ∈ (∅ : Finset κ), c j) : ℝ × ℝ) := by
                        refine ⟨1 - (∑ i ∈ X, r i) / (∑ i : ι, r i), (∑ i ∈ X, r i) / (∑ i : ι, r i), ?_, ?_,
                          sub_add_cancel 1 _, ?_⟩
                        · rw [sub_pos, div_lt_one hR]; exact hlt
                        · exact div_pos hp1pos hR
                        · rw [hp]
                          refine Prod.ext ?_ ?_
                          · simp only [Prod.fst_add, Prod.smul_fst, Finset.sum_empty, smul_eq_mul,
                              mul_zero, zero_add]
                            exact div_mul_cancel₀ _ hR.ne'
                          · simp only [Prod.snd_add, Prod.smul_snd, Finset.sum_empty, smul_zero, add_zero]
                            exact hp2'
                      have h0 := (hext2 _ (hmemC _ _ hst00) _ (hmemC _ _ hst_univ_empty) hseg).1
                      have h' : (∑ i ∈ (∅ : Finset ι), r i) = ∑ i ∈ X, r i := congrArg Prod.fst h0
                      rw [Finset.sum_empty] at h'
                      linarith only [h', hp1pos]
                    refine ⟨0, ⟨le_refl _, zero_le_one⟩, ⟨hst, ?_⟩, ?_⟩
                    · intro X' Y' _
                      simp only [sub_zero, one_mul, zero_mul, add_zero]
                      rw [hX]; exact hrle X'
                    · rintro ⟨X', Y'⟩ ⟨hQs, hQm⟩
                      have hle := hQm X Y hst
                      simp only [sub_zero, one_mul, zero_mul, add_zero] at hle
                      rw [hX] at hle
                      have hX' : X' = Finset.univ :=
                        hsubeq_r X' Finset.univ (Finset.subset_univ _) (le_antisymm (hrle _) hle)
                      have hQs' := hQs
                      simp only at hQs'
                      rw [hX'] at hQs'
                      have hY' := hst_univ Y' hQs'
                      rw [hX', hY', hX, hY]
                · rintro ⟨t, ht, hmem, huniq⟩
                  obtain ⟨ht0, ht1⟩ := ht
                  obtain ⟨hst, hmax⟩ := hmem
                  set p : ℝ × ℝ := (∑ i ∈ X, r i, ∑ j ∈ Y, c j) with hp
                  set m : ℝ := (1 - t) * (∑ i ∈ X, r i) + t * (∑ j ∈ Y, c j) with hm
                  let f : ℝ × ℝ →ₗ[ℝ] ℝ := (1 - t) • LinearMap.fst ℝ ℝ ℝ + t • LinearMap.snd ℝ ℝ ℝ
                  have hf : ∀ z : ℝ × ℝ, f z = (1 - t) * z.1 + t * z.2 := by
                    intro z; rfl
                  have hfp : f p = m := by rw [hf]
                  -- every stable point z has f z ≤ m, with equality only at p
                  have hS : ∀ z ∈ stablePoints A r c, z = p ∨ f z < m := by
                    rintro z ⟨X', Y', h', rfl⟩
                    have hle := hmax X' Y' h'
                    rw [hf]
                    rcases hle.lt_or_eq with hlt | heq
                    · exact Or.inr hlt
                    · left
                      have hQ : (X', Y') ∈ paramMaximizers A r c t := by
                        refine ⟨h', ?_⟩
                        intro X'' Y'' h''
                        have := hmax X'' Y'' h''
                        simp only
                        linarith only [this, heq]
                      have := huniq _ hQ
                      simp only [Prod.mk.injEq] at this
                      rw [this.1, this.2]
                  have hTconv : Convex ℝ {z : ℝ × ℝ | z = p ∨ f z < m} := by
                    intro x hx y hy a b ha hb hab
                    simp only [Set.mem_ofPred_eq] at hx hy ⊢
                    have hfc : f (a • x + b • y) = a * f x + b * f y := by
                      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
                    rcases hx with rfl | hx <;> rcases hy with rfl | hy
                    · left; exact Convex.combo_self hab _
                    · rcases hb.lt_or_eq with hb' | hb'
                      · right; rw [hfc, hfp]
                        have h0 := mul_pos hb' (sub_pos.mpr hy)
                        have ha2 : a = 1 - b := by linarith only [hab]
                        rw [ha2, show (1 - b) * m + b * f y = m - b * (m - f y) by ring]
                        exact sub_lt_self _ h0
                      · left; subst hb'; have : a = 1 := by linarith only [hab]
                        subst this; rw [one_smul, zero_smul, add_zero]
                    · rcases ha.lt_or_eq with ha' | ha'
                      · right; rw [hfc, hfp]
                        have h0 := mul_pos ha' (sub_pos.mpr hx)
                        have hb2 : b = 1 - a := by linarith only [hab]
                        rw [hb2, show a * f x + (1 - a) * m = m - a * (m - f x) by ring]
                        exact sub_lt_self _ h0
                      · left; subst ha'; have : b = 1 := by linarith only [hab]
                        subst this; rw [zero_smul, one_smul, zero_add]
                    · right; rw [hfc]
                      rcases ha.lt_or_eq with ha' | ha'
                      · have h0 := mul_pos ha' (sub_pos.mpr hx)
                        have h0' := mul_nonneg hb (sub_nonneg.mpr hy.le)
                        have hb2 : b = 1 - a := by linarith only [hab]
                        rw [hb2] at h0' ⊢
                        rw [show a * f x + (1 - a) * f y = m - a * (m - f x) - (1 - a) * (m - f y) by ring]
                        linarith only [h0, h0']
                      · subst ha'; have : b = 1 := by linarith only [hab]
                        subst this; rw [zero_mul, one_mul, zero_add]; exact hy
                  have hconvT : convS A r c ⊆ {z : ℝ × ℝ | z = p ∨ f z < m} :=
                    convexHull_min hS hTconv
                  have hconvle : ∀ z ∈ convS A r c, f z ≤ m := by
                    intro z hz
                    rcases hconvT hz with h | h
                    · rw [h, hfp]
                    · exact h.le
                  refine ⟨hst, ?_, ?_⟩
                  · -- nonzero
                    intro hp0
                    have h1 := hmax Finset.univ ∅ hst_univ_empty
                    have h2 := hmax ∅ Finset.univ hst_empty_univ
                    have e1 : ∑ i ∈ X, r i = 0 := congrArg Prod.fst hp0
                    have e2 : ∑ j ∈ Y, c j = 0 := congrArg Prod.snd hp0
                    have hm0 : m = 0 := by rw [hm, e1, e2]; ring
                    rw [hm0] at h1 h2
                    simp only [Finset.sum_empty, mul_zero, add_zero, zero_add] at h1 h2
                    rcases le_or_gt t (1/2) with h | h
                    · linarith only [h1, mul_pos (show (0:ℝ) < 1 - t by linarith only [h]) hR]
                    · linarith only [h2, mul_pos (show (0:ℝ) < t by linarith only [h]) hC]
                  · rw [mem_extremePoints]
                    refine ⟨hmemC X Y hst, ?_⟩
                    intro z1 hz1 z2 hz2 hseg
                    obtain ⟨a, b, ha, hb, hab, hpz⟩ := hseg
                    have hpz' : p = a • z1 + b • z2 := hpz.symm
                    have hfz : a * f z1 + b * f z2 = m := by
                      rw [← hfp, hpz', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
                    have h1 := hconvle z1 hz1
                    have h2 := hconvle z2 hz2
                    have hmab : m = a * m + b * m := by
                      rw [← add_mul, hab, one_mul]
                    have hf1 : f z1 = m := by
                      by_contra hne
                      have hlt : f z1 < m := lt_of_le_of_ne h1 hne
                      linarith only [mul_pos ha (sub_pos.mpr hlt), mul_nonneg hb.le (sub_nonneg.mpr h2), hmab, hfz]
                    have hf2 : f z2 = m := by
                      by_contra hne
                      have hlt : f z2 < m := lt_of_le_of_ne h2 hne
                      linarith only [mul_pos hb (sub_pos.mpr hlt), mul_nonneg ha.le (sub_nonneg.mpr h1), hmab, hfz]
                    refine ⟨?_, ?_⟩
                    · rcases hconvT hz1 with h | h
                      · exact h
                      · exact absurd hf1 h.ne
                    · rcases hconvT hz2 with h | h
                      · exact h
                      · exact absurd hf2 h.ne

              set_option maxHeartbeats 0 in
              have partA1cd : ∀ (hU : ∀ (X : Finset ι) (Y : Finset κ) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
                  (X, Y) ∈ paramMaximizers A r c t → (∀ Q ∈ paramMaximizers A r c t, Q = (X, Y)) →
                  IsExtremeStable A r c X Y), ((∀ t ∈ Set.Icc (0:ℝ) 1, ∃ (X : Finset ι) (Y : Finset κ), IsExtremeStable A r c X Y ∧ (X, Y) ∈ paramMaximizers A r c t) ∧ (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ Q ∈ paramMaximizers A r c t, ∀ Q' ∈ paramMaximizers A r c t, Q ≠ Q' → ∃ (X : Finset ι) (Y : Finset κ) (X' : Finset ι) (Y' : Finset κ), IsExtremeStable A r c X Y ∧ IsExtremeStable A r c X' Y' ∧ (X, Y) ∈ paramMaximizers A r c t ∧ (X', Y') ∈ paramMaximizers A r c t ∧ (X, Y) ≠ (X', Y'))) := by
                intro hU
                clear partA1
                classical
                let _ : DecidableEq ι := Classical.decEq ι
                let _ : DecidableEq κ := Classical.decEq κ
                obtain ⟨g, hg⟩ : ∃ g : ℝ → Finset ι × Finset κ → ℝ, ∀ t Q,
                    g t Q = (1 - t) * (∑ i ∈ Q.1, r i) + t * (∑ j ∈ Q.2, c j) := ⟨_, fun _ _ => rfl⟩
                obtain ⟨D, hD⟩ : ∃ D : Finset ι × Finset κ → ℝ, ∀ Q,
                    D Q = (∑ i ∈ Q.1, r i) - (∑ j ∈ Q.2, c j) := ⟨_, fun _ => rfl⟩
                have hMax : ∀ t Q, Q ∈ paramMaximizers A r c t ↔ (SinkhornHall.IsStable A Q.1 Q.2 ∧
                    ∀ Q' : Finset ι × Finset κ, SinkhornHall.IsStable A Q'.1 Q'.2 → g t Q' ≤ g t Q) := by
                  intro t Q
                  simp only [paramMaximizers, Set.mem_ofPred_eq, hg, Prod.forall]
                have hgD : ∀ s t Q, g s Q = g t Q + (t - s) * D Q := by
                  intro s t Q; rw [hg, hg, hD]; ring
                have hne : ∀ t, ∃ Q, Q ∈ paramMaximizers A r c t := by
                  intro t
                  obtain ⟨Q, hQS, hQ⟩ := Finset.exists_max_image
                    (Finset.univ.filter (fun Q : Finset ι × Finset κ => SinkhornHall.IsStable A Q.1 Q.2)) (g t)
                    ⟨(∅, ∅), Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi => absurd hi (Finset.notMem_empty i)⟩⟩
                  exact ⟨Q, (hMax t Q).2 ⟨(Finset.mem_filter.1 hQS).2,
                    fun Q' hQ' => hQ Q' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ'⟩)⟩⟩
                have hjoin : ∀ t P Q, P ∈ paramMaximizers A r c t → Q ∈ paramMaximizers A r c t →
                    (P.1 ∪ Q.1, P.2 ∩ Q.2) ∈ paramMaximizers A r c t ∧
                    (P.1 ∩ Q.1, P.2 ∪ Q.2) ∈ paramMaximizers A r c t := by
                  intro t P Q hP hQ
                  rw [hMax] at hP hQ
                  have hJs : SinkhornHall.IsStable A (P.1 ∪ Q.1) (P.2 ∩ Q.2) := by
                    intro i hi j hj
                    rcases Finset.mem_union.1 hi with hi | hi
                    · exact hP.1 i hi j (Finset.mem_inter.1 hj).1
                    · exact hQ.1 i hi j (Finset.mem_inter.1 hj).2
                  have hMs : SinkhornHall.IsStable A (P.1 ∩ Q.1) (P.2 ∪ Q.2) := by
                    intro i hi j hj
                    rcases Finset.mem_union.1 hj with hj | hj
                    · exact hP.1 i (Finset.mem_inter.1 hi).1 j hj
                    · exact hQ.1 i (Finset.mem_inter.1 hi).2 j hj
                  have hsum : g t (P.1 ∪ Q.1, P.2 ∩ Q.2) + g t (P.1 ∩ Q.1, P.2 ∪ Q.2) = g t P + g t Q := by
                    rw [hg, hg, hg, hg]
                    have h1 := Finset.sum_union_inter (s₁ := P.1) (s₂ := Q.1) (f := r)
                    have h2 := Finset.sum_union_inter (s₁ := P.2) (s₂ := Q.2) (f := c)
                    linear_combination (1 - t) * h1 + t * h2
                  have a1 := hP.2 (P.1 ∪ Q.1, P.2 ∩ Q.2) hJs
                  have a2 := hP.2 (P.1 ∩ Q.1, P.2 ∪ Q.2) hMs
                  have a4 := hQ.2 P hP.1
                  have b1 : g t P ≤ g t (P.1 ∪ Q.1, P.2 ∩ Q.2) := by linarith only [hsum, a2, a4]
                  have b2 : g t P ≤ g t (P.1 ∩ Q.1, P.2 ∪ Q.2) := by linarith only [hsum, a1, a4]
                  exact ⟨(hMax _ _).2 ⟨hJs, fun Q' hQ' => (hP.2 _ hQ').trans b1⟩,
                    (hMax _ _).2 ⟨hMs, fun Q' hQ' => (hP.2 _ hQ').trans b2⟩⟩
                have hDsum : ∀ P Q : Finset ι × Finset κ,
                    D (P.1 ∪ Q.1, P.2 ∩ Q.2) + D (P.1 ∩ Q.1, P.2 ∪ Q.2) = D P + D Q := by
                  intro P Q
                  rw [hD, hD, hD, hD]
                  have h1 := Finset.sum_union_inter (s₁ := P.1) (s₂ := Q.1) (f := r)
                  have h2 := Finset.sum_union_inter (s₁ := P.2) (s₂ := Q.2) (f := c)
                  linear_combination h1 - h2
                have hDsub : ∀ P Q : Finset ι × Finset κ, D (P.1 ∪ Q.1, P.2 ∩ Q.2) = D P →
                    Q.1 ⊆ P.1 ∧ P.2 ⊆ Q.2 := by
                  intro P Q h
                  rw [hD, hD] at h
                  have e1 := Finset.sum_sdiff (s₁ := P.1) (s₂ := P.1 ∪ Q.1) (f := r) Finset.subset_union_left
                  have e2 := Finset.sum_sdiff (s₁ := P.2 ∩ Q.2) (s₂ := P.2) (f := c) Finset.inter_subset_left
                  have n1 : 0 ≤ ∑ i ∈ (P.1 ∪ Q.1) \ P.1, r i := Finset.sum_nonneg (fun i _ => (hr i).le)
                  have n2 : 0 ≤ ∑ j ∈ P.2 \ (P.2 ∩ Q.2), c j := Finset.sum_nonneg (fun j _ => (hc j).le)
                  constructor
                  · intro x hx
                    by_contra hxP
                    have : 0 < ∑ i ∈ (P.1 ∪ Q.1) \ P.1, r i :=
                      Finset.sum_pos (fun i _ => hr i) ⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hx, hxP⟩⟩
                    linarith only [h, e1, e2, n2, this]
                  · intro x hx
                    by_contra hxQ
                    have : 0 < ∑ j ∈ P.2 \ (P.2 ∩ Q.2), c j :=
                      Finset.sum_pos (fun j _ => hc j)
                        ⟨x, Finset.mem_sdiff.2 ⟨hx, fun h' => hxQ (Finset.mem_inter.1 h').2⟩⟩
                    linarith only [h, e1, e2, n1, this]
                have hDeq : ∀ t P Q, P ∈ paramMaximizers A r c t → Q ∈ paramMaximizers A r c t →
                    (((∀ R ∈ paramMaximizers A r c t, D R ≤ D P) ∧ (∀ R ∈ paramMaximizers A r c t, D R ≤ D Q)) ∨
                    ((∀ R ∈ paramMaximizers A r c t, D P ≤ D R) ∧ (∀ R ∈ paramMaximizers A r c t, D Q ≤ D R)))
                    → P = Q := by
                  intro t P Q hP hQ h
                  obtain ⟨j1, m1⟩ := hjoin t P Q hP hQ
                  obtain ⟨j2, m2⟩ := hjoin t Q P hQ hP
                  have s1 := hDsum P Q
                  have s2 := hDsum Q P
                  have hPQ : D (P.1 ∪ Q.1, P.2 ∩ Q.2) = D P ∧ D (Q.1 ∪ P.1, Q.2 ∩ P.2) = D Q := by
                    rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
                    · have c2 := hq _ m1; have c4 := hp _ m2
                      exact ⟨le_antisymm (hp _ j1) (by linarith only [s1, c2]),
                        le_antisymm (hq _ j2) (by linarith only [s2, c4])⟩
                    · have c2 := hq _ m1; have c4 := hp _ m2
                      exact ⟨le_antisymm (by linarith only [s1, c2]) (hp _ j1),
                        le_antisymm (by linarith only [s2, c4]) (hq _ j2)⟩
                  obtain ⟨a1, a2⟩ := hDsub P Q hPQ.1
                  obtain ⟨b1, b2⟩ := hDsub Q P hPQ.2
                  exact Prod.ext (Finset.Subset.antisymm b1 a1) (Finset.Subset.antisymm a2 b2)
                have hgeq : ∀ t P Q, P ∈ paramMaximizers A r c t → Q ∈ paramMaximizers A r c t →
                    g t P = g t Q := by
                  intro t P Q hP hQ
                  rw [hMax] at hP hQ
                  exact le_antisymm (hQ.2 _ hP.1) (hP.2 _ hQ.1)
                have hTopD : ∀ t, ∃ Qs ∈ paramMaximizers A r c t,
                    ∀ Q ∈ paramMaximizers A r c t, Q ≠ Qs → D Q < D Qs := by
                  intro t
                  obtain ⟨Q0, hQ0⟩ := hne t
                  obtain ⟨Qs, hQsM, hQs⟩ := Finset.exists_max_image
                    (Finset.univ.filter (fun Q : Finset ι × Finset κ => Q ∈ paramMaximizers A r c t)) D
                    ⟨Q0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ0⟩⟩
                  have hQsM' : Qs ∈ paramMaximizers A r c t := (Finset.mem_filter.1 hQsM).2
                  have hle : ∀ R ∈ paramMaximizers A r c t, D R ≤ D Qs := fun R hR => hQs R (Finset.mem_filter.2 ⟨Finset.mem_univ _, hR⟩)
                  refine ⟨Qs, hQsM', fun Q hQ hQne => lt_of_le_of_ne (hle Q hQ) (fun heq => hQne ?_)⟩
                  exact hDeq t Q Qs hQ hQsM' (Or.inl ⟨fun R hR => heq ▸ hle R hR, hle⟩)
                have hBotD : ∀ t, ∃ Qs ∈ paramMaximizers A r c t,
                    ∀ Q ∈ paramMaximizers A r c t, Q ≠ Qs → D Qs < D Q := by
                  intro t
                  obtain ⟨Q0, hQ0⟩ := hne t
                  obtain ⟨Qs, hQsM, hQs⟩ := Finset.exists_min_image
                    (Finset.univ.filter (fun Q : Finset ι × Finset κ => Q ∈ paramMaximizers A r c t)) D
                    ⟨Q0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ0⟩⟩
                  have hQsM' : Qs ∈ paramMaximizers A r c t := (Finset.mem_filter.1 hQsM).2
                  have hle : ∀ R ∈ paramMaximizers A r c t, D Qs ≤ D R := fun R hR => hQs R (Finset.mem_filter.2 ⟨Finset.mem_univ _, hR⟩)
                  refine ⟨Qs, hQsM', fun Q hQ hQne => lt_of_le_of_ne (hle Q hQ) (fun heq => hQne ?_)⟩
                  exact hDeq t Q Qs hQ hQsM' (Or.inr ⟨fun R hR => heq ▸ hle R hR, hle⟩)
                have hL : ∀ t Qs, Qs ∈ paramMaximizers A r c t → ∀ᶠ s in 𝓝 t,
                    ∀ Q : Finset ι × Finset κ, SinkhornHall.IsStable A Q.1 Q.2 →
                      Q ∉ paramMaximizers A r c t → g s Q < g s Qs := by
                  intro t Qs hQs
                  rw [Filter.eventually_all]
                  intro Q
                  by_cases hQ : SinkhornHall.IsStable A Q.1 Q.2 ∧ Q ∉ paramMaximizers A r c t
                  · have hlt : g t Q < g t Qs := by
                      have h2 : ¬ ∀ Q' : Finset ι × Finset κ, SinkhornHall.IsStable A Q'.1 Q'.2 →
                          g t Q' ≤ g t Q := fun hall => hQ.2 ((hMax t Q).2 ⟨hQ.1, hall⟩)
                      obtain ⟨Q', hQ'⟩ := not_forall.1 h2
                      obtain ⟨hQ'1, hQ'2⟩ := Classical.not_imp.1 hQ'
                      have := ((hMax t Qs).1 hQs).2 Q' hQ'1
                      linarith only [this, not_le.1 hQ'2]
                    have hcont : Continuous (fun s : ℝ => (g t Qs - g t Q) + (t - s) * (D Qs - D Q)) :=
                      continuous_const.add ((continuous_const.sub continuous_id).mul continuous_const)
                    have hev := (hcont.tendsto t).eventually
                      (lt_mem_nhds (show (0:ℝ) < (g t Qs - g t Q) + (t - t) * (D Qs - D Q) by
                        rw [sub_self, zero_mul, add_zero]; linarith only [hlt]))
                    filter_upwards [hev] with s hs _ _
                    rw [hgD s t Q, hgD s t Qs]
                    linarith only [hs]
                  · exact Filter.Eventually.of_forall (fun s h1 h2 => absurd ⟨h1, h2⟩ hQ)
                have hUq : ∀ t s Qs, Qs ∈ paramMaximizers A r c t → s ∈ Set.Icc (0:ℝ) 1 →
                    (∀ Q : Finset ι × Finset κ, SinkhornHall.IsStable A Q.1 Q.2 →
                      Q ∉ paramMaximizers A r c t → g s Q < g s Qs) →
                    (∀ Q ∈ paramMaximizers A r c t, Q ≠ Qs → g s Q < g s Qs) →
                    IsExtremeStable A r c Qs.1 Qs.2 := by
                  intro t s Qs hQs hs h1 h2
                  have hst : SinkhornHall.IsStable A Qs.1 Qs.2 := ((hMax t Qs).1 hQs).1
                  have hlt : ∀ Q : Finset ι × Finset κ, SinkhornHall.IsStable A Q.1 Q.2 → Q ≠ Qs →
                      g s Q < g s Qs := by
                    intro Q hQ hne
                    by_cases hm : Q ∈ paramMaximizers A r c t
                    · exact h2 Q hm hne
                    · exact h1 Q hQ hm
                  have hQsS : Qs ∈ paramMaximizers A r c s := by
                    refine (hMax s Qs).2 ⟨hst, fun Q' hQ' => ?_⟩
                    by_cases he : Q' = Qs
                    · rw [he]
                    · exact (hlt Q' hQ' he).le
                  refine hU Qs.1 Qs.2 s hs hQsS (fun Q hQ => ?_)
                  by_contra hne
                  have hQ' := (hMax s Q).1 hQ
                  exact absurd (hQ'.2 Qs hst) (not_le.2 (hlt Q hQ'.1 hne))
                have hTop : ∀ t, 0 < t → t ≤ 1 → ∃ Qs ∈ paramMaximizers A r c t,
                    (∀ Q ∈ paramMaximizers A r c t, Q ≠ Qs → D Q < D Qs) ∧ IsExtremeStable A r c Qs.1 Qs.2 := by
                  intro t ht0 ht1
                  obtain ⟨Qs, hQs, hD'⟩ := hTopD t
                  refine ⟨Qs, hQs, hD', ?_⟩
                  have ev : ∀ᶠ s in 𝓝[<] t, ((∀ Q : Finset ι × Finset κ, SinkhornHall.IsStable A Q.1 Q.2 →
                      Q ∉ paramMaximizers A r c t → g s Q < g s Qs) ∧ 0 < s) ∧ s ∈ Set.Iio t :=
                    (((hL t Qs hQs).and (Ioi_mem_nhds ht0)).filter_mono nhdsWithin_le_nhds).and
                      self_mem_nhdsWithin
                  obtain ⟨s, ⟨hs1, hs0⟩, hst⟩ := ev.exists
                  have hst' : s < t := hst
                  refine hUq t s Qs hQs ⟨hs0.le, (hst'.trans_le ht1).le⟩ hs1 (fun Q hQ hne => ?_)
                  rw [hgD s t Q, hgD s t Qs, hgeq t Q Qs hQ hQs]
                  exact add_lt_add_right (mul_lt_mul_of_pos_left (hD' Q hQ hne) (sub_pos.2 hst')) _
                have hBot : ∀ t, 0 ≤ t → t < 1 → ∃ Qs ∈ paramMaximizers A r c t,
                    (∀ Q ∈ paramMaximizers A r c t, Q ≠ Qs → D Qs < D Q) ∧ IsExtremeStable A r c Qs.1 Qs.2 := by
                  intro t ht0 ht1
                  obtain ⟨Qs, hQs, hD'⟩ := hBotD t
                  refine ⟨Qs, hQs, hD', ?_⟩
                  have ev : ∀ᶠ s in 𝓝[>] t, ((∀ Q : Finset ι × Finset κ, SinkhornHall.IsStable A Q.1 Q.2 →
                      Q ∉ paramMaximizers A r c t → g s Q < g s Qs) ∧ s < 1) ∧ s ∈ Set.Ioi t :=
                    (((hL t Qs hQs).and (Iio_mem_nhds ht1)).filter_mono nhdsWithin_le_nhds).and
                      self_mem_nhdsWithin
                  obtain ⟨s, ⟨hs1, hs0⟩, hst⟩ := ev.exists
                  have hst' : t < s := hst
                  refine hUq t s Qs hQs ⟨ht0.trans hst'.le, hs0.le⟩ hs1 (fun Q hQ hne => ?_)
                  rw [hgD s t Q, hgD s t Qs, hgeq t Q Qs hQ hQs]
                  exact add_lt_add_right (mul_lt_mul_of_neg_left (hD' Q hQ hne) (sub_neg.2 hst')) _
                have hZero : ∀ Q ∈ paramMaximizers A r c 0, Q = (Finset.univ, ∅) := by
                  intro Q hQ
                  rw [hMax] at hQ
                  have h := hQ.2 (Finset.univ, ∅) (fun i _ j hj => absurd hj (Finset.notMem_empty j))
                  rw [hg, hg, sub_zero, one_mul, one_mul, zero_mul, zero_mul, add_zero, add_zero] at h
                  have h1 : Q.1 = Finset.univ := by
                    by_contra hne
                    obtain ⟨x, hx⟩ := not_forall.1 (fun hall => hne (Finset.eq_univ_iff_forall.2 hall))
                    have := Finset.sum_lt_sum_of_subset (Finset.subset_univ Q.1) (Finset.mem_univ x) hx
                      (hr x) (fun j _ _ => (hr j).le)
                    exact absurd h (not_le.2 this)
                  have h2 : Q.2 = ∅ := by
                    rw [Finset.eq_empty_iff_forall_notMem]
                    intro j hj
                    obtain ⟨i, hi⟩ := hcol j
                    exact hQ.1 i (h1 ▸ Finset.mem_univ i) j hj hi
                  exact Prod.ext h1 h2
                have hOne : ∀ Q ∈ paramMaximizers A r c 1, Q = (∅, Finset.univ) := by
                  intro Q hQ
                  rw [hMax] at hQ
                  have h := hQ.2 (∅, Finset.univ) (fun i hi _ _ => absurd hi (Finset.notMem_empty i))
                  rw [hg, hg, sub_self, one_mul, one_mul, zero_mul, zero_mul, zero_add, zero_add] at h
                  have h2 : Q.2 = Finset.univ := by
                    by_contra hne
                    obtain ⟨x, hx⟩ := not_forall.1 (fun hall => hne (Finset.eq_univ_iff_forall.2 hall))
                    have := Finset.sum_lt_sum_of_subset (Finset.subset_univ Q.2) (Finset.mem_univ x) hx
                      (hc x) (fun j _ _ => (hc j).le)
                    exact absurd h (not_le.2 this)
                  have h1 : Q.1 = ∅ := by
                    rw [Finset.eq_empty_iff_forall_notMem]
                    intro i hi
                    obtain ⟨j, hj⟩ := hrow i
                    exact hQ.1 i hi j (h2 ▸ Finset.mem_univ j) hj
                  exact Prod.ext h1 h2
                refine ⟨fun t ht => ?_, fun t ht Q hQ Q' hQ' hQQ' => ?_⟩
                · rcases lt_or_eq_of_le ht.2 with h | h
                  · obtain ⟨Qs, hQs, -, hE⟩ := hBot t ht.1 h
                    exact ⟨Qs.1, Qs.2, hE, hQs⟩
                  · obtain ⟨Qs, hQs, -, hE⟩ := hTop t (h ▸ one_pos) h.le
                    exact ⟨Qs.1, Qs.2, hE, hQs⟩
                · rcases eq_or_lt_of_le ht.1 with h0 | h0
                  · subst h0
                    exact absurd ((hZero Q hQ).trans (hZero Q' hQ').symm) hQQ'
                  rcases lt_or_eq_of_le ht.2 with h1 | h1
                  swap
                  · subst h1
                    exact absurd ((hOne Q hQ).trans (hOne Q' hQ').symm) hQQ'
                  obtain ⟨Qt, hQt, hDt, hEt⟩ := hTop t h0 ht.2
                  obtain ⟨Qb, hQb, hDb, hEb⟩ := hBot t ht.1 h1
                  have hne : Qt ≠ Qb := by
                    intro heq
                    subst heq
                    by_cases hq : Q = Qt
                    · have hq' : Q' ≠ Qt := fun h => hQQ' (hq.trans h.symm)
                      exact lt_asymm (hDt Q' hQ' hq') (hDb Q' hQ' hq')
                    · exact lt_asymm (hDt Q hQ hq) (hDb Q hQ hq)
                  exact ⟨Qt.1, Qt.2, Qb.1, Qb.2, hEt, hEb, hQt, hQb, hne⟩

              set_option maxHeartbeats 0 in
              have partA2a : ∀ (hE : (∀ (X : Finset ι) (Y : Finset κ), IsExtremeStable A r c X Y ↔
                  ∃ t ∈ Set.Icc (0:ℝ) 1, (X, Y) ∈ paramMaximizers A r c t ∧
                    ∀ Q ∈ paramMaximizers A r c t, Q = (X, Y))), (Nonempty (ExtremeChain A r c)) := by
                intro hE
                clear partA1 partA1cd
                classical
                have L1 : ∀ (X X' : Finset ι) (Y Y' : Finset κ) (t t' : ℝ), t ≤ t' →
                    (X, Y) ∈ paramMaximizers A r c t → (X', Y') ∈ paramMaximizers A r c t' →
                    (∀ Q ∈ paramMaximizers A r c t', Q = (X', Y')) → X' ⊆ X ∧ Y ⊆ Y' := by
                  intro X X' Y Y' t t' htt hP hP' hu'
                  have hW : SinkhornHall.IsStable A (X ∩ X') (Y ∪ Y') := by
                    intro i hi j hj
                    rcases Finset.mem_union.1 hj with hj | hj
                    · exact hP.1 i (Finset.mem_inter.1 hi).1 j hj
                    · exact hP'.1 i (Finset.mem_inter.1 hi).2 j hj
                  have hU : SinkhornHall.IsStable A (X ∪ X') (Y ∩ Y') := by
                    intro i hi j hj
                    rcases Finset.mem_union.1 hi with hi | hi
                    · exact hP.1 i hi j (Finset.mem_inter.1 hj).1
                    · exact hP'.1 i hi j (Finset.mem_inter.1 hj).2
                  have e1 : ∑ i ∈ X ∪ X', r i = ∑ i ∈ X, r i + ∑ i ∈ X' \ X, r i := by
                    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
                  have e1' : ∑ i ∈ X ∩ X', r i = ∑ i ∈ X', r i - ∑ i ∈ X' \ X, r i := by
                    rw [eq_sub_iff_add_eq, Finset.inter_comm, Finset.sum_inter_add_sum_sdiff]
                  have e2 : ∑ j ∈ Y ∪ Y', c j = ∑ j ∈ Y', c j + ∑ j ∈ Y \ Y', c j := by
                    rw [Finset.union_comm, ← Finset.sum_union Finset.disjoint_sdiff,
                      Finset.union_sdiff_self_eq_union]
                  have e2' : ∑ j ∈ Y ∩ Y', c j = ∑ j ∈ Y, c j - ∑ j ∈ Y \ Y', c j := by
                    rw [eq_sub_iff_add_eq, Finset.sum_inter_add_sum_sdiff]
                  have a1 := hP.2 _ _ hU
                  have a2 := hP'.2 _ _ hW
                  have p0 : 0 ≤ ∑ i ∈ X' \ X, r i := Finset.sum_nonneg (fun i _ => (hr i).le)
                  have q0 : 0 ≤ ∑ j ∈ Y \ Y', c j := Finset.sum_nonneg (fun j _ => (hc j).le)
                  rw [e1, e2'] at a1
                  rw [e1', e2] at a2
                  have hm : (X ∩ X', Y ∪ Y') ∈ paramMaximizers A r c t' := by
                    refine ⟨hW, fun X'' Y'' h => ?_⟩
                    have := hP'.2 X'' Y'' h
                    rw [e1', e2]
                    linarith only [this, a1, a2, mul_nonneg (sub_nonneg.2 htt) p0, mul_nonneg (sub_nonneg.2 htt) q0]
                  have := hu' _ hm
                  simp only [Prod.mk.injEq] at this
                  refine ⟨?_, ?_⟩
                  · rw [← this.1]; exact Finset.inter_subset_left
                  · rw [← this.2]; exact Finset.subset_union_left
                have L2 : ∀ (X X' : Finset ι) (Y Y' : Finset κ) (t t' : ℝ), 0 ≤ t → t ≤ t' → t' ≤ 1 →
                    (X, Y) ∈ paramMaximizers A r c t → (∀ Q ∈ paramMaximizers A r c t, Q = (X, Y)) →
                    (X', Y') ∈ paramMaximizers A r c t' →
                    (∀ Q ∈ paramMaximizers A r c t', Q = (X', Y')) → (X, Y) ≠ (X', Y') →
                    X' ⊂ X ∧ Y ⊂ Y' := by
                  intro X X' Y Y' t t' h0 htt h1 hP hu hP' hu' hne
                  obtain ⟨hX, hY⟩ := L1 X X' Y Y' t t' htt hP hP' hu'
                  refine ⟨Finset.ssubset_iff_subset_ne.2 ⟨hX, ?_⟩, Finset.ssubset_iff_subset_ne.2 ⟨hY, ?_⟩⟩
                  · intro hXX
                    rw [hXX] at hP' hne
                    have hc0 : ∑ j ∈ Y, c j ≤ ∑ j ∈ Y', c j :=
                      Finset.sum_le_sum_of_subset_of_nonneg hY (fun j _ _ => (hc j).le)
                    have hm : (X, Y') ∈ paramMaximizers A r c t := by
                      refine ⟨hP'.1, fun X'' Y'' h => ?_⟩
                      have := hP.2 X'' Y'' h
                      simp only at this ⊢
                      linarith only [this, mul_nonneg h0 (sub_nonneg.2 hc0)]
                    exact hne (hu _ hm).symm
                  · intro hYY
                    rw [← hYY] at hP' hu' hne
                    have hr0 : ∑ i ∈ X', r i ≤ ∑ i ∈ X, r i :=
                      Finset.sum_le_sum_of_subset_of_nonneg hX (fun i _ _ => (hr i).le)
                    have hm : (X, Y) ∈ paramMaximizers A r c t' := by
                      refine ⟨hP.1, fun X'' Y'' h => ?_⟩
                      have := hP'.2 X'' Y'' h
                      simp only at this ⊢
                      linarith only [this, mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hr0)]
                    exact hne (hu' _ hm)
                have L3 : ∀ P P' : Finset ι × Finset κ, IsExtremeStable A r c P.1 P.2 →
                    IsExtremeStable A r c P'.1 P'.2 → P ≠ P' →
                    (P'.1 ⊂ P.1 ∧ P.2 ⊂ P'.2) ∨ (P.1 ⊂ P'.1 ∧ P'.2 ⊂ P.2) := by
                  rintro ⟨X, Y⟩ ⟨X', Y'⟩ h h' hne
                  obtain ⟨t, ht, hP, hu⟩ := (hE X Y).1 h
                  obtain ⟨t', ht', hP', hu'⟩ := (hE X' Y').1 h'
                  rcases le_total t t' with htt | htt
                  · exact Or.inl (L2 X X' Y Y' t t' ht.1 htt ht'.2 hP hu hP' hu' hne)
                  · exact Or.inr (L2 X' X Y' Y t' t ht'.1 htt ht.2 hP' hu' hP hu (Ne.symm hne))
                have L4 : ∀ P P' : Finset ι × Finset κ, IsExtremeStable A r c P.1 P.2 →
                    IsExtremeStable A r c P'.1 P'.2 → P.2.card < P'.2.card → P'.1 ⊂ P.1 ∧ P.2 ⊂ P'.2 := by
                  intro P P' h h' hlt
                  have hne : P ≠ P' := by rintro rfl; exact lt_irrefl _ hlt
                  rcases L3 P P' h h' hne with H | H
                  · exact H
                  · have := Finset.card_lt_card H.2; omega
                have L5 : ∀ P P' : Finset ι × Finset κ, IsExtremeStable A r c P.1 P.2 →
                    IsExtremeStable A r c P'.1 P'.2 → P.2.card = P'.2.card → P = P' := by
                  intro P P' h h' heq
                  by_contra hne
                  rcases L3 P P' h h' hne with H | H
                  · have := Finset.card_lt_card H.2; omega
                  · have := Finset.card_lt_card H.2; omega
                let E : Finset (Finset ι × Finset κ) :=
                  Finset.univ.filter (fun P => IsExtremeStable A r c P.1 P.2)
                have hmemE : ∀ P, P ∈ E ↔ IsExtremeStable A r c P.1 P.2 := fun P => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
                have h0 : IsExtremeStable A r c Finset.univ ∅ := by
                  rw [hE]
                  refine ⟨0, ⟨le_refl _, zero_le_one⟩,
                    ⟨fun i _ j hj => absurd hj (Finset.notMem_empty j), fun X' Y' _ => ?_⟩, ?_⟩
                  · simp only [sub_zero, one_mul, zero_mul, add_zero]
                    exact Finset.sum_le_univ_sum_of_nonneg (fun i => (hr i).le)
                  · rintro ⟨X', Y'⟩ ⟨hst, hmax⟩
                    have hX : X' = Finset.univ := by
                      by_contra hne
                      obtain ⟨i, hi⟩ : ∃ i, i ∉ X' := by
                        by_contra h; exact hne (Finset.eq_univ_iff_forall.2 fun i => not_not.1 fun hi => h ⟨i, hi⟩)
                      have := hmax Finset.univ ∅ (fun i _ j hj => absurd hj (Finset.notMem_empty j))
                      simp only [sub_zero, one_mul, zero_mul, add_zero, Finset.sum_empty] at this
                      have h2 : ∑ i ∈ X', r i < ∑ i, r i :=
                        Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ i) hi (hr i)
                          (fun j _ _ => (hr j).le)
                      linarith
                    subst hX
                    have hY : Y' = ∅ := by
                      rw [Finset.eq_empty_iff_forall_notMem]
                      intro j hj
                      obtain ⟨i, hi⟩ := hcol j
                      exact hst i (Finset.mem_univ i) j hj hi
                    rw [hY]
                let s : Finset ℕ := E.image (fun P => P.2.card)
                have hsne : s.Nonempty := ⟨_, Finset.mem_image_of_mem _ ((hmemE (Finset.univ, ∅)).2 h0)⟩
                obtain ⟨θ, hθ⟩ : ∃ θ, s.card = θ + 1 := ⟨s.card - 1, by have := hsne.card_pos; omega⟩
                have hex : ∀ m : Fin (θ + 1), ∃ P ∈ E, P.2.card = s.orderEmbOfFin hθ m :=
                  fun m => Finset.mem_image.1 (Finset.orderEmbOfFin_mem s hθ m)
                let P : Fin (θ + 1) → Finset ι × Finset κ := fun m => Classical.choose (hex m)
                have hP : ∀ m, P m ∈ E ∧ (P m).2.card = s.orderEmbOfFin hθ m :=
                  fun m => Classical.choose_spec (hex m)
                refine ⟨⟨θ, fun m => (P m).1, fun m => (P m).2, fun m => (hmemE _).1 (hP m).1, ?_, ?_, ?_⟩⟩
                · intro X' Y' h
                  have hm : (X', Y').2.card ∈ Set.range (s.orderEmbOfFin hθ) := by
                    rw [Finset.range_orderEmbOfFin]
                    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ ((hmemE _).2 h))
                  obtain ⟨m, hm⟩ := hm
                  refine ⟨m, ?_⟩
                  have := L5 (P m) (X', Y') ((hmemE _).1 (hP m).1) h (by rw [(hP m).2]; exact hm)
                  rw [this]; exact ⟨rfl, rfl⟩
                · intro m m' hmm
                  have hlt : (P m).2.card < (P m').2.card := by
                    rw [(hP m).2, (hP m').2]; exact (s.orderEmbOfFin hθ).strictMono hmm
                  exact (L4 _ _ ((hmemE _).1 (hP m).1) ((hmemE _).1 (hP m').1) hlt).1
                · intro m m' hmm
                  have hlt : (P m).2.card < (P m').2.card := by
                    rw [(hP m).2, (hP m').2]; exact (s.orderEmbOfFin hθ).strictMono hmm
                  exact (L4 _ _ ((hmemE _).1 (hP m).1) ((hmemE _).1 (hP m').1) hlt).2

              set_option maxHeartbeats 0 in
              have partA2b : ∀ (hE : (∀ (X : Finset ι) (Y : Finset κ), IsExtremeStable A r c X Y ↔
                  ∃ t ∈ Set.Icc (0:ℝ) 1, (X, Y) ∈ paramMaximizers A r c t ∧
                    ∀ Q ∈ paramMaximizers A r c t, Q = (X, Y))) (hEc : (∀ t ∈ Set.Icc (0:ℝ) 1, ∃ (X : Finset ι) (Y : Finset κ),
                    IsExtremeStable A r c X Y ∧ (X, Y) ∈ paramMaximizers A r c t)) (hEd : (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ Q ∈ paramMaximizers A r c t, ∀ Q' ∈ paramMaximizers A r c t,
                    Q ≠ Q' → ∃ (X : Finset ι) (Y : Finset κ) (X' : Finset ι) (Y' : Finset κ),
                      IsExtremeStable A r c X Y ∧ IsExtremeStable A r c X' Y' ∧
                      (X, Y) ∈ paramMaximizers A r c t ∧ (X', Y') ∈ paramMaximizers A r c t ∧
                      (X, Y) ≠ (X', Y'))) (ch : ExtremeChain A r c), (Nonempty (RefinedChain ch)) := by
                intro hE hEc hEd ch
                clear partA1 partA1cd partA2a
                classical
                have insX : ∀ (F : ℕ → Finset ι) (X' : Finset ι) (n a : ℕ), a < n →
                    (∀ i j, i < j → j ≤ n → F j < F i) → X' < F a → F (a + 1) < X' →
                    ∀ i j, i < j → j ≤ n + 1 →
                      (if j ≤ a then F j else if j = a + 1 then X' else F (j - 1)) <
                      (if i ≤ a then F i else if i = a + 1 then X' else F (i - 1)) := by
                  intro F X' n a ha hF hXa hXb i j hij hj
                  have hF' : ∀ i j, i ≤ j → j ≤ n → F j ≤ F i := by
                    intro i j hij hj; rcases hij.lt_or_eq with h | h
                    · exact (hF i j h hj).le
                    · rw [h]
                  by_cases hja : j ≤ a
                  · rw [if_pos hja, if_pos (by omega : i ≤ a)]; exact hF i j hij (by omega)
                  · rw [if_neg hja]
                    by_cases hj1 : j = a + 1
                    · rw [if_pos hj1]
                      have hia : i ≤ a := by omega
                      rw [if_pos hia]; exact lt_of_lt_of_le hXa (hF' i a hia ha.le)
                    · rw [if_neg hj1]
                      by_cases hia : i ≤ a
                      · rw [if_pos hia]; exact hF i (j - 1) (by omega) (by omega)
                      · rw [if_neg hia]
                        by_cases hi1 : i = a + 1
                        · rw [if_pos hi1]
                          exact lt_of_le_of_lt (hF' (a + 1) (j - 1) (by omega) (by omega)) hXb
                        · rw [if_neg hi1]; exact hF (i - 1) (j - 1) (by omega) (by omega)
                have insY : ∀ (F : ℕ → Finset κ) (X' : Finset κ) (n a : ℕ), a < n →
                    (∀ i j, i < j → j ≤ n → F i < F j) → F a < X' → X' < F (a + 1) →
                    ∀ i j, i < j → j ≤ n + 1 →
                      (if i ≤ a then F i else if i = a + 1 then X' else F (i - 1)) <
                      (if j ≤ a then F j else if j = a + 1 then X' else F (j - 1)) := by
                  intro F X' n a ha hF hXa hXb i j hij hj
                  have hF' : ∀ i j, i ≤ j → j ≤ n → F i ≤ F j := by
                    intro i j hij hj; rcases hij.lt_or_eq with h | h
                    · exact (hF i j h hj).le
                    · rw [h]
                  by_cases hja : j ≤ a
                  · rw [if_pos hja, if_pos (by omega : i ≤ a)]; exact hF i j hij (by omega)
                  · rw [if_neg hja]
                    by_cases hj1 : j = a + 1
                    · rw [if_pos hj1]
                      have hia : i ≤ a := by omega
                      rw [if_pos hia]; exact lt_of_le_of_lt (hF' i a hia ha.le) hXa
                    · rw [if_neg hj1]
                      by_cases hia : i ≤ a
                      · rw [if_pos hia]; exact hF i (j - 1) (by omega) (by omega)
                      · rw [if_neg hia]
                        by_cases hi1 : i = a + 1
                        · rw [if_pos hi1]
                          exact lt_of_lt_of_le hXb (hF' (a + 1) (j - 1) (by omega) (by omega))
                        · rw [if_neg hi1]; exact hF (i - 1) (j - 1) (by omega) (by omega)
                -- strict sums
                have hsr : ∀ U V : Finset ι, U < V → ∑ i ∈ U, r i < ∑ i ∈ V, r i := by
                  intro U V h
                  obtain ⟨i, hiV, hiU⟩ := Finset.exists_of_ssubset h
                  exact Finset.sum_lt_sum_of_subset h.1 hiV hiU (hr i) (fun j _ _ => (hr j).le)
                have hsc : ∀ U V : Finset κ, U < V → ∑ j ∈ U, c j < ∑ j ∈ V, c j := by
                  intro U V h
                  obtain ⟨i, hiV, hiU⟩ := Finset.exists_of_ssubset h
                  exact Finset.sum_lt_sum_of_subset h.1 hiV hiU (hc i) (fun j _ _ => (hc j).le)
                obtain ⟨x, hx⟩ : ∃ x : Fin (ch.θ + 1) → ℝ, ∀ m, x m = ∑ i ∈ ch.X m, r i := ⟨_, fun _ => rfl⟩
                obtain ⟨y, hy⟩ : ∃ y : Fin (ch.θ + 1) → ℝ, ∀ m, y m = ∑ j ∈ ch.Y m, c j := ⟨_, fun _ => rfl⟩
                have hxa : ∀ m m', m < m' → x m' < x m := by
                  intro m m' h; rw [hx, hx]; exact hsr _ _ (ch.X_anti h)
                have hym : ∀ m m', m < m' → y m < y m' := by
                  intro m m' h; rw [hy, hy]; exact hsc _ _ (ch.Y_mono h)
                have hxa' : ∀ m m', m ≤ m' → x m' ≤ x m := by
                  intro m m' h; rcases h.lt_or_eq with h | h
                  · exact (hxa _ _ h).le
                  · rw [h]
                have hym' : ∀ m m', m ≤ m' → y m ≤ y m' := by
                  intro m m' h; rcases h.lt_or_eq with h | h
                  · exact (hym _ _ h).le
                  · rw [h]
                -- monotone differences
                have Dle : ∀ m m', m ≤ m' → ∀ s s' : ℝ, s ≤ s' →
                    ((1 - s) * x m' + s * y m') - ((1 - s) * x m + s * y m) ≤
                    ((1 - s') * x m' + s' * y m') - ((1 - s') * x m + s' * y m) := by
                  intro m m' h s s' hs
                  have := mul_nonneg (sub_nonneg.2 hs) (add_nonneg (sub_nonneg.2 (hxa' _ _ h))
                    (sub_nonneg.2 (hym' _ _ h)))
                  linear_combination this
                -- membership in Max via chain values
                have memIff : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ m, (ch.X m, ch.Y m) ∈ paramMaximizers A r c s ↔
                    ∀ m', (1 - s) * x m' + s * y m' ≤ (1 - s) * x m + s * y m := by
                  intro s hs m
                  constructor
                  · intro h m'
                    rw [hx, hy, hx, hy]
                    exact h.2 _ _ (ch.extreme m').1
                  · intro h
                    refine ⟨(ch.extreme m).1, ?_⟩
                    intro X' Y' hst
                    obtain ⟨X, Y, hXY, hmax⟩ := hEc s hs
                    obtain ⟨m'', h1, h2⟩ := ch.complete X Y hXY
                    have := h m''
                    rw [hx, hy, hx, hy, h1, h2] at this
                    exact (hmax.2 X' Y' hst).trans this
                have hXinj : Function.Injective ch.X := ch.X_anti.injective
                choose t ht using fun m => (hE _ _).1 (ch.extreme m)
                have tIcc : ∀ m, t m ∈ Set.Icc (0:ℝ) 1 := fun m => (ht m).1
                have uniq : ∀ m m', m ≠ m' →
                    (1 - t m) * x m' + t m * y m' < (1 - t m) * x m + t m * y m := by
                  intro m m' hne
                  have hle := (memIff _ (tIcc m) m).1 (ht m).2.1 m'
                  rcases hle.lt_or_eq with h | h
                  · exact h
                  · exfalso
                    have hm' : (ch.X m', ch.Y m') ∈ paramMaximizers A r c (t m) := by
                      rw [memIff _ (tIcc m)]
                      intro m''
                      rw [h]; exact (memIff _ (tIcc m) m).1 (ht m).2.1 m''
                    have := (ht m).2.2 _ hm'
                    exact hne (hXinj (congrArg Prod.fst this)).symm
                -- t strictly monotone
                have tmono : ∀ m m', m < m' → t m < t m' := by
                  intro m m' h
                  by_contra hc
                  push Not at hc
                  have h1 := uniq m m' h.ne
                  have h2 := uniq m' m h.ne'
                  have h3 := Dle m m' h.le _ _ hc
                  linarith
                -- the critical parameters
                obtain ⟨lam, hlam⟩ : ∃ lam : Fin ch.θ → ℝ, ∀ k,
                    (1 - lam k) * x k.succ + lam k * y k.succ = (1 - lam k) * x k.castSucc + lam k * y k.castSucc := by
                  refine ⟨fun k => (x k.castSucc - x k.succ) / ((x k.castSucc - x k.succ) + (y k.succ - y k.castSucc)), ?_⟩
                  intro k
                  have h1 := hxa _ _ (show k.castSucc < k.succ from Fin.castSucc_lt_succ)
                  have h2 := hym _ _ (show k.castSucc < k.succ from Fin.castSucc_lt_succ)
                  have hpos : 0 < (x k.castSucc - x k.succ) + (y k.succ - y k.castSucc) := by linarith
                  have hl := div_mul_cancel₀ (x k.castSucc - x k.succ) hpos.ne'
                  show _ = _
                  linear_combination hl
                have lamUniq : ∀ k (s : ℝ),
                    (1 - s) * x k.succ + s * y k.succ = (1 - s) * x k.castSucc + s * y k.castSucc → s = lam k := by
                  intro k s hs
                  have h1 := hxa _ _ (show k.castSucc < k.succ from Fin.castSucc_lt_succ)
                  have h2 := hym _ _ (show k.castSucc < k.succ from Fin.castSucc_lt_succ)
                  have hpos : 0 < (x k.castSucc - x k.succ) + (y k.succ - y k.castSucc) := by linarith
                  have h3 : (s - lam k) * ((x k.castSucc - x k.succ) + (y k.succ - y k.castSucc)) = 0 := by
                    linear_combination hs - hlam k
                  rcases mul_eq_zero.1 h3 with h | h
                  · linarith
                  · exact absurd h hpos.ne'
                have lamBetween : ∀ k, t k.castSucc < lam k ∧ lam k < t k.succ := by
                  intro k
                  have hlt := (show k.castSucc < k.succ from Fin.castSucc_lt_succ)
                  have h1 := uniq _ _ hlt.ne
                  have h2 := uniq _ _ hlt.ne'
                  have hl := hlam k
                  constructor
                  · by_contra hc; push Not at hc
                    have := Dle _ _ hlt.le _ _ hc
                    linarith
                  · by_contra hc; push Not at hc
                    have := Dle _ _ hlt.le _ _ hc
                    linarith
                have lamIcc : ∀ k, lam k ∈ Set.Icc (0:ℝ) 1 := by
                  intro k
                  have h1 := lamBetween k
                  have h2 := tIcc k.castSucc
                  have h3 := tIcc k.succ
                  constructor <;> linarith [h1.1, h1.2, h2.1, h3.2]
                have claimA : ∀ k m, (1 - lam k) * x m + lam k * y m ≤
                    (1 - lam k) * x k.castSucc + lam k * y k.castSucc := by
                  intro k m
                  have hlt : k.castSucc < k.succ := Fin.castSucc_lt_succ
                  have hb := lamBetween k
                  have hl := hlam k
                  rcases le_or_gt m k.castSucc with h | h
                  · rcases h.lt_or_eq with h | h
                    · have h1 := uniq _ _ h.ne'
                      have h2 := Dle _ _ h.le _ _ hb.1.le
                      linarith
                    · rw [h]
                  · have h' : k.succ ≤ m := Fin.castSucc_lt_iff_succ_le.1 h
                    rcases h'.lt_or_eq with h' | h'
                    · have h1 := uniq _ _ h'.ne
                      have h2 := Dle _ _ h'.le _ _ hb.2.le
                      linarith
                    · rw [← h']; linarith
                have memL : ∀ k, (ch.X k.castSucc, ch.Y k.castSucc) ∈ paramMaximizers A r c (lam k) ∧
                    (ch.X k.succ, ch.Y k.succ) ∈ paramMaximizers A r c (lam k) := by
                  intro k
                  refine ⟨(memIff _ (lamIcc k) _).2 (claimA k), (memIff _ (lamIcc k) _).2 ?_⟩
                  intro m; rw [hlam k]; exact claimA k m
                have tmono' : ∀ m m', m ≤ m' → t m ≤ t m' := by
                  intro m m' h; rcases h.lt_or_eq with h | h
                  · exact (tmono _ _ h).le
                  · rw [h]
                have lam_mono : StrictMono lam := by
                  intro k k' hkk
                  have h1 := lamBetween k
                  have h2 := lamBetween k'
                  have h3 : k.succ ≤ k'.castSucc := Fin.succ_le_castSucc_iff.2 hkk
                  have := tmono' _ _ h3
                  linarith [h1.2, h2.1]
                have lam_crit : ∀ k, IsCritical A r c (lam k) := by
                  intro k
                  refine ⟨lamIcc k, _, (memL k).1, _, (memL k).2, ?_⟩
                  intro h
                  have := hXinj (congrArg Prod.fst h)
                  exact (Fin.castSucc_lt_succ (i := k)).ne this
                have key : ∀ (s : ℝ) (a b : Fin (ch.θ + 1)), a < b →
                    (1 - s) * x a + s * y a = (1 - s) * x b + s * y b →
                    (∀ m, (1 - s) * x m + s * y m ≤ (1 - s) * x a + s * y a) → ∃ k, lam k = s := by
                  intro s a b hab heq hall
                  have hb : (b : ℕ) = a + 1 := by
                    by_contra hne
                    have hab' : (a : ℕ) < b := hab
                    let m : Fin (ch.θ + 1) := ⟨a + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hab') b.isLt⟩
                    have ham : a < m := Fin.lt_def.2 (Nat.lt_succ_self _)
                    have hmb : m < b := Fin.lt_def.2 (lt_of_le_of_ne (Nat.succ_le_of_lt hab') (fun h => hne h.symm))
                    have h1 := hall m
                    have h2 := uniq m a ham.ne'
                    have h3 := uniq m b hmb.ne
                    have h4 : s < t m := by
                      by_contra hc; push Not at hc
                      have := Dle _ _ ham.le _ _ hc
                      linarith
                    have := Dle _ _ hmb.le _ _ h4.le
                    linarith
                  have hak : (a : ℕ) < ch.θ := by
                    have := b.isLt; rw [hb] at this; exact Nat.succ_lt_succ_iff.1 this
                  refine ⟨⟨a, hak⟩, ?_⟩
                  have e1 : (⟨a, hak⟩ : Fin ch.θ).castSucc = a := Fin.ext rfl
                  have e2 : (⟨a, hak⟩ : Fin ch.θ).succ = b := Fin.ext hb.symm
                  symm
                  apply lamUniq
                  rw [e1, e2]; exact heq.symm
                have lam_all : ∀ s, IsCritical A r c s → ∃ k, lam k = s := by
                  rintro s ⟨hs, P, hP, Q, hQ, hne⟩
                  obtain ⟨X, Y, X', Y', hX, hX', hm, hm', hne'⟩ := hEd s hs P hP Q hQ hne
                  obtain ⟨a, ha1, ha2⟩ := ch.complete X Y hX
                  obtain ⟨b, hb1, hb2⟩ := ch.complete X' Y' hX'
                  subst ha1 ha2 hb1 hb2
                  have hab : a ≠ b := by rintro rfl; exact hne' rfl
                  have va := (memIff _ hs _).1 hm
                  have vb := (memIff _ hs _).1 hm'
                  rcases lt_or_gt_of_ne hab with h | h
                  · exact key s a b h (le_antisymm (vb a) (va b)) va
                  · exact key s b a h (le_antisymm (va b) (vb a)) vb
                -- strictness inside Max(s), 0 < s < 1
                have strictFact : ∀ s : ℝ, 0 < s → s < 1 → ∀ (X X' : Finset ι) (Y Y' : Finset κ),
                    (X, Y) ∈ paramMaximizers A r c s → (X', Y') ∈ paramMaximizers A r c s →
                    X' ⊆ X → Y ⊆ Y' → (X', Y') ≠ (X, Y) → X' < X ∧ Y < Y' := by
                  intro s hs0 hs1 X X' Y Y' h h' hXX hYY hne
                  have e1 := h'.2 X Y h.1
                  have e2 := h.2 X' Y' h'.1
                  dsimp only at e1 e2
                  rcases eq_or_ne X' X with hx | hx
                  · subst hx
                    have hy : Y ≠ Y' := fun hh => hne (by rw [hh])
                    have := mul_lt_mul_of_pos_left (hsc _ _ (lt_of_le_of_ne hYY hy)) hs0
                    linarith
                  · rcases eq_or_ne Y Y' with hy | hy
                    · subst hy
                      have := mul_lt_mul_of_pos_left (hsr _ _ (lt_of_le_of_ne hXX hx)) (sub_pos.2 hs1)
                      linarith
                    · exact ⟨lt_of_le_of_ne hXX hx, lt_of_le_of_ne hYY hy⟩
                have lamOpen : ∀ k, 0 < lam k ∧ lam k < 1 := by
                  intro k
                  have h1 := lamBetween k
                  have h2 := tIcc k.castSucc
                  have h3 := tIcc k.succ
                  constructor <;> linarith [h1.1, h1.2, h2.1, h3.2]
                obtain ⟨Sp, hSp⟩ : ∃ Sp : Fin ch.θ → ℕ → (ℕ → Finset ι) × (ℕ → Finset κ) → Prop,
                    ∀ k n F, Sp k n F ↔
                      ((∀ i j, i < j → j ≤ n → F.1 j < F.1 i) ∧ (∀ i j, i < j → j ≤ n → F.2 i < F.2 j) ∧
                      (∀ i ≤ n, (F.1 i, F.2 i) ∈ paramMaximizers A r c (lam k)) ∧
                      F.1 0 = ch.X k.castSucc ∧ F.2 0 = ch.Y k.castSucc ∧
                      F.1 n = ch.X k.succ ∧ F.2 n = ch.Y k.succ) := ⟨_, fun _ _ _ => Iff.rfl⟩
                have hQ1 : ∀ k, ∃ F, Sp k 1 F := by
                  intro k
                  have hlt : k.castSucc < k.succ := Fin.castSucc_lt_succ
                  refine ⟨(fun i => if i = 0 then ch.X k.castSucc else ch.X k.succ,
                    fun i => if i = 0 then ch.Y k.castSucc else ch.Y k.succ), (hSp _ _ _).2 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
                  · intro i j hij hj
                    obtain rfl : i = 0 := Nat.lt_one_iff.1 (lt_of_lt_of_le hij hj)
                    obtain rfl : j = 1 := le_antisymm hj hij
                    exact ch.X_anti hlt
                  · intro i j hij hj
                    obtain rfl : i = 0 := Nat.lt_one_iff.1 (lt_of_lt_of_le hij hj)
                    obtain rfl : j = 1 := le_antisymm hj hij
                    exact ch.Y_mono hlt
                  · intro i hi
                    dsimp only
                    split_ifs
                    · exact (memL k).1
                    · exact (memL k).2
                  · dsimp only; exact if_pos rfl
                  · dsimp only; exact if_pos rfl
                  · dsimp only; exact if_neg one_ne_zero
                  · dsimp only; exact if_neg one_ne_zero
                have hQbound : ∀ k n F, Sp k n F → n ≤ 2 ^ Fintype.card ι := by
                  intro k n F hF
                  replace hF := (hSp _ _ _).1 hF
                  have hinj : Function.Injective (fun i : Fin (n + 1) => F.1 i.val) := by
                    intro i j hij
                    by_contra hne
                    rcases lt_or_gt_of_ne hne with h | h
                    · have := hF.1 i j h (Nat.lt_succ_iff.1 j.isLt)
                      simp only at hij
                      rw [hij] at this; exact lt_irrefl _ this
                    · have := hF.1 j i h (Nat.lt_succ_iff.1 i.isLt)
                      simp only at hij
                      rw [hij] at this; exact lt_irrefl _ this
                  have := Fintype.card_le_of_injective _ hinj
                  rw [Fintype.card_finset, Fintype.card_fin] at this
                  exact Nat.le_of_succ_le this
                have hQext : ∀ k n F, Sp k n F → ∀ a, a < n → ∀ (X' : Finset ι) (Y' : Finset κ),
                    (X', Y') ∈ paramMaximizers A r c (lam k) → X' ⊆ F.1 a → F.1 (a + 1) ⊆ X' →
                    F.2 a ⊆ Y' → Y' ⊆ F.2 (a + 1) → (X', Y') ≠ (F.1 a, F.2 a) →
                    (X', Y') ≠ (F.1 (a + 1), F.2 (a + 1)) → ∃ F', Sp k (n + 1) F' := by
                  intro k n F hF a ha X' Y' hm h1 h2 h3 h4 hne1 hne2
                  replace hF := (hSp _ _ _).1 hF
                  obtain ⟨hF1, hF2, hFm, hF0X, hF0Y, hFnX, hFnY⟩ := hF
                  obtain ⟨hXa, hYa⟩ := strictFact _ (lamOpen k).1 (lamOpen k).2 _ _ _ _
                    (hFm a ha.le) hm h1 h3 hne1
                  obtain ⟨hXb, hYb⟩ := strictFact _ (lamOpen k).1 (lamOpen k).2 _ _ _ _
                    hm (hFm (a + 1) ha) h2 h4 (Ne.symm hne2)
                  refine ⟨(fun i => if i ≤ a then F.1 i else if i = a + 1 then X' else F.1 (i - 1),
                    fun i => if i ≤ a then F.2 i else if i = a + 1 then Y' else F.2 (i - 1)),
                    (hSp _ _ _).2 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
                  · exact insX F.1 X' n a ha hF1 hXa hXb
                  · exact insY F.2 Y' n a ha hF2 hYa hYb
                  · intro i hi
                    dsimp only
                    by_cases h1 : i ≤ a
                    · rw [if_pos h1, if_pos h1]; exact hFm i (le_trans h1 ha.le)
                    · rw [if_neg h1, if_neg h1]
                      by_cases h2 : i = a + 1
                      · rw [if_pos h2, if_pos h2]; exact hm
                      · rw [if_neg h2, if_neg h2]; exact hFm (i - 1) (Nat.sub_le_of_le_add hi)
                  · dsimp only; rw [if_pos (Nat.zero_le a)]; exact hF0X
                  · dsimp only; rw [if_pos (Nat.zero_le a)]; exact hF0Y
                  · dsimp only
                    rw [if_neg (Nat.not_le.2 (Nat.lt_succ_of_lt ha)),
                      if_neg (fun h => ha.ne (Nat.succ.inj h).symm), Nat.add_sub_cancel]
                    exact hFnX
                  · dsimp only
                    rw [if_neg (Nat.not_le.2 (Nat.lt_succ_of_lt ha)),
                      if_neg (fun h => ha.ne (Nat.succ.inj h).symm), Nat.add_sub_cancel]
                    exact hFnY
                obtain ⟨α, hα, hαmax⟩ : ∃ α : Fin ch.θ → ℕ, (∀ k, ∃ F, Sp k (α k) F) ∧
                    ∀ k m, (∃ F, Sp k m F) → m ≤ α k := by
                  refine ⟨fun k => Nat.findGreatest (fun m => ∃ F, Sp k m F) (2 ^ Fintype.card ι),
                    fun k => ?_, fun k m hm => ?_⟩
                  · obtain ⟨F, hF⟩ := hQ1 k
                    exact Nat.findGreatest_spec (P := fun m => ∃ F, Sp k m F) (hQbound k 1 F hF) ⟨F, hF⟩
                  · obtain ⟨F, hF⟩ := hm
                    exact Nat.le_findGreatest (P := fun m => ∃ F, Sp k m F) (hQbound k m F hF) ⟨F, hF⟩
                choose F hF using hα
                have hF' := fun k => (hSp _ _ _).1 (hF k)
                refine ⟨⟨lam, lam_mono, lam_crit, lam_all, α, fun k a => (F k).1 a.val,
                  fun k a => (F k).2 a.val, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
                · intro k a
                  exact (hF' k).2.2.1 a.val (Nat.lt_succ_iff.1 a.isLt)
                · intro k; exact (hF' k).2.2.2.1
                · intro k; exact (hF' k).2.2.2.2.1
                · intro k; exact (hF' k).2.2.2.2.2.1
                · intro k; exact (hF' k).2.2.2.2.2.2
                · intro k i j hij
                  exact (hF' k).1 i j hij (Nat.lt_succ_iff.1 j.isLt)
                · intro k i j hij
                  exact (hF' k).2.1 i j hij (Nat.lt_succ_iff.1 j.isLt)
                · intro k a X' Y' hm h1 h2 h3 h4
                  simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2 h3 h4 ⊢
                  by_contra hne
                  rw [not_or] at hne
                  have := hQext k (α k) (F k) (hF k) a a.isLt X' Y' hm h1 h2 h3 h4
                    (fun h => hne.1 (Prod.mk.inj h)) (fun h => hne.2 (Prod.mk.inj h))
                  exact Nat.not_succ_le_self _ (hαmax k _ this)

              set_option maxHeartbeats 0 in
              have partB1 : ∀ (I : Finset ι) (J : Finset κ) (r' : ι → ℝ) (c' : κ → ℝ) (hI : I.Nonempty) (hJ : J.Nonempty) (hr' : ∀ i, 0 < r' i) (hc' : ∀ j, 0 < c' j) (hsum : ∑ i ∈ I, r' i = ∑ j ∈ J, c' j) (hle : ∀ X ⊆ I, ∀ Y ⊆ J, SinkhornHall.IsStable A X Y →
                  ∑ i ∈ X, r' i + ∑ j ∈ Y, c' j ≤ ∑ i ∈ I, r' i) (heq : ∀ X ⊆ I, ∀ Y ⊆ J, SinkhornHall.IsStable A X Y →
                  ∑ i ∈ X, r' i + ∑ j ∈ Y, c' j = ∑ i ∈ I, r' i → (X = I ∧ Y = ∅) ∨ (X = ∅ ∧ Y = J)), (Scalable (fun (i : {i // i ∈ I}) (j : {j // j ∈ J}) => A i j) (fun i => r' i) (fun j => c' j)) := by
                intro I J r' c' hI hJ hr' hc' hsum hle heq
                clear partA1 partA1cd partA2a partA2b
                clear hrow hcol hr hc r c
                classical
                set B : {i // i ∈ I} → {j // j ∈ J} → ℝ := fun i j => A i j with hBdef
                set r : {i // i ∈ I} → ℝ := fun i => r' i with hrdef
                set c : {j // j ∈ J} → ℝ := fun j => c' j with hcdef
                haveI : Nonempty {i // i ∈ I} := hI.to_subtype
                haveI : Nonempty {j // j ∈ J} := hJ.to_subtype
                have hBnn : ∀ i j, 0 ≤ B i j := fun i j => hA _ _
                have hr : ∀ i, 0 < r i := fun i => hr' _
                have hc : ∀ j, 0 < c j := fun j => hc' _
                have hTI : ∑ i, r i = ∑ i ∈ I, r' i := Finset.sum_coe_sort I r'
                have hTJ : ∑ j, c j = ∑ j ∈ J, c' j := Finset.sum_coe_sort J c'
                have hT : ∑ i, r i = ∑ j, c j := by rw [hTI, hTJ]; exact hsum
                have hrow : ∀ i, ∃ j, 0 < B i j := by
                  intro i
                  by_contra h
                  push_neg at h
                  have hst : SinkhornHall.IsStable A {i.1} J := by
                    intro i' hi' j hj
                    rw [Finset.mem_singleton] at hi'
                    subst hi'
                    exact not_lt.mpr (h ⟨j, hj⟩)
                  have := hle {i.1} (Finset.singleton_subset_iff.mpr i.2) J le_rfl hst
                  rw [Finset.sum_singleton, ← hsum] at this
                  linarith only [this, hr' i.1]
                have hcol : ∀ j, ∃ i, 0 < B i j := by
                  intro j
                  by_contra h
                  push_neg at h
                  have hst : SinkhornHall.IsStable A I {j.1} := by
                    intro i hi j' hj'
                    rw [Finset.mem_singleton] at hj'
                    subst hj'
                    exact not_lt.mpr (h ⟨i, hi⟩)
                  have := hle I le_rfl {j.1} (Finset.singleton_subset_iff.mpr j.2) hst
                  rw [Finset.sum_singleton] at this
                  linarith only [this, hc' j.1]
                have hHall : ∀ X : Finset {i // i ∈ I}, X.Nonempty → X ≠ Finset.univ →
                    ∑ i ∈ X, r i < ∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ X, 0 < B i j), c j := by
                  intro X hXne hXu
                  set G := Finset.univ.filter (fun j : {j // j ∈ J} => ∃ i ∈ X, 0 < B i j) with hG
                  set X0 : Finset ι := X.map (Function.Embedding.subtype _) with hX0
                  set Y0 : Finset κ := Gᶜ.map (Function.Embedding.subtype _) with hY0
                  have hX0I : X0 ⊆ I := by
                    intro x hx; rw [hX0, Finset.mem_map] at hx; obtain ⟨a, _, rfl⟩ := hx; exact a.2
                  have hY0J : Y0 ⊆ J := by
                    intro x hx; rw [hY0, Finset.mem_map] at hx; obtain ⟨a, _, rfl⟩ := hx; exact a.2
                  have hst : SinkhornHall.IsStable A X0 Y0 := by
                    intro i hi j hj hpos
                    rw [hX0, Finset.mem_map] at hi; obtain ⟨a, ha, rfl⟩ := hi
                    rw [hY0, Finset.mem_map] at hj; obtain ⟨b, hb, rfl⟩ := hj
                    rw [Finset.mem_compl] at hb
                    exact hb (by rw [hG, Finset.mem_filter]; exact ⟨Finset.mem_univ _, a, ha, hpos⟩)
                  have hsX : ∑ i ∈ X0, r' i = ∑ i ∈ X, r i := by rw [hX0, Finset.sum_map]; rfl
                  have hsY : ∑ j ∈ Y0, c' j = ∑ j ∈ Gᶜ, c j := by rw [hY0, Finset.sum_map]; rfl
                  have hsplit : ∑ j ∈ G, c j + ∑ j ∈ Gᶜ, c j = ∑ i, r i := by
                    rw [hT]; exact Finset.sum_add_sum_compl _ _
                  have h1 := hle X0 hX0I Y0 hY0J hst
                  rw [hsX, hsY, ← hTI] at h1
                  by_contra hge
                  push_neg at hge
                  have heq' : ∑ i ∈ X0, r' i + ∑ j ∈ Y0, c' j = ∑ i ∈ I, r' i := by
                    rw [hsX, hsY, ← hTI]; linarith only [h1, hge, hsplit]
                  rcases heq X0 hX0I Y0 hY0J hst heq' with ⟨hXI, _⟩ | ⟨hXe, _⟩
                  · apply hXu
                    ext i
                    simp only [Finset.mem_univ, iff_true]
                    have : i.1 ∈ X0 := by rw [hXI]; exact i.2
                    rw [hX0, Finset.mem_map] at this
                    obtain ⟨a, ha, hai⟩ := this
                    have : a = i := Subtype.ext hai
                    rw [← this]; exact ha
                  · rw [hX0, Finset.map_eq_empty] at hXe
                    rw [hXe] at hXne
                    exact Finset.not_nonempty_empty hXne
                obtain ⟨ε, hε, hεle⟩ : ∃ ε > 0, ∀ X : Finset {i // i ∈ I}, X.Nonempty → X ≠ Finset.univ →
                    ∑ i ∈ X, r i + ε ≤ ∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ X, 0 < B i j), c j := by
                  set S := (Finset.univ : Finset (Finset {i // i ∈ I})).filter
                    (fun X => X.Nonempty ∧ X ≠ Finset.univ) with hS
                  rcases S.eq_empty_or_nonempty with hS0 | hS0
                  · refine ⟨1, one_pos, fun X hX1 hX2 => ?_⟩
                    exfalso
                    have : X ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX1, hX2⟩
                    rw [hS0] at this; exact Finset.notMem_empty _ this
                  · obtain ⟨X0, hX0S, hmin⟩ := S.exists_min_image (fun X => ∑ j ∈ Finset.univ.filter
                      (fun j => ∃ i ∈ X, 0 < B i j), c j - ∑ i ∈ X, r i) hS0
                    rw [Finset.mem_filter] at hX0S
                    refine ⟨_, sub_pos.mpr (hHall X0 hX0S.2.1 hX0S.2.2), fun X hX1 hX2 => ?_⟩
                    have := hmin X (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX1, hX2⟩)
                    linarith only [this]
                have hN : ∀ j : {j // j ∈ J}, (Finset.univ.filter (fun i => 0 < B i j)).Nonempty := by
                  intro j; obtain ⟨i, hi⟩ := hcol j; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
                obtain ⟨M, hM⟩ : ∃ M : ({i // i ∈ I} → ℝ) → {j // j ∈ J} → ℝ, ∀ α j,
                    M α j = (Finset.univ.filter (fun i => 0 < B i j)).sup' (hN j) α := ⟨_, fun _ _ => rfl⟩
                obtain ⟨mx, hmx⟩ : ∃ mx : ({i // i ∈ I} → ℝ) → ℝ, ∀ α,
                    mx α = Finset.univ.sup' Finset.univ_nonempty α := ⟨_, fun _ => rfl⟩
                obtain ⟨mn, hmn⟩ : ∃ mn : ({i // i ∈ I} → ℝ) → ℝ, ∀ α,
                    mn α = Finset.univ.inf' Finset.univ_nonempty α := ⟨_, fun _ => rfl⟩
                have hM_le : ∀ α j i, 0 < B i j → α i ≤ M α j := by
                  intro α j i hi; rw [hM]; exact Finset.le_sup' α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
                have hM_ex : ∀ α j, ∃ i, 0 < B i j ∧ M α j = α i := by
                  intro α j
                  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' (hN j) α
                  exact ⟨i, (Finset.mem_filter.mp hi).2, by rw [hM, he]⟩
                have hM_lub : ∀ α j x, (∀ i, 0 < B i j → α i ≤ x) → M α j ≤ x := by
                  intro α j x h; rw [hM]; exact Finset.sup'_le _ _ (fun i hi => h i (Finset.mem_filter.mp hi).2)
                have hmx_le : ∀ α i, α i ≤ mx α := by
                  intro α i; rw [hmx]; exact Finset.le_sup' α (Finset.mem_univ _)
                have hmx_ex : ∀ α, ∃ i, mx α = α i := by
                  intro α; obtain ⟨i, _, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty α
                  exact ⟨i, by rw [hmx, he]⟩
                have hmn_le : ∀ α i, mn α ≤ α i := by
                  intro α i; rw [hmn]; exact Finset.inf'_le α (Finset.mem_univ _)
                have hmn_ex : ∀ α, ∃ i, mn α = α i := by
                  intro α; obtain ⟨i, _, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty α
                  exact ⟨i, by rw [hmn, he]⟩
                have hPhi : ∀ n : ℕ, ∀ α : {i // i ∈ I} → ℝ, (Finset.univ.image α).card = n →
                    ∑ i, r i * α i - ∑ j, c j * M α j ≤ -ε * (mx α - mn α) := by
                  intro n
                  induction n using Nat.strong_induction_on with
                  | _ n ih =>
                  intro α hcard
                  by_cases hconst : ∀ i, α i = mx α
                  · have h1 : ∀ j, M α j = mx α := by
                      intro j; obtain ⟨i, _, hi⟩ := hM_ex α j; rw [hi, hconst]
                    have h2 : mn α = mx α := by obtain ⟨i, hi⟩ := hmn_ex α; rw [hi, hconst]
                    have e1 : ∑ i, r i * α i = mx α * ∑ i, r i := by
                      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [hconst i]; ring
                    have e2 : ∑ j, c j * M α j = mx α * ∑ j, c j := by
                      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; rw [h1 j]; ring
                    rw [e1, e2, hT, h2, sub_self, sub_self, mul_zero]
                  · push_neg at hconst
                    obtain ⟨i1, hi1⟩ := hconst
                    obtain ⟨i0, hi0⟩ := hmx_ex α
                    set m := mx α with hm
                    have hlt1 : α i1 < m := lt_of_le_of_ne (hmx_le α i1) hi1
                    set Xc := Finset.univ.filter (fun i => α i ≠ m) with hXc
                    have hXcne : Xc.Nonempty := ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩⟩
                    set m' := Xc.sup' hXcne α with hm'
                    obtain ⟨i2, hi2, hi2e0⟩ := Finset.exists_mem_eq_sup' hXcne α
                    have hi2e : m' = α i2 := hi2e0
                    have hi2m : α i2 ≠ m := (Finset.mem_filter.mp hi2).2
                    have hm'lt : m' < m := by
                      rw [hi2e]; exact lt_of_le_of_ne (hmx_le α i2) hi2m
                    have hle_m' : ∀ i, α i ≠ m → α i ≤ m' := fun i hi =>
                      Finset.le_sup' α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
                    set α' : {i // i ∈ I} → ℝ := fun i => if α i = m then m' else α i with hα'
                    set X := Finset.univ.filter (fun i => α i = m) with hX
                    set G := Finset.univ.filter (fun j => ∃ i ∈ X, 0 < B i j) with hG
                    have hXne : X.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0.symm⟩⟩
                    have hXu : X ≠ Finset.univ := by
                      intro h
                      have : i1 ∈ X := h ▸ Finset.mem_univ _
                      exact hi1 (Finset.mem_filter.mp this).2
                    have hcardlt : (Finset.univ.image α').card < n := by
                      rw [← hcard]
                      have hsub : Finset.univ.image α' ⊆ (Finset.univ.image α).erase m := by
                        intro y hy
                        rw [Finset.mem_image] at hy
                        obtain ⟨a, _, rfl⟩ := hy
                        rw [Finset.mem_erase, Finset.mem_image]
                        by_cases ha : α a = m
                        · simp only [hα', if_pos ha]
                          exact ⟨hm'lt.ne, i2, Finset.mem_univ _, hi2e.symm⟩
                        · simp only [hα', if_neg ha]
                          exact ⟨ha, a, Finset.mem_univ _, rfl⟩
                      calc (Finset.univ.image α').card ≤ ((Finset.univ.image α).erase m).card :=
                            Finset.card_le_card hsub
                        _ < (Finset.univ.image α).card :=
                            Finset.card_erase_lt_of_mem (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, hi0.symm⟩)
                    have hrsum : ∑ i, r i * α i = ∑ i, r i * α' i + (m - m') * ∑ i ∈ X, r i := by
                      rw [hX, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
                      apply Finset.sum_congr rfl; intro i _
                      by_cases h : α i = m
                      · simp only [hα', if_pos h]; rw [h]; ring
                      · simp only [hα', if_neg h]; ring
                    have hcsum : ∑ j, c j * M α j = ∑ j, c j * M α' j + (m - m') * ∑ j ∈ G, c j := by
                      rw [hG, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
                      apply Finset.sum_congr rfl; intro j _
                      by_cases hj : ∃ i ∈ X, 0 < B i j
                      · obtain ⟨i, hiX, hiB⟩ := hj
                        have hαi : α i = m := (Finset.mem_filter.mp hiX).2
                        have e1 : M α j = m := le_antisymm (hM_lub α j m (fun i _ => hmx_le α i))
                          (by rw [← hαi]; exact hM_le α j i hiB)
                        have hα'i : α' i = m' := by simp only [hα', if_pos hαi]
                        have e2 : M α' j = m' := le_antisymm
                          (hM_lub α' j m' (fun k _ => by
                            by_cases hk : α k = m
                            · simp only [hα', if_pos hk]; exact le_rfl
                            · simp only [hα', if_neg hk]; exact hle_m' k hk))
                          (by rw [← hα'i]; exact hM_le α' j i hiB)
                        rw [if_pos ⟨i, hiX, hiB⟩, e1, e2]; ring
                      · have hk : ∀ k, 0 < B k j → α' k = α k := by
                          intro k hkB
                          have : α k ≠ m := fun h => hj ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hkB⟩
                          simp only [hα', if_neg this]
                        have e : M α' j = M α j := le_antisymm
                          (hM_lub α' j _ (fun k hkB => by rw [hk k hkB]; exact hM_le α j k hkB))
                          (hM_lub α j _ (fun k hkB => by rw [← hk k hkB]; exact hM_le α' j k hkB))
                        rw [if_neg hj, e]; ring
                    have hmx' : m' ≤ mx α' := by
                      have : α' i0 = m' := by simp only [hα', if_pos hi0.symm]
                      rw [← this]; exact hmx_le α' i0
                    have hmn' : mn α' ≤ mn α := by
                      obtain ⟨i3, hi3⟩ := hmn_ex α
                      have h3 : α i3 ≠ m := by
                        intro h; have := hmn_le α i1; rw [hi3, h] at this; exact absurd this (not_le.mpr hlt1)
                      have : α' i3 = α i3 := by simp only [hα', if_neg h3]
                      rw [hi3, ← this]; exact hmn_le α' i3
                    have hIH := ih _ hcardlt α' rfl
                    have hH := hεle X hXne hXu
                    have hp1 : (m - m') * (∑ i ∈ X, r i - ∑ j ∈ G, c j) ≤ (m - m') * (-ε) :=
                      mul_le_mul_of_nonneg_left (by linarith only [hH]) (by linarith only [hm'lt])
                    have hp2 : ε * (m' - mn α) ≤ ε * (mx α' - mn α') :=
                      mul_le_mul_of_nonneg_left (by linarith only [hmx', hmn']) hε.le
                    rw [hrsum, hcsum]
                    linarith only [hIH, hp1, hp2]
                have hPhi' : ∀ α : {i // i ∈ I} → ℝ,
                    ∑ i, r i * α i - ∑ j, c j * M α j ≤ -ε * (mx α - mn α) := fun α => hPhi _ α rfl
                obtain ⟨f, hf⟩ : ∃ f : ({i // i ∈ I} → ℝ) × ({j // j ∈ J} → ℝ) → ℝ, ∀ p, f p =
                    ∑ i, ∑ j, B i j * Real.exp (p.1 i + p.2 j) - ∑ i, r i * p.1 i - ∑ j, c j * p.2 j :=
                  ⟨_, fun _ => rfl⟩
                have hfc : Continuous f := by
                  have : f = fun p => ∑ i, ∑ j, B i j * Real.exp (p.1 i + p.2 j) - ∑ i, r i * p.1 i
                      - ∑ j, c j * p.2 j := funext hf
                  rw [this]; fun_prop
                obtain ⟨a, ha, hale⟩ : ∃ a > 0, ∀ i j, 0 < B i j → a ≤ B i j := by
                  set S := (Finset.univ ×ˢ Finset.univ : Finset ({i // i ∈ I} × {j // j ∈ J})).filter
                    (fun p => 0 < B p.1 p.2) with hS
                  obtain ⟨i0⟩ := (inferInstance : Nonempty {i // i ∈ I})
                  obtain ⟨j0, hj0⟩ := hrow i0
                  have hSne : S.Nonempty := ⟨(i0, j0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hj0⟩⟩
                  obtain ⟨p0, hp0S, hp0⟩ := S.exists_min_image (fun p => B p.1 p.2) hSne
                  refine ⟨B p0.1 p0.2, (Finset.mem_filter.mp hp0S).2, fun i j hij => ?_⟩
                  exact hp0 (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩)
                obtain ⟨K, hK⟩ : ∃ K : {j // j ∈ J} → ℝ, ∀ j, K j = |2 * c j * (1 - Real.log (2 * c j / a))| :=
                  ⟨_, fun _ => rfl⟩
                have hK0 : ∀ j, 0 ≤ K j := fun j => by rw [hK]; exact abs_nonneg _
                have hg : ∀ j w, c j * |w| - K j ≤ a * Real.exp w - c j * w := by
                  intro j w
                  have hcj := hc j
                  have hepos := Real.exp_pos w
                  have hu : 0 < 2 * c j / a := div_pos (mul_pos two_pos hcj) ha
                  by_cases hw : 0 ≤ w
                  · have hL : Real.exp (Real.log (2 * c j / a)) = 2 * c j / a := Real.exp_log hu
                    have h1 := Real.add_one_le_exp (w - Real.log (2 * c j / a))
                    rw [Real.exp_sub, hL, le_div_iff₀ hu] at h1
                    have h2 := mul_le_mul_of_nonneg_left h1 ha.le
                    have hau : a * (2 * c j / a) = 2 * c j := mul_div_cancel₀ _ ha.ne'
                    have h3 : a * ((w - Real.log (2 * c j / a) + 1) * (2 * c j / a))
                        = (w - Real.log (2 * c j / a) + 1) * (2 * c j) := by rw [mul_left_comm, hau]
                    have h4 := neg_abs_le (2 * c j * (1 - Real.log (2 * c j / a)))
                    rw [abs_of_nonneg hw, hK]
                    linarith only [h2, h3, h4]
                  · push_neg at hw
                    rw [abs_of_neg hw]
                    linarith only [mul_pos ha hepos, hK0 j]
                have hfl : ∀ α β, (∑ j, c j * |M α j + β j| - ∑ j, K j) + ε * (mx α - mn α) ≤ f (α, β) := by
                  intro α β
                  have hexp : ∑ j, a * Real.exp (M α j + β j) ≤ ∑ i, ∑ j, B i j * Real.exp (α i + β j) := by
                    rw [Finset.sum_comm]
                    apply Finset.sum_le_sum; intro j _
                    obtain ⟨i, hiB, hiM⟩ := hM_ex α j
                    rw [hiM]
                    calc a * Real.exp (α i + β j) ≤ B i j * Real.exp (α i + β j) :=
                          mul_le_mul_of_nonneg_right (hale i j hiB) (Real.exp_pos _).le
                      _ ≤ ∑ i', B i' j * Real.exp (α i' + β j) :=
                          Finset.single_le_sum (f := fun i' => B i' j * Real.exp (α i' + β j))
                            (fun i' _ => mul_nonneg (hBnn i' j) (Real.exp_pos _).le) (Finset.mem_univ i)
                  have hgs : ∑ j, (c j * |M α j + β j| - K j) ≤
                      ∑ j, (a * Real.exp (M α j + β j) - c j * (M α j + β j)) :=
                    Finset.sum_le_sum (fun j _ => hg j _)
                  have e1 : ∑ j, (a * Real.exp (M α j + β j) - c j * (M α j + β j)) =
                      ∑ j, a * Real.exp (M α j + β j) - ∑ j, c j * M α j - ∑ j, c j * β j := by
                    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
                    apply Finset.sum_congr rfl; intro j _; ring
                  have e2 : ∑ j, (c j * |M α j + β j| - K j) = ∑ j, c j * |M α j + β j| - ∑ j, K j :=
                    Finset.sum_sub_distrib _ _
                  have := hPhi' α
                  rw [hf]
                  linarith only [hexp, hgs, e1, e2, this]
                have hinv : ∀ (α : {i // i ∈ I} → ℝ) (β : {j // j ∈ J} → ℝ) (s : ℝ),
                    f (fun i => α i - s, fun j => β j + s) = f (α, β) := by
                  intro α β s
                  rw [hf, hf]
                  simp only
                  have h1 : ∀ i j, α i - s + (β j + s) = α i + β j := fun i j => by ring
                  simp only [h1]
                  have e1 : ∑ i, r i * (α i - s) = ∑ i, r i * α i - (∑ i, r i) * s := by
                    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                    apply Finset.sum_congr rfl; intro i _; ring
                  have e2 : ∑ j, c j * (β j + s) = ∑ j, c j * β j + (∑ j, c j) * s := by
                    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
                    apply Finset.sum_congr rfl; intro j _; ring
                  rw [e1, e2, hT]; ring
                set F0 := f (0, 0) with hF0e
                have hF0nn : 0 ≤ F0 := by
                  rw [hF0e, hf]; simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, add_zero,
                    Real.exp_zero, mul_one, mul_zero, Finset.sum_const_zero, sub_zero]
                  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hBnn i j))
                set S : Set (({i // i ∈ I} → ℝ) × ({j // j ∈ J} → ℝ)) :=
                  {p | f p ≤ F0 ∧ ∑ i, p.1 i = 0} with hS
                have hSc : IsClosed S := by
                  apply IsClosed.inter
                  · exact isClosed_le hfc continuous_const
                  · exact isClosed_eq (by fun_prop) continuous_const
                have hSne : S.Nonempty := ⟨(0, 0), le_rfl, by simp⟩
                set R0 := F0 + ∑ j, K j with hR0e
                have hR0 : 0 ≤ R0 := by
                  have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hK0 j)
                  linarith only [this, hF0nn, hR0e]
                have hSb : Bornology.IsBounded S := by
                  rw [isBounded_iff_forall_norm_le]
                  refine ⟨R0 / ε + ∑ j, R0 / c j, fun p hp => ?_⟩
                  obtain ⟨hpf, hp0⟩ := hp
                  have hl := hfl p.1 p.2
                  have hcabs : 0 ≤ ∑ j, c j * |M p.1 j + p.2 j| :=
                    Finset.sum_nonneg (fun j _ => mul_nonneg (hc j).le (abs_nonneg _))
                  have hmxmn : 0 ≤ mx p.1 - mn p.1 := by
                    have h1 := hmx_le p.1 (Classical.arbitrary _)
                    have h2 := hmn_le p.1 (Classical.arbitrary _)
                    linarith only [h1, h2]
                  have hεm : ε * (mx p.1 - mn p.1) ≤ R0 := by
                    have : f (p.1, p.2) = f p := rfl
                    linarith only [hl, hpf, hcabs, this, hR0e]
                  have hD : mx p.1 - mn p.1 ≤ R0 / ε := by
                    rw [le_div_iff₀ hε]; linarith only [hεm]
                  have hwj : ∀ j, c j * |M p.1 j + p.2 j| ≤ R0 := by
                    intro j
                    have h1 := Finset.single_le_sum (f := fun j => c j * |M p.1 j + p.2 j|)
                      (fun j _ => mul_nonneg (hc j).le (abs_nonneg _)) (Finset.mem_univ j)
                    have h2 : f (p.1, p.2) = f p := rfl
                    linarith only [hl, hpf, h1, h2, mul_nonneg hε.le hmxmn, hR0e]
                  have hmx0 : 0 ≤ mx p.1 := by
                    by_contra h
                    push_neg at h
                    have : ∑ i, p.1 i < 0 := by
                      apply Finset.sum_neg (fun i _ => lt_of_le_of_lt (hmx_le p.1 i) h) Finset.univ_nonempty
                    linarith only [this, hp0]
                  have hmn0 : mn p.1 ≤ 0 := by
                    by_contra h
                    push_neg at h
                    have : 0 < ∑ i, p.1 i := by
                      apply Finset.sum_pos (fun i _ => lt_of_lt_of_le h (hmn_le p.1 i)) Finset.univ_nonempty
                    linarith only [this, hp0]
                  have hαb : ∀ i, |p.1 i| ≤ R0 / ε := by
                    intro i
                    rw [abs_le]
                    constructor
                    · have := hmn_le p.1 i; linarith only [this, hD, hmx0]
                    · have := hmx_le p.1 i; linarith only [this, hD, hmn0]
                  have hsumnn : ∀ j, R0 / c j ≤ ∑ j, R0 / c j := fun j =>
                    Finset.single_le_sum (f := fun j => R0 / c j) (fun j _ => div_nonneg hR0 (hc j).le)
                      (Finset.mem_univ j)
                  have hsum0 : 0 ≤ ∑ j, R0 / c j := Finset.sum_nonneg (fun j _ => div_nonneg hR0 (hc j).le)
                  have hβb : ∀ j, |p.2 j| ≤ R0 / ε + R0 / c j := by
                    intro j
                    obtain ⟨i, _, hiM⟩ := hM_ex p.1 j
                    have h1 : |M p.1 j + p.2 j| ≤ R0 / c j := by
                      rw [le_div_iff₀ (hc j)]; linarith only [hwj j]
                    have h2 := hαb i
                    rw [← hiM] at h2
                    calc |p.2 j| = |(M p.1 j + p.2 j) - M p.1 j| := by rw [add_sub_cancel_left]
                      _ ≤ |M p.1 j + p.2 j| + |M p.1 j| := abs_sub _ _
                      _ ≤ _ := by linarith only [h1, h2]
                  have hC0 : 0 ≤ R0 / ε + ∑ j, R0 / c j := by
                    have := div_nonneg hR0 hε.le; linarith only [this, hsum0]
                  rw [Prod.norm_def]
                  apply max_le
                  · rw [pi_norm_le_iff_of_nonneg hC0]
                    intro i; rw [Real.norm_eq_abs]; linarith only [hαb i, hsum0]
                  · rw [pi_norm_le_iff_of_nonneg hC0]
                    intro j; rw [Real.norm_eq_abs]; linarith only [hβb j, hsumnn j]
                have hScpt : IsCompact S := Metric.isCompact_of_isClosed_isBounded hSc hSb
                obtain ⟨p, hpS, hpmin⟩ := hScpt.exists_isMinOn hSne hfc.continuousOn
                have hglob : ∀ q, f p ≤ f q := by
                  intro q
                  set s := (∑ i, q.1 i) / (Fintype.card {i // i ∈ I} : ℝ) with hs
                  have hcard : (0 : ℝ) < Fintype.card {i // i ∈ I} := by exact_mod_cast Fintype.card_pos
                  have hq' : f (fun i => q.1 i - s, fun j => q.2 j + s) = f q := hinv q.1 q.2 s
                  by_cases hfq : f q ≤ F0
                  · have hmem : (fun i => q.1 i - s, fun j => q.2 j + s) ∈ S := by
                      refine ⟨by rw [hq']; exact hfq, ?_⟩
                      simp only
                      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hs]
                      rw [mul_div_cancel₀ _ hcard.ne', sub_self]
                    have := isMinOn_iff.mp hpmin _ hmem
                    rw [hq'] at this
                    exact this
                  · push_neg at hfq
                    exact le_trans hpS.1 hfq.le
                have hopt : ∀ S ρ : ℝ, 0 < S → 0 < ρ → (∀ t, 0 ≤ S * (Real.exp t - 1) - ρ * t) → S = ρ := by
                  intro S ρ hS hρ H
                  by_contra hne
                  have h := H (Real.log (ρ / S))
                  have e1 : Real.exp (Real.log (ρ / S)) = ρ / S := Real.exp_log (div_pos hρ hS)
                  have e2 : Real.log (ρ / S) = - Real.log (S / ρ) := by rw [← Real.log_inv, inv_div]
                  rw [e1, e2] at h
                  have hne1 : S / ρ ≠ 1 := by
                    intro h1; apply hne; rw [div_eq_one_iff_eq hρ.ne'] at h1; exact h1
                  have hl := Real.log_lt_sub_one_of_pos (div_pos hS hρ) hne1
                  have hl' : ρ * Real.log (S / ρ) < ρ * (S / ρ - 1) := mul_lt_mul_of_pos_left hl hρ
                  have e3 : S * (ρ / S - 1) = ρ - S := by rw [mul_sub, mul_div_cancel₀ _ hS.ne', mul_one]
                  have e4 : ρ * (S / ρ - 1) = S - ρ := by rw [mul_sub, mul_div_cancel₀ _ hρ.ne', mul_one]
                  linarith only [h, hl', e3, e4]
                have hrowS : ∀ i0, ∑ j, B i0 j * Real.exp (p.1 i0 + p.2 j) = r i0 := by
                  intro i0
                  have hSpos : 0 < ∑ j, B i0 j * Real.exp (p.1 i0 + p.2 j) := by
                    obtain ⟨j0, hj0⟩ := hrow i0
                    exact Finset.sum_pos' (fun j _ => mul_nonneg (hBnn i0 j) (Real.exp_pos _).le)
                      ⟨j0, Finset.mem_univ _, mul_pos hj0 (Real.exp_pos _)⟩
                  apply hopt _ _ hSpos (hr i0)
                  intro t
                  have hg := hglob (fun i => p.1 i + if i = i0 then t else 0, p.2)
                  have h1 : ∀ i, ∑ j, B i j * Real.exp (p.1 i + (if i = i0 then t else 0) + p.2 j) =
                      ∑ j, B i j * Real.exp (p.1 i + p.2 j) +
                        if i = i0 then (∑ j, B i0 j * Real.exp (p.1 i0 + p.2 j)) * (Real.exp t - 1) else 0 := by
                    intro i
                    by_cases h : i = i0
                    · rw [if_pos h, if_pos h, h]
                      have : ∀ j, B i0 j * Real.exp (p.1 i0 + t + p.2 j) =
                          B i0 j * Real.exp (p.1 i0 + p.2 j) * Real.exp t := by
                        intro j; rw [show p.1 i0 + t + p.2 j = (p.1 i0 + p.2 j) + t by ring, Real.exp_add]; ring
                      rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.sum_mul]; ring
                    · rw [if_neg h, if_neg h, add_zero, add_zero]
                  have h2 : ∑ i, r i * (p.1 i + if i = i0 then t else 0) = ∑ i, r i * p.1 i + r i0 * t := by
                    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
                      Finset.mem_univ, if_true]
                  rw [hf, hf] at hg
                  simp only at hg
                  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, Finset.sum_ite_eq',
                    if_pos (Finset.mem_univ _), h2] at hg
                  linarith only [hg]
                have hcolS : ∀ j0, ∑ i, B i j0 * Real.exp (p.1 i + p.2 j0) = c j0 := by
                  intro j0
                  have hSpos : 0 < ∑ i, B i j0 * Real.exp (p.1 i + p.2 j0) := by
                    obtain ⟨i0, hi0⟩ := hcol j0
                    exact Finset.sum_pos' (fun i _ => mul_nonneg (hBnn i j0) (Real.exp_pos _).le)
                      ⟨i0, Finset.mem_univ _, mul_pos hi0 (Real.exp_pos _)⟩
                  apply hopt _ _ hSpos (hc j0)
                  intro t
                  have hg := hglob (p.1, fun j => p.2 j + if j = j0 then t else 0)
                  have h1 : ∀ i, ∑ j, B i j * Real.exp (p.1 i + (p.2 j + if j = j0 then t else 0)) =
                      ∑ j, B i j * Real.exp (p.1 i + p.2 j) +
                        B i j0 * Real.exp (p.1 i + p.2 j0) * (Real.exp t - 1) := by
                    intro i
                    have : ∀ j, B i j * Real.exp (p.1 i + (p.2 j + if j = j0 then t else 0)) =
                        B i j * Real.exp (p.1 i + p.2 j) +
                          if j = j0 then B i j0 * Real.exp (p.1 i + p.2 j0) * (Real.exp t - 1) else 0 := by
                      intro j
                      by_cases h : j = j0
                      · rw [if_pos h, if_pos h, h,
                          show p.1 i + (p.2 j0 + t) = (p.1 i + p.2 j0) + t by ring, Real.exp_add]; ring
                      · rw [if_neg h, if_neg h, add_zero, add_zero]
                    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib, Finset.sum_ite_eq',
                      if_pos (Finset.mem_univ _)]
                  have h2 : ∑ j, c j * (p.2 j + if j = j0 then t else 0) = ∑ j, c j * p.2 j + c j0 * t := by
                    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
                      Finset.mem_univ, if_true]
                  rw [hf, hf] at hg
                  simp only at hg
                  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, ← Finset.sum_mul,
                    h2] at hg
                  linarith only [hg]
                refine ⟨fun i j => B i j * Real.exp (p.1 i) * Real.exp (p.2 j), fun i => Real.exp (p.1 i),
                  fun j => Real.exp (p.2 j), fun i => Real.exp_pos _, fun j => Real.exp_pos _,
                  fun i j => rfl, fun i => ?_, fun j => ?_⟩
                · rw [← hrowS i]
                  apply Finset.sum_congr rfl; intro j _; rw [Real.exp_add]; ring
                · rw [← hcolS j]
                  apply Finset.sum_congr rfl; intro i _; rw [Real.exp_add]; ring

              set_option maxHeartbeats 0 in
              have partB2 : ∀ (ch : ExtremeChain A r c) (rc : RefinedChain ch) (k : Fin ch.θ) (a : Fin (rc.α k)), ((rc.I k a).Nonempty ∧ (rc.J k a).Nonempty ∧ 0 < ch.Rk k ∧ 0 < ch.Ck k ∧ ∑ i ∈ rc.I k a, r i / ch.Rk k = ∑ j ∈ rc.J k a, c j / ch.Ck k ∧ (∀ X ⊆ rc.I k a, ∀ Y ⊆ rc.J k a, SinkhornHall.IsStable A X Y → ∑ i ∈ X, r i / ch.Rk k + ∑ j ∈ Y, c j / ch.Ck k ≤ ∑ i ∈ rc.I k a, r i / ch.Rk k) ∧ (∀ X ⊆ rc.I k a, ∀ Y ⊆ rc.J k a, SinkhornHall.IsStable A X Y → ∑ i ∈ X, r i / ch.Rk k + ∑ j ∈ Y, c j / ch.Ck k = ∑ i ∈ rc.I k a, r i / ch.Rk k → (X = rc.I k a ∧ Y = ∅) ∨ (X = ∅ ∧ Y = rc.J k a))) := by
                intro ch rc k a
                clear partA1 partA1cd partA2a partA2b partB1
                classical
                set t := rc.lam k with ht
                have htI : t ∈ Set.Icc (0:ℝ) 1 := (rc.lam_crit k).1
                -- generic: sums over subset
                have sumX : ∀ (S T : Finset ι), T ⊆ S → ∑ i ∈ S, r i = ∑ i ∈ T, r i + ∑ i ∈ S \ T, r i := by
                  intro S T h
                  rw [add_comm, Finset.sum_sdiff h]
                have sumY : ∀ (S T : Finset κ), T ⊆ S → ∑ j ∈ S, c j = ∑ j ∈ T, c j + ∑ j ∈ S \ T, c j := by
                  intro S T h
                  rw [add_comm, Finset.sum_sdiff h]
                -- generic: two maximizers with nested sets
                have twoMax : ∀ (P Q : Finset ι × Finset κ), P ∈ paramMaximizers A r c t →
                    Q ∈ paramMaximizers A r c t → Q.1 ⊆ P.1 → P.2 ⊆ Q.2 →
                    (1 - t) * ∑ i ∈ P.1 \ Q.1, r i = t * ∑ j ∈ Q.2 \ P.2, c j := by
                  intro P Q hP hQ h1 h2
                  have e1 := hP.2 Q.1 Q.2 hQ.1
                  have e2 := hQ.2 P.1 P.2 hP.1
                  rw [sumX P.1 Q.1 h1] at e1 e2
                  rw [sumY Q.2 P.2 h2] at e1 e2
                  linarith only [e1, e2]
                have hXs : rc.Xr k a.succ ⊂ rc.Xr k a.castSucc :=
                  rc.X_anti k (Fin.castSucc_lt_succ (i := a))
                have hYs : rc.Yr k a.castSucc ⊂ rc.Yr k a.succ :=
                  rc.Y_mono k (Fin.castSucc_lt_succ (i := a))
                have hI : (rc.I k a).Nonempty := by
                  unfold RefinedChain.I
                  exact Finset.sdiff_nonempty.mpr (fun h => hXs.2 h)
                have hJ : (rc.J k a).Nonempty := by
                  unfold RefinedChain.J
                  exact Finset.sdiff_nonempty.mpr (fun h => hYs.2 h)
                have hcXs : ch.X k.succ ⊂ ch.X k.castSucc := ch.X_anti (Fin.castSucc_lt_succ (i := k))
                have hcYs : ch.Y k.castSucc ⊂ ch.Y k.succ := ch.Y_mono (Fin.castSucc_lt_succ (i := k))
                have hR : 0 < ch.Rk k := by
                  unfold ExtremeChain.Rk ExtremeChain.I
                  exact Finset.sum_pos (fun i _ => hr i) (Finset.sdiff_nonempty.mpr (fun h => hcXs.2 h))
                have hC : 0 < ch.Ck k := by
                  unfold ExtremeChain.Ck ExtremeChain.J
                  exact Finset.sum_pos (fun j _ => hc j) (Finset.sdiff_nonempty.mpr (fun h => hcYs.2 h))
                have hRC : (1 - t) * ch.Rk k = t * ch.Ck k := by
                  have := twoMax (rc.Xr k 0, rc.Yr k 0) (rc.Xr k (Fin.last _), rc.Yr k (Fin.last _))
                    (rc.mem k 0) (rc.mem k _)
                    (by simp only [rc.start_X, rc.last_X]; exact hcXs.1)
                    (by simp only [rc.start_Y, rc.last_Y]; exact hcYs.1)
                  simp only [rc.start_X, rc.last_X, rc.start_Y, rc.last_Y] at this
                  unfold ExtremeChain.Rk ExtremeChain.Ck ExtremeChain.I ExtremeChain.J
                  convert this using 3
                have hIJ : (1 - t) * ∑ i ∈ rc.I k a, r i = t * ∑ j ∈ rc.J k a, c j := by
                  have := twoMax _ _ (rc.mem k a.castSucc) (rc.mem k a.succ) hXs.1 hYs.1
                  unfold RefinedChain.I RefinedChain.J
                  convert this using 3
                have ht0 : 0 < t := by
                  rcases htI.1.lt_or_eq with h | h
                  · exact h
                  · exfalso; rw [← h] at hRC; linarith only [hRC, hR]
                have ht1 : t < 1 := by
                  rcases htI.2.lt_or_eq with h | h
                  · exact h
                  · exfalso; rw [h] at hRC; linarith only [hRC, hC]
                have hdivX : ∀ S : Finset ι, ∑ i ∈ S, r i / ch.Rk k = (∑ i ∈ S, r i) / ch.Rk k := by
                  intro S; rw [Finset.sum_div]
                have hdivY : ∀ S : Finset κ, ∑ j ∈ S, c j / ch.Ck k = (∑ j ∈ S, c j) / ch.Ck k := by
                  intro S; rw [Finset.sum_div]
                have heqIJ : ∑ i ∈ rc.I k a, r i / ch.Rk k = ∑ j ∈ rc.J k a, c j / ch.Ck k := by
                  rw [hdivX, hdivY, div_eq_div_iff hR.ne' hC.ne']
                  have h1 : (1 - t) * ((∑ i ∈ rc.I k a, r i) * ch.Ck k - (∑ j ∈ rc.J k a, c j) * ch.Rk k)
                      = 0 := by
                    have e1 : (1 - t) * (∑ i ∈ rc.I k a, r i) * ch.Ck k
                        = t * (∑ j ∈ rc.J k a, c j) * ch.Ck k := by rw [hIJ]
                    have e2 : (1 - t) * ch.Rk k * (∑ j ∈ rc.J k a, c j)
                        = t * ch.Ck k * (∑ j ∈ rc.J k a, c j) := by rw [hRC]
                    linarith only [e1, e2]
                  rcases mul_eq_zero.mp h1 with h | h
                  · exfalso; linarith only [h, ht1]
                  · linarith only [h]
                -- the combined pair
                have hcomb : ∀ X ⊆ rc.I k a, ∀ Y ⊆ rc.J k a, SinkhornHall.IsStable A X Y →
                    SinkhornHall.IsStable A (X ∪ rc.Xr k a.succ) (Y ∪ rc.Yr k a.castSucc) ∧
                    ∑ i ∈ X ∪ rc.Xr k a.succ, r i = ∑ i ∈ X, r i + ∑ i ∈ rc.Xr k a.succ, r i ∧
                    ∑ j ∈ Y ∪ rc.Yr k a.castSucc, c j = ∑ j ∈ Y, c j + ∑ j ∈ rc.Yr k a.castSucc, c j := by
                  intro X hX Y hY hst
                  have hXI : ∀ i ∈ X, i ∈ rc.Xr k a.castSucc ∧ i ∉ rc.Xr k a.succ := by
                    intro i hi
                    have := hX hi
                    unfold RefinedChain.I at this
                    exact Finset.mem_sdiff.mp this
                  have hYJ : ∀ j ∈ Y, j ∈ rc.Yr k a.succ ∧ j ∉ rc.Yr k a.castSucc := by
                    intro j hj
                    have := hY hj
                    unfold RefinedChain.J at this
                    exact Finset.mem_sdiff.mp this
                  have stc := (rc.mem k a.castSucc).1
                  have sts := (rc.mem k a.succ).1
                  refine ⟨?_, ?_, ?_⟩
                  · intro i hi j hj
                    rcases Finset.mem_union.mp hi with hi | hi <;>
                      rcases Finset.mem_union.mp hj with hj | hj
                    · exact hst i hi j hj
                    · exact stc i (hXI i hi).1 j hj
                    · exact sts i hi j (hYJ j hj).1
                    · exact sts i hi j (hYs.1 hj)
                  · apply Finset.sum_union
                    rw [Finset.disjoint_left]
                    intro i hi; exact (hXI i hi).2
                  · apply Finset.sum_union
                    rw [Finset.disjoint_left]
                    intro j hj; exact (hYJ j hj).2
                have hXc : ∑ i ∈ rc.Xr k a.castSucc, r i = ∑ i ∈ rc.Xr k a.succ, r i + ∑ i ∈ rc.I k a, r i := by
                  unfold RefinedChain.I
                  exact sumX _ _ hXs.1
                have hineq : ∀ X ⊆ rc.I k a, ∀ Y ⊆ rc.J k a, SinkhornHall.IsStable A X Y →
                    (1 - t) * ∑ i ∈ X, r i + t * ∑ j ∈ Y, c j ≤ (1 - t) * ∑ i ∈ rc.I k a, r i := by
                  intro X hX Y hY hst
                  obtain ⟨h1, h2, h3⟩ := hcomb X hX Y hY hst
                  have := (rc.mem k a.castSucc).2 _ _ h1
                  rw [h2, h3, hXc] at this
                  linarith only [this]
                have hconv : ∀ x y : ℝ, (x / ch.Rk k + y / ch.Ck k ≤ (∑ i ∈ rc.I k a, r i) / ch.Rk k ↔
                    (1 - t) * x + t * y ≤ (1 - t) * ∑ i ∈ rc.I k a, r i) ∧
                    (x / ch.Rk k + y / ch.Ck k = (∑ i ∈ rc.I k a, r i) / ch.Rk k ↔
                    (1 - t) * x + t * y = (1 - t) * ∑ i ∈ rc.I k a, r i) := by
                  intro x y
                  set μ := (1 - t) * ch.Rk k with hμ
                  have hμpos : 0 < μ := mul_pos (sub_pos.mpr ht1) hR
                  have ex : x / ch.Rk k = (1 - t) * x / μ := by
                    exact (mul_div_mul_left x _ (sub_pos.mpr ht1).ne').symm
                  have ey : y / ch.Ck k = t * y / μ := by
                    rw [hRC]; exact (mul_div_mul_left y _ ht0.ne').symm
                  have ei : (∑ i ∈ rc.I k a, r i) / ch.Rk k = (1 - t) * (∑ i ∈ rc.I k a, r i) / μ := by
                    exact (mul_div_mul_left _ _ (sub_pos.mpr ht1).ne').symm
                  rw [ex, ey, ei, ← add_div]
                  constructor
                  · exact div_le_div_iff_of_pos_right hμpos
                  · constructor
                    · intro h; exact (div_left_inj' hμpos.ne').mp h
                    · intro h; rw [h]
                refine ⟨hI, hJ, hR, hC, heqIJ, ?_, ?_⟩
                · intro X hX Y hY hst
                  rw [hdivX, hdivY, hdivX]
                  exact ((hconv _ _).1).mpr (hineq X hX Y hY hst)
                · intro X hX Y hY hst hEq
                  rw [hdivX, hdivY, hdivX] at hEq
                  have hE := ((hconv _ _).2).mp hEq
                  obtain ⟨h1, h2, h3⟩ := hcomb X hX Y hY hst
                  have hXI : ∀ i ∈ X, i ∈ rc.Xr k a.castSucc ∧ i ∉ rc.Xr k a.succ := by
                    intro i hi
                    have := hX hi
                    unfold RefinedChain.I at this
                    exact Finset.mem_sdiff.mp this
                  have hYJ : ∀ j ∈ Y, j ∈ rc.Yr k a.succ ∧ j ∉ rc.Yr k a.castSucc := by
                    intro j hj
                    have := hY hj
                    unfold RefinedChain.J at this
                    exact Finset.mem_sdiff.mp this
                  have hmem : (X ∪ rc.Xr k a.succ, Y ∪ rc.Yr k a.castSucc) ∈ paramMaximizers A r c t := by
                    refine ⟨h1, ?_⟩
                    intro X' Y' hst'
                    have := (rc.mem k a.castSucc).2 X' Y' hst'
                    simp only
                    rw [h2, h3]
                    rw [hXc] at this
                    linarith only [this, hE]
                  rcases rc.maximal k a _ _ hmem
                    (Finset.union_subset (fun i hi => (hXI i hi).1) hXs.1) Finset.subset_union_right
                    Finset.subset_union_right (Finset.union_subset (fun j hj => (hYJ j hj).1) hYs.1)
                    with ⟨e1, e2⟩ | ⟨e1, e2⟩
                  · left
                    constructor
                    · apply Finset.Subset.antisymm hX
                      intro i hi
                      have hi' := hi
                      unfold RefinedChain.I at hi'
                      obtain ⟨hia, hib⟩ := Finset.mem_sdiff.mp hi'
                      rw [← e1] at hia
                      rcases Finset.mem_union.mp hia with h | h
                      · exact h
                      · exact absurd h hib
                    · apply Finset.eq_empty_of_forall_notMem
                      intro j hj
                      have : j ∈ Y ∪ rc.Yr k a.castSucc := Finset.mem_union_left _ hj
                      rw [e2] at this
                      exact (hYJ j hj).2 this
                  · right
                    constructor
                    · apply Finset.eq_empty_of_forall_notMem
                      intro i hi
                      have : i ∈ X ∪ rc.Xr k a.succ := Finset.mem_union_left _ hi
                      rw [e1] at this
                      exact (hXI i hi).2 this
                    · apply Finset.Subset.antisymm hY
                      intro j hj
                      have hj' := hj
                      unfold RefinedChain.J at hj'
                      obtain ⟨hja, hjb⟩ := Finset.mem_sdiff.mp hj'
                      rw [← e2] at hja
                      rcases Finset.mem_union.mp hja with h | h
                      · exact h
                      · exact absurd h hjb

              set_option maxHeartbeats 0 in
              have partC1 : ∀ (bi : ι → ℕ) (bj : κ → ℕ) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρa : Antitone ρ) (htri : ∀ i j, 0 < A i j → bi i ≤ bj j) (Ms : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hMs : ∀ i j, Ms i j = if bi i = bj j then A i j * u i * v j else 0) (hMr : ∀ i, ∑ j, Ms i j = r i) (hMc : ∀ j, ∑ i, Ms i j = c j / ρ (bj j)), (Tendsto (fun k i => ∑ j, sinkhornN A r c k i j) atTop (𝓝 (fun i => ρ (bi i) * r i)) ∧ Tendsto (fun k j => ∑ i, sinkhornM A r c k i j) atTop (𝓝 (fun j => c j / ρ (bj j))) ∧ ∃ δ > 0, ∀ k i j, bi i = bj j → 0 < A i j → δ ≤ sinkhornN A r c k i j) := by
                intro bi bj ρ hρ hρa htri Ms u v hu hv hMs hMr hMc
                clear partA1 partA1cd partA2a partA2b partB1 partB2
                classical
                obtain ⟨N, hN⟩ : ∃ N : ℕ → Matrix ι κ ℝ, N = sinkhornN A r c := ⟨_, rfl⟩
                have hN0 : N 0 = colNormMat c A := by subst hN; rfl
                have hNs : ∀ k, N (k+1) = colNormMat c (rowNormMat r (N k)) := by intro k; subst hN; rfl
                have hMdef : ∀ k, sinkhornM A r c k = rowNormMat r (N k) := by intro k; subst hN; rfl
                rw [← hN]
                simp only [hMdef]
                -- generic facts
                have hcolN : ∀ B : Matrix ι κ ℝ, (∀ i j, 0 ≤ B i j) → (∀ i j, 0 < B i j ↔ 0 < A i j) →
                    (∀ j, 0 < ∑ i, B i j) := by
                  intro B h0 h1 j
                  obtain ⟨i, hi⟩ := hcol j
                  exact lt_of_lt_of_le ((h1 i j).2 hi)
                    (Finset.single_le_sum (fun i _ => h0 i j) (Finset.mem_univ i))
                have hrowN : ∀ B : Matrix ι κ ℝ, (∀ i j, 0 ≤ B i j) → (∀ i j, 0 < B i j ↔ 0 < A i j) →
                    (∀ i, 0 < ∑ j, B i j) := by
                  intro B h0 h1 i
                  obtain ⟨j, hj⟩ := hrow i
                  exact lt_of_lt_of_le ((h1 i j).2 hj)
                    (Finset.single_le_sum (fun j _ => h0 i j) (Finset.mem_univ j))
                have hcolP : ∀ B : Matrix ι κ ℝ, (∀ i j, 0 ≤ B i j) → (∀ i j, 0 < B i j ↔ 0 < A i j) →
                    (∀ i j, 0 ≤ colNormMat c B i j) ∧ (∀ i j, 0 < colNormMat c B i j ↔ 0 < A i j) := by
                  intro B h0 h1
                  have hq := hcolN B h0 h1
                  refine ⟨fun i j => ?_, fun i j => ?_⟩
                  · unfold colNormMat
                    exact mul_nonneg (div_pos (hc j) (hq j)).le (h0 i j)
                  · unfold colNormMat
                    have hcq : 0 < c j / ∑ i', B i' j := div_pos (hc j) (hq j)
                    rw [← h1 i j]
                    exact ⟨fun h => pos_of_mul_pos_right h hcq.le, fun h => mul_pos hcq h⟩
                have hrowP : ∀ B : Matrix ι κ ℝ, (∀ i j, 0 ≤ B i j) → (∀ i j, 0 < B i j ↔ 0 < A i j) →
                    (∀ i j, 0 ≤ rowNormMat r B i j) ∧ (∀ i j, 0 < rowNormMat r B i j ↔ 0 < A i j) := by
                  intro B h0 h1
                  have hq := hrowN B h0 h1
                  refine ⟨fun i j => ?_, fun i j => ?_⟩
                  · unfold rowNormMat
                    exact mul_nonneg (div_pos (hr i) (hq i)).le (h0 i j)
                  · unfold rowNormMat
                    have hcq : 0 < r i / ∑ j', B i j' := div_pos (hr i) (hq i)
                    rw [← h1 i j]
                    exact ⟨fun h => pos_of_mul_pos_right h hcq.le, fun h => mul_pos hcq h⟩
                have hcolS : ∀ B : Matrix ι κ ℝ, (∀ j, 0 < ∑ i, B i j) → ∀ j, ∑ i, colNormMat c B i j = c j := by
                  intro B hB j
                  simp only [colNormMat]
                  rw [← Finset.mul_sum]
                  exact div_mul_cancel₀ (c j) (hB j).ne'
                have hrowS : ∀ B : Matrix ι κ ℝ, (∀ i, 0 < ∑ j, B i j) → ∀ i, ∑ j, rowNormMat r B i j = r i := by
                  intro B hB i
                  simp only [rowNormMat]
                  rw [← Finset.mul_sum]
                  exact div_mul_cancel₀ (r i) (hB i).ne'
                have hP : ∀ k, (∀ i j, 0 ≤ N k i j) ∧ (∀ i j, 0 < N k i j ↔ 0 < A i j) := by
                  intro k
                  induction k with
                  | zero => rw [hN0]; exact hcolP A hA (fun i j => Iff.rfl)
                  | succ k ih =>
                    have hR := hrowP (N k) ih.1 ih.2
                    rw [hNs]; exact hcolP _ hR.1 hR.2
                have hNnn : ∀ k i j, 0 ≤ N k i j := fun k => (hP k).1
                have hNpos : ∀ k i j, 0 < A i j → 0 < N k i j := fun k i j h => ((hP k).2 i j).2 h
                have hNzero : ∀ k i j, ¬ 0 < A i j → N k i j = 0 := fun k i j h =>
                  le_antisymm (not_lt.1 (fun h' => h (((hP k).2 i j).1 h'))) (hNnn k i j)
                have hMP : ∀ k, (∀ i j, 0 ≤ rowNormMat r (N k) i j) ∧
                    (∀ i j, 0 < rowNormMat r (N k) i j ↔ 0 < A i j) := fun k => hrowP _ (hP k).1 (hP k).2
                obtain ⟨p, hpdef⟩ : ∃ p : ℕ → ι → ℝ, ∀ k i, p k i = ∑ j, N k i j := ⟨_, fun _ _ => rfl⟩
                obtain ⟨q, hqdef⟩ : ∃ q : ℕ → κ → ℝ, ∀ k j, q k j = ∑ i, rowNormMat r (N k) i j :=
                  ⟨_, fun _ _ => rfl⟩
                have hp : ∀ k i, 0 < p k i := fun k i => by rw [hpdef]; exact hrowN _ (hP k).1 (hP k).2 i
                have hq : ∀ k j, 0 < q k j := fun k j => by rw [hqdef]; exact hcolN _ (hMP k).1 (hMP k).2 j
                have hcs : ∀ k j, ∑ i, N k i j = c j := by
                  intro k j
                  cases k with
                  | zero => rw [hN0]; exact hcolS A (hcolN A hA (fun _ _ => Iff.rfl)) j
                  | succ k => rw [hNs]; exact hcolS _ (hcolN _ (hMP k).1 (hMP k).2) j
                have hMrs : ∀ k i, ∑ j, rowNormMat r (N k) i j = r i := fun k i =>
                  hrowS _ (hrowN _ (hP k).1 (hP k).2) i
                have hNle : ∀ k i j, N k i j ≤ c j := by
                  intro k i j
                  rw [← hcs k j]
                  exact Finset.single_le_sum (fun i _ => hNnn k i j) (Finset.mem_univ i)
                have hMe : ∀ k i j, rowNormMat r (N k) i j = r i / p k i * N k i j := by
                  intro k i j; rw [hpdef]; rfl
                have hNse : ∀ k i j, N (k+1) i j = c j / q k j * (r i / p k i * N k i j) := by
                  intro k i j; rw [hNs, hqdef, ← hMe]; rfl
                -- the target matrix
                obtain ⟨w, hwdef⟩ : ∃ w : ι → κ → ℝ, ∀ i j, w i j = ρ (bi i) * Ms i j := ⟨_, fun _ _ => rfl⟩
                have hMsnn : ∀ i j, 0 ≤ Ms i j := by
                  intro i j; rw [hMs]; split_ifs
                  · exact mul_nonneg (mul_nonneg (hA i j) (hu i).le) (hv j).le
                  · exact le_refl 0
                have hwnn : ∀ i j, 0 ≤ w i j := fun i j => by
                  rw [hwdef]; exact mul_nonneg (hρ _).le (hMsnn i j)
                have hwsupp : ∀ i j, w i j ≠ 0 → bi i = bj j ∧ 0 < A i j := by
                  intro i j hw
                  rw [hwdef, hMs] at hw
                  by_cases hb : bi i = bj j
                  · refine ⟨hb, ?_⟩
                    rw [if_pos hb] at hw
                    rcases (hA i j).lt_or_eq with h | h
                    · exact h
                    · rw [← h, zero_mul, zero_mul, mul_zero] at hw; exact (hw rfl).elim
                  · rw [if_neg hb, mul_zero] at hw; exact (hw rfl).elim
                have hwpos : ∀ i j, bi i = bj j → 0 < A i j → 0 < w i j := by
                  intro i j hb hAij
                  rw [hwdef, hMs, if_pos hb]
                  exact mul_pos (hρ _) (mul_pos (mul_pos hAij (hu i)) (hv j))
                have hwrow : ∀ i, ∑ j, w i j = ρ (bi i) * r i := by
                  intro i; simp only [hwdef]; rw [← Finset.mul_sum, hMr]
                have hwcol : ∀ j, ∑ i, w i j = c j := by
                  intro j
                  have : ∀ i, w i j = ρ (bj j) * Ms i j := by
                    intro i
                    by_cases hw : w i j = 0
                    · have : Ms i j = 0 := by
                        rw [hwdef] at hw
                        rcases mul_eq_zero.1 hw with h | h
                        · exact absurd h (hρ _).ne'
                        · exact h
                      rw [hw, this, mul_zero]
                    · rw [hwdef, (hwsupp i j hw).1]
                  simp only [this]
                  rw [← Finset.mul_sum, hMc]
                  exact mul_div_cancel₀ (c j) (hρ (bj j)).ne'
                have hwbb : ∀ i j (f : ℕ → ℝ), w i j * f (bi i) = w i j * f (bj j) := by
                  intro i j f
                  by_cases hw : w i j = 0
                  · rw [hw, zero_mul, zero_mul]
                  · rw [(hwsupp i j hw).1]
                -- potential
                obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℝ, ∀ k, Φ k = ∑ i, ∑ j, w i j * Real.log (w i j / N k i j) :=
                  ⟨_, fun _ => rfl⟩
                have key : ∀ (w N c q r p : ℝ), 0 < w → 0 < N → 0 < c → 0 < q → 0 < r → 0 < p →
                    w * Real.log (w / (c / q * (r / p * N))) = w * Real.log (w / N) +
                      w * (Real.log p - Real.log r) + w * (Real.log q - Real.log c) := by
                  intro w N c q r p hw hN hc hq hr hp
                  have h1 : c / q ≠ 0 := (div_pos hc hq).ne'
                  have h2 : r / p ≠ 0 := (div_pos hr hp).ne'
                  have h3 : r / p * N ≠ 0 := (mul_pos (div_pos hr hp) hN).ne'
                  have h4 : c / q * (r / p * N) ≠ 0 := (mul_pos (div_pos hc hq) (mul_pos (div_pos hr hp) hN)).ne'
                  rw [Real.log_div hw.ne' h4, Real.log_mul h1 h3, Real.log_mul h2 hN.ne',
                    Real.log_div hc.ne' hq.ne', Real.log_div hr.ne' hp.ne', Real.log_div hw.ne' hN.ne']
                  ring
                have hterm : ∀ k i j, w i j * Real.log (w i j / N (k+1) i j) = w i j * Real.log (w i j / N k i j) +
                    w i j * (Real.log (p k i) - Real.log (r i)) + w i j * (Real.log (q k j) - Real.log (c j)) := by
                  intro k i j
                  by_cases hw : w i j = 0
                  · rw [hw]; simp only [zero_mul, add_zero]
                  · have hAij := (hwsupp i j hw).2
                    rw [hNse]
                    exact key _ _ _ _ _ _ (lt_of_le_of_ne (hwnn i j) (Ne.symm hw)) (hNpos k i j hAij) (hc j)
                      (hq k j) (hr i) (hp k i)
                have hΦs : ∀ k, Φ (k+1) = Φ k + ∑ i, ρ (bi i) * r i * (Real.log (p k i) - Real.log (r i)) +
                    ∑ j, c j * (Real.log (q k j) - Real.log (c j)) := by
                  intro k
                  have e1 : ∑ i, ∑ j, w i j * (Real.log (p k i) - Real.log (r i)) =
                      ∑ i, ρ (bi i) * r i * (Real.log (p k i) - Real.log (r i)) := by
                    refine Finset.sum_congr rfl (fun i _ => ?_); rw [← Finset.sum_mul, hwrow]
                  have e2 : ∑ i, ∑ j, w i j * (Real.log (q k j) - Real.log (c j)) =
                      ∑ j, c j * (Real.log (q k j) - Real.log (c j)) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl (fun j _ => ?_); rw [← Finset.sum_mul, hwcol]
                  rw [hΦ, hΦ, ← e1, ← e2]
                  simp only [hterm, Finset.sum_add_distrib]
                obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ∀ x, ψ x = x - 1 - Real.log x := ⟨_, fun _ => rfl⟩
                have hψnn : ∀ x, 0 < x → 0 ≤ ψ x := by
                  intro x hx; rw [hψ]; linarith only [Real.log_le_sub_one_of_pos hx]
                obtain ⟨S1, hS1⟩ : ∃ S : ℕ → ℝ, ∀ k, S k = ∑ i, ρ (bi i) * r i * ψ (p k i / (ρ (bi i) * r i)) :=
                  ⟨_, fun _ => rfl⟩
                obtain ⟨S2, hS2⟩ : ∃ S : ℕ → ℝ, ∀ k, S k = ∑ j, c j * ψ (q k j * ρ (bj j) / c j) :=
                  ⟨_, fun _ => rfl⟩
                have hS1nn : ∀ k, 0 ≤ S1 k := by
                  intro k; rw [hS1]; refine Finset.sum_nonneg (fun i _ => ?_)
                  have hρr := mul_pos (hρ (bi i)) (hr i)
                  exact mul_nonneg hρr.le (hψnn _ (div_pos (hp k i) hρr))
                have hS2nn : ∀ k, 0 ≤ S2 k := by
                  intro k; rw [hS2]; refine Finset.sum_nonneg (fun j _ => ?_)
                  exact mul_nonneg (hc j).le (hψnn _ (div_pos (mul_pos (hq k j) (hρ (bj j))) (hc j)))
                have h1i : ∀ k i, ρ (bi i) * r i * (Real.log (p k i) - Real.log (r i)) = p k i - ρ (bi i) * r i
                    - ρ (bi i) * r i * ψ (p k i / (ρ (bi i) * r i)) + ρ (bi i) * r i * Real.log (ρ (bi i)) := by
                  intro k i
                  have hρr := mul_pos (hρ (bi i)) (hr i)
                  have e : ρ (bi i) * r i * (p k i / (ρ (bi i) * r i)) = p k i := mul_div_cancel₀ _ hρr.ne'
                  rw [hψ, Real.log_div (hp k i).ne' hρr.ne', Real.log_mul (hρ (bi i)).ne' (hr i).ne']
                  linear_combination e
                have h2j : ∀ k j, c j * (Real.log (q k j) - Real.log (c j)) = q k j * ρ (bj j) - c j
                    - c j * ψ (q k j * ρ (bj j) / c j) - c j * Real.log (ρ (bj j)) := by
                  intro k j
                  have e : c j * (q k j * ρ (bj j) / c j) = q k j * ρ (bj j) := mul_div_cancel₀ _ (hc j).ne'
                  rw [hψ, Real.log_div (mul_pos (hq k j) (hρ (bj j))).ne' (hc j).ne',
                    Real.log_mul (hq k j).ne' (hρ (bj j)).ne']
                  linear_combination e
                have hsp : ∀ k, ∑ i, p k i = ∑ j, c j := by
                  intro k; simp only [hpdef]
                  rw [show (∑ i, ∑ j, N k i j) = ∑ j, ∑ i, N k i j from Finset.sum_comm]; simp only [hcs]
                have hsr : ∑ i, ρ (bi i) * r i = ∑ j, c j := by
                  simp only [← hwrow]; rw [Finset.sum_comm]; simp only [hwcol]
                have hslog : ∑ i, ρ (bi i) * r i * Real.log (ρ (bi i)) = ∑ j, c j * Real.log (ρ (bj j)) := by
                  calc ∑ i, ρ (bi i) * r i * Real.log (ρ (bi i))
                      = ∑ i, ∑ j, w i j * Real.log (ρ (bi i)) := by
                        refine Finset.sum_congr rfl (fun i _ => ?_); rw [← hwrow, Finset.sum_mul]
                    _ = ∑ i, ∑ j, w i j * Real.log (ρ (bj j)) :=
                        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
                          hwbb i j (fun n => Real.log (ρ n))))
                    _ = ∑ j, ∑ i, w i j * Real.log (ρ (bj j)) := Finset.sum_comm
                    _ = ∑ j, c j * Real.log (ρ (bj j)) := by
                        refine Finset.sum_congr rfl (fun j _ => ?_); rw [← hwcol, Finset.sum_mul]
                have hsq : ∀ k, ∑ j, q k j * ρ (bj j) ≤ ∑ i, ρ (bi i) * r i := by
                  intro k
                  simp only [hqdef, ← hMrs k, Finset.sum_mul, Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
                  rw [mul_comm (ρ (bi i))]
                  by_cases hAij : 0 < A i j
                  · exact mul_le_mul_of_nonneg_left (hρa (htri i j hAij)) ((hMP k).1 i j)
                  · rw [hMe, hNzero k i j hAij, mul_zero, zero_mul, zero_mul]
                have hdec : ∀ k, Φ (k+1) ≤ Φ k - S1 k - S2 k := by
                  intro k
                  have a1 : ∑ i, ρ (bi i) * r i * (Real.log (p k i) - Real.log (r i)) = ∑ i, p k i -
                      ∑ i, ρ (bi i) * r i - S1 k + ∑ i, ρ (bi i) * r i * Real.log (ρ (bi i)) := by
                    simp only [h1i, hS1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
                  have a2 : ∑ j, c j * (Real.log (q k j) - Real.log (c j)) = ∑ j, q k j * ρ (bj j) -
                      ∑ j, c j - S2 k - ∑ j, c j * Real.log (ρ (bj j)) := by
                    simp only [h2j, hS2, Finset.sum_sub_distrib]
                  rw [hΦs, a1, a2]
                  linarith only [hsp k, hsq k, hsr, hslog]
                -- lower bound
                have hlow : ∀ k i j, w i j * Real.log (w i j / c j) ≤ w i j * Real.log (w i j / N k i j) := by
                  intro k i j
                  by_cases hw : w i j = 0
                  · rw [hw, zero_mul, zero_mul]
                  · have hwp : 0 < w i j := lt_of_le_of_ne (hwnn i j) (Ne.symm hw)
                    have hNp := hNpos k i j (hwsupp i j hw).2
                    exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hwp (hc j))
                      (div_le_div_of_nonneg_left hwp.le hNp (hNle k i j))) hwp.le
                obtain ⟨K0, hK0⟩ : ∃ K : ℝ, K = ∑ i, ∑ j, w i j * Real.log (w i j / c j) := ⟨_, rfl⟩
                have hΦK : ∀ k, K0 ≤ Φ k := by
                  intro k; rw [hK0, hΦ]
                  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hlow k i j))
                have hΦb : ∀ n, Φ n + ∑ m ∈ Finset.range n, (S1 m + S2 m) ≤ Φ 0 := by
                  intro n
                  induction n with
                  | zero => rw [Finset.sum_range_zero, add_zero]
                  | succ n ih => rw [Finset.sum_range_succ]; linarith only [ih, hdec n]
                have hsumm : Summable (fun m => S1 m + S2 m) := by
                  refine summable_of_sum_range_le (c := Φ 0 - K0) (fun n => add_nonneg (hS1nn n) (hS2nn n))
                    (fun n => ?_)
                  linarith only [hΦb n, hΦK n]
                have hSt := hsumm.tendsto_atTop_zero
                have hS1t : Tendsto S1 atTop (𝓝 0) :=
                  squeeze_zero hS1nn (fun k => le_add_of_nonneg_right (hS2nn k)) hSt
                have hS2t : Tendsto S2 atTop (𝓝 0) :=
                  squeeze_zero hS2nn (fun k => le_add_of_nonneg_left (hS1nn k)) hSt
                have hconv : ∀ (x : ℕ → ℝ) (a : ℝ), 0 < a → (∀ k, 0 < x k) →
                    Tendsto (fun k => a * ψ (x k)) atTop (𝓝 0) → Tendsto x atTop (𝓝 1) := by
                  intro x a ha hx h
                  have hb : ∀ k, (Real.sqrt (x k) - 1) ^ 2 ≤ ψ (x k) := by
                    intro k
                    have hs : 0 < Real.sqrt (x k) := Real.sqrt_pos.2 (hx k)
                    have hx' : x k = Real.sqrt (x k) ^ 2 := (Real.sq_sqrt (hx k).le).symm
                    have hl := Real.log_le_sub_one_of_pos hs
                    rw [hψ]
                    conv_rhs => rw [hx', Real.log_pow]
                    have e : (Real.sqrt (x k) - 1) ^ 2 = Real.sqrt (x k) ^ 2 - 2 * Real.sqrt (x k) + 1 := by ring
                    rw [e, Nat.cast_ofNat]
                    linarith only [hl]
                  have h1 : Tendsto (fun k => ψ (x k)) atTop (𝓝 0) := by
                    have := h.const_mul a⁻¹
                    rw [mul_zero] at this
                    exact this.congr (fun k => inv_mul_cancel_left₀ ha.ne' _)
                  have h2 : Tendsto (fun k => (Real.sqrt (x k) - 1) ^ 2) atTop (𝓝 0) :=
                    squeeze_zero (fun k => sq_nonneg _) hb h1
                  have h3 : Tendsto (fun k => Real.sqrt (x k) - 1) atTop (𝓝 0) := by
                    have := h2.sqrt
                    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at this
                    exact (tendsto_zero_iff_abs_tendsto_zero _).2 this
                  have h4 := (h3.add_const 1).pow 2
                  rw [zero_add, one_pow] at h4
                  refine h4.congr (fun k => ?_)
                  rw [sub_add_cancel, Real.sq_sqrt (hx k).le]
                have hpt : ∀ i, Tendsto (fun k => p k i) atTop (𝓝 (ρ (bi i) * r i)) := by
                  intro i
                  have hρr : 0 < ρ (bi i) * r i := mul_pos (hρ _) (hr i)
                  have ht : Tendsto (fun k => ρ (bi i) * r i * ψ (p k i / (ρ (bi i) * r i))) atTop (𝓝 0) := by
                    refine squeeze_zero (fun k => mul_nonneg hρr.le (hψnn _ (div_pos (hp k i) hρr)))
                      (fun k => ?_) hS1t
                    rw [hS1]
                    exact Finset.single_le_sum (f := fun i => ρ (bi i) * r i * ψ (p k i / (ρ (bi i) * r i)))
                      (fun i' _ => mul_nonneg (mul_pos (hρ _) (hr i')).le
                        (hψnn _ (div_pos (hp k i') (mul_pos (hρ _) (hr i'))))) (Finset.mem_univ i)
                  have := (hconv _ _ hρr (fun k => div_pos (hp k i) hρr) ht).const_mul (ρ (bi i) * r i)
                  rw [mul_one] at this
                  exact this.congr (fun k => mul_div_cancel₀ _ hρr.ne')
                have hqt : ∀ j, Tendsto (fun k => q k j) atTop (𝓝 (c j / ρ (bj j))) := by
                  intro j
                  have hρj := hρ (bj j)
                  have ht : Tendsto (fun k => c j * ψ (q k j * ρ (bj j) / c j)) atTop (𝓝 0) := by
                    refine squeeze_zero (fun k => mul_nonneg (hc j).le
                      (hψnn _ (div_pos (mul_pos (hq k j) hρj) (hc j)))) (fun k => ?_) hS2t
                    rw [hS2]
                    exact Finset.single_le_sum (f := fun j => c j * ψ (q k j * ρ (bj j) / c j))
                      (fun j' _ => mul_nonneg (hc j').le
                        (hψnn _ (div_pos (mul_pos (hq k j') (hρ _)) (hc j')))) (Finset.mem_univ j)
                  have := (hconv _ _ (hc j) (fun k => div_pos (mul_pos (hq k j) hρj) (hc j)) ht).mul_const
                    (c j / ρ (bj j))
                  rw [one_mul] at this
                  refine this.congr (fun k => ?_)
                  rw [div_mul_div_comm, mul_assoc, mul_comm (ρ (bj j)) (c j), mul_div_assoc,
                    div_self (mul_pos (hc j) hρj).ne', mul_one]
                refine ⟨tendsto_pi_nhds.2 (fun i => ?_), tendsto_pi_nhds.2 (fun j => ?_), ?_⟩
                · refine (hpt i).congr (fun k => ?_); rw [hpdef]
                · refine (hqt j).congr (fun k => ?_); rw [hqdef]
                have hΦle : ∀ k, Φ k ≤ Φ 0 := by
                  intro k
                  have h1 := hΦb k
                  have h2 : 0 ≤ ∑ m ∈ Finset.range k, (S1 m + S2 m) :=
                    Finset.sum_nonneg (fun m _ => add_nonneg (hS1nn m) (hS2nn m))
                  linarith only [h1, h2]
                have hgle : ∀ k i j, w i j * Real.log (w i j / N k i j) - w i j * Real.log (w i j / c j) ≤
                    Φ 0 - K0 := by
                  intro k i j
                  have hg : ∀ i j, 0 ≤ w i j * Real.log (w i j / N k i j) - w i j * Real.log (w i j / c j) :=
                    fun i j => sub_nonneg.2 (hlow k i j)
                  have e : ∑ i, ∑ j, (w i j * Real.log (w i j / N k i j) - w i j * Real.log (w i j / c j)) =
                      Φ k - K0 := by
                    rw [hΦ, hK0]; simp only [Finset.sum_sub_distrib]
                  have h1 : w i j * Real.log (w i j / N k i j) - w i j * Real.log (w i j / c j) ≤
                      ∑ j', (w i j' * Real.log (w i j' / N k i j') - w i j' * Real.log (w i j' / c j')) :=
                    Finset.single_le_sum (f := fun j' => w i j' * Real.log (w i j' / N k i j') -
                      w i j' * Real.log (w i j' / c j')) (fun j' _ => hg i j') (Finset.mem_univ j)
                  have h2 : ∑ j', (w i j' * Real.log (w i j' / N k i j') - w i j' * Real.log (w i j' / c j')) ≤
                      ∑ i', ∑ j', (w i' j' * Real.log (w i' j' / N k i' j') -
                        w i' j' * Real.log (w i' j' / c j')) :=
                    Finset.single_le_sum (f := fun i' => ∑ j', (w i' j' * Real.log (w i' j' / N k i' j') -
                        w i' j' * Real.log (w i' j' / c j')))
                      (fun i' _ => Finset.sum_nonneg (fun j' _ => hg i' j')) (Finset.mem_univ i)
                  linarith only [h1, h2, e, hΦle k]
                obtain ⟨L, hL⟩ : ∃ L : ι → κ → ℝ, ∀ i j, L i j = Φ 0 - K0 + w i j * Real.log (w i j / c j) :=
                  ⟨_, fun _ _ => rfl⟩
                have hNlb : ∀ k i j, 0 < w i j → w i j / Real.exp (L i j / w i j) ≤ N k i j := by
                  intro k i j hw
                  have hNp := hNpos k i j (hwsupp i j hw.ne').2
                  have h1 : Real.log (w i j / N k i j) ≤ L i j / w i j := by
                    rw [le_div_iff₀ hw, hL]
                    linarith only [hgle k i j, mul_comm (w i j) (Real.log (w i j / N k i j))]
                  rw [Real.log_le_iff_le_exp (div_pos hw hNp), div_le_iff₀ hNp] at h1
                  rw [div_le_iff₀ (Real.exp_pos _)]
                  linarith only [h1, mul_comm (N k i j) (Real.exp (L i j / w i j))]
                obtain ⟨f, hf⟩ : ∃ f : ι → κ → ℝ, ∀ i j,
                    f i j = if 0 < w i j then w i j / Real.exp (L i j / w i j) else 1 := ⟨_, fun _ _ => rfl⟩
                have hfpos : ∀ i j, 0 < f i j := by
                  intro i j; rw [hf]; split_ifs with h
                  · exact div_pos h (Real.exp_pos _)
                  · exact one_pos
                have hS0 : 0 ≤ ∑ i, ∑ j, (f i j)⁻¹ :=
                  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => (inv_pos.2 (hfpos i j)).le))
                refine ⟨(1 + ∑ i, ∑ j, (f i j)⁻¹)⁻¹, inv_pos.2 (by linarith only [hS0]), ?_⟩
                intro k i j hb hAij
                have hw := hwpos i j hb hAij
                have h1 : (f i j)⁻¹ ≤ 1 + ∑ i, ∑ j, (f i j)⁻¹ := by
                  have a : (f i j)⁻¹ ≤ ∑ j', (f i j')⁻¹ :=
                    Finset.single_le_sum (f := fun j' => (f i j')⁻¹) (fun j' _ => (inv_pos.2 (hfpos i j')).le)
                      (Finset.mem_univ j)
                  have b : ∑ j', (f i j')⁻¹ ≤ ∑ i', ∑ j', (f i' j')⁻¹ :=
                    Finset.single_le_sum (f := fun i' => ∑ j', (f i' j')⁻¹)
                      (fun i' _ => Finset.sum_nonneg (fun j' _ => (inv_pos.2 (hfpos i' j')).le))
                      (Finset.mem_univ i)
                  linarith only [a, b]
                have h2 := inv_anti₀ (inv_pos.2 (hfpos i j)) h1
                rw [inv_inv] at h2
                calc _ ≤ f i j := h2
                  _ = w i j / Real.exp (L i j / w i j) := by rw [hf, if_pos hw]
                  _ ≤ N k i j := hNlb k i j hw

              set_option maxHeartbeats 0 in
              have partC2 : ∀ (bi : ι → ℕ) (bj : κ → ℕ) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρa : Antitone ρ) (htri : ∀ i j, 0 < A i j → bi i ≤ bj j) (Ms : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hMs : ∀ i j, Ms i j = if bi i = bj j then A i j * u i * v j else 0) (hMr : ∀ i, ∑ j, Ms i j = r i) (hMc : ∀ j, ∑ i, Ms i j = c j / ρ (bj j)) (h1 : Tendsto (fun k i => ∑ j, sinkhornN A r c k i j) atTop (𝓝 (fun i => ρ (bi i) * r i))) (h2 : Tendsto (fun k j => ∑ i, sinkhornM A r c k i j) atTop (𝓝 (fun j => c j / ρ (bj j)))) (h3 : ∃ δ > 0, ∀ k i j, bi i = bj j → 0 < A i j → δ ≤ sinkhornN A r c k i j), (Tendsto (sinkhornM A r c) atTop (𝓝 Ms) ∧ Tendsto (sinkhornN A r c) atTop (𝓝 (fun i j => ρ (bi i) * Ms i j))) := by
                intro bi bj ρ hρ hρa htri Ms u v hu hv hMs hMr hMc h1 h2 h3
                clear partA1 partA1cd partA2a partA2b partB1 partB2 partC1
                classical
                obtain ⟨δ, hδ, hδN⟩ := h3
                -- scaling form
                have hSrowpos : ∀ B : Matrix ι κ ℝ, (∃ x : ι → ℝ, ∃ y : κ → ℝ, (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧
                    ∀ i j, B i j = A i j * x i * y j) → ∀ i, 0 < ∑ j, B i j := by
                  rintro B ⟨x, y, hx, hy, hB⟩ i
                  obtain ⟨j, hj⟩ := hrow i
                  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => B i j)
                    (fun j _ => ?_) (Finset.mem_univ j))
                  · rw [hB]; exact mul_pos (mul_pos hj (hx i)) (hy j)
                  · show 0 ≤ B i j
                    rw [hB]; exact mul_nonneg (mul_nonneg (hA i j) (hx i).le) (hy j).le
                have hScolpos : ∀ B : Matrix ι κ ℝ, (∃ x : ι → ℝ, ∃ y : κ → ℝ, (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧
                    ∀ i j, B i j = A i j * x i * y j) → ∀ j, 0 < ∑ i, B i j := by
                  rintro B ⟨x, y, hx, hy, hB⟩ j
                  obtain ⟨i, hi⟩ := hcol j
                  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i => B i j)
                    (fun i _ => ?_) (Finset.mem_univ i))
                  · rw [hB]; exact mul_pos (mul_pos hi (hx i)) (hy j)
                  · show 0 ≤ B i j
                    rw [hB]; exact mul_nonneg (mul_nonneg (hA i j) (hx i).le) (hy j).le
                have hSrow : ∀ B : Matrix ι κ ℝ, (∃ x : ι → ℝ, ∃ y : κ → ℝ, (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧
                    ∀ i j, B i j = A i j * x i * y j) → (∃ x : ι → ℝ, ∃ y : κ → ℝ, (∀ i, 0 < x i) ∧
                    (∀ j, 0 < y j) ∧ ∀ i j, rowNormMat r B i j = A i j * x i * y j) := by
                  intro B hBs
                  have hp := hSrowpos B hBs
                  obtain ⟨x, y, hx, hy, hB⟩ := hBs
                  refine ⟨fun i => r i / (∑ j, B i j) * x i, y, fun i => mul_pos (div_pos (hr i) (hp i)) (hx i),
                    hy, fun i j => ?_⟩
                  show r i / (∑ j, B i j) * B i j = A i j * (r i / (∑ j, B i j) * x i) * y j
                  rw [hB, mul_left_comm (A i j), mul_assoc, mul_assoc, mul_assoc]
                have hScol : ∀ B : Matrix ι κ ℝ, (∃ x : ι → ℝ, ∃ y : κ → ℝ, (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧
                    ∀ i j, B i j = A i j * x i * y j) → (∃ x : ι → ℝ, ∃ y : κ → ℝ, (∀ i, 0 < x i) ∧
                    (∀ j, 0 < y j) ∧ ∀ i j, colNormMat c B i j = A i j * x i * y j) := by
                  intro B hBs
                  have hp := hScolpos B hBs
                  obtain ⟨x, y, hx, hy, hB⟩ := hBs
                  refine ⟨x, fun j => c j / (∑ i, B i j) * y j, hx, fun j => mul_pos (div_pos (hc j) (hp j)) (hy j),
                    fun i j => ?_⟩
                  show c j / (∑ i, B i j) * B i j = A i j * x i * (c j / (∑ i, B i j) * y j)
                  rw [hB, mul_left_comm, mul_assoc]
                have hAs : ∃ x : ι → ℝ, ∃ y : κ → ℝ, (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧
                    ∀ i j, A i j = A i j * x i * y j :=
                  ⟨fun _ => 1, fun _ => 1, fun _ => one_pos, fun _ => one_pos, fun i j => by rw [mul_one, mul_one]⟩
                have hNs : ∀ k, ∃ x : ι → ℝ, ∃ y : κ → ℝ, (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧
                    ∀ i j, sinkhornN A r c k i j = A i j * x i * y j := by
                  intro k
                  induction k with
                  | zero => exact hScol A hAs
                  | succ k ih => exact hScol _ (hSrow _ ih)
                have hMsc : ∀ k, ∃ x : ι → ℝ, ∃ y : κ → ℝ, (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧
                    ∀ i j, sinkhornM A r c k i j = A i j * x i * y j := fun k => hSrow _ (hNs k)
                have hcolsum : ∀ B : Matrix ι κ ℝ, (∃ x : ι → ℝ, ∃ y : κ → ℝ, (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧
                    ∀ i j, B i j = A i j * x i * y j) → ∀ j, ∑ i, colNormMat c B i j = c j := by
                  intro B hBs j
                  show ∑ i, c j / (∑ i', B i' j) * B i j = c j
                  rw [← Finset.mul_sum, div_mul_cancel₀ _ (hScolpos B hBs j).ne']
                have hrowsum : ∀ B : Matrix ι κ ℝ, (∃ x : ι → ℝ, ∃ y : κ → ℝ, (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧
                    ∀ i j, B i j = A i j * x i * y j) → ∀ i, ∑ j, rowNormMat r B i j = r i := by
                  intro B hBs i
                  show ∑ j, r i / (∑ j', B i j') * B i j = r i
                  rw [← Finset.mul_sum, div_mul_cancel₀ _ (hSrowpos B hBs i).ne']
                have hNcol : ∀ k j, ∑ i, sinkhornN A r c k i j = c j := by
                  intro k j
                  cases k with
                  | zero => exact hcolsum A hAs j
                  | succ k => exact hcolsum _ (hSrow _ (hNs k)) j
                have hMrow : ∀ k i, ∑ j, sinkhornM A r c k i j = r i := fun k i => hrowsum _ (hNs k) i
                have hNnn : ∀ k i j, 0 ≤ sinkhornN A r c k i j := by
                  intro k i j; obtain ⟨x, y, hx, hy, h⟩ := hNs k; rw [h]
                  exact mul_nonneg (mul_nonneg (hA i j) (hx i).le) (hy j).le
                have hMnn : ∀ k i j, 0 ≤ sinkhornM A r c k i j := by
                  intro k i j; obtain ⟨x, y, hx, hy, h⟩ := hMsc k; rw [h]
                  exact mul_nonneg (mul_nonneg (hA i j) (hx i).le) (hy j).le
                have hM0 : ∀ k i j, A i j = 0 → sinkhornM A r c k i j = 0 := by
                  intro k i j hij; obtain ⟨x, y, hx, hy, h⟩ := hMsc k; rw [h, hij, zero_mul, zero_mul]
                have hMle : ∀ k i j, sinkhornM A r c k i j ≤ r i := by
                  intro k i j
                  rw [← hMrow k i]
                  exact Finset.single_le_sum (f := fun j => sinkhornM A r c k i j) (fun j _ => hMnn k i j)
                    (Finset.mem_univ j)
                have hppos : ∀ k i, 0 < ∑ j, sinkhornN A r c k i j := fun k i => hSrowpos _ (hNs k) i
                have hple : ∀ k i, ∑ j, sinkhornN A r c k i j ≤ ∑ j, c j := by
                  intro k i
                  refine Finset.sum_le_sum (fun j _ => ?_)
                  rw [← hNcol k j]
                  exact Finset.single_le_sum (f := fun i => sinkhornN A r c k i j) (fun i _ => hNnn k i j)
                    (Finset.mem_univ i)
                have hMlow : ∀ k i j, bi i = bj j → 0 < A i j → r i * δ / ∑ j, c j ≤ sinkhornM A r c k i j := by
                  intro k i j hb hA'
                  have h1 := hppos k i
                  show _ ≤ r i / (∑ j, sinkhornN A r c k i j) * sinkhornN A r c k i j
                  rw [div_mul_eq_mul_div]
                  exact (div_le_div_of_nonneg_left (mul_nonneg (hr i).le hδ.le) h1 (hple k i)).trans
                    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hδN k i j hb hA') (hr i).le) h1.le)
                have hlim : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ L : ι → κ → ℝ,
                    (∀ i j, Tendsto (fun n => sinkhornM A r c (φ n) i j) atTop (𝓝 (L i j))) →
                    ∀ i j, L i j = Ms i j := by
                  intro φ hφ L hL
                  have hLnn : ∀ i j, 0 ≤ L i j := fun i j =>
                    ge_of_tendsto' (hL i j) (fun n => hMnn _ i j)
                  have hL0 : ∀ i j, A i j = 0 → L i j = 0 := by
                    intro i j hij
                    refine tendsto_nhds_unique (hL i j) ?_
                    simp only [hM0 _ i j hij]
                    exact tendsto_const_nhds
                  have hLrow : ∀ i, ∑ j, L i j = r i := by
                    intro i
                    refine tendsto_nhds_unique (tendsto_finsetSum _ (fun j _ => hL i j)) ?_
                    simp only [hMrow]
                    exact tendsto_const_nhds
                  have hLcol : ∀ j, ∑ i, L i j = c j / ρ (bj j) := by
                    intro j
                    refine tendsto_nhds_unique (tendsto_finsetSum _ (fun i _ => hL i j)) ?_
                    exact (tendsto_pi_nhds.1 (h2.comp hφ)) j
                  have hLlow : ∀ i j, bi i = bj j → 0 < A i j → r i * δ / ∑ j, c j ≤ L i j := fun i j hb ha =>
                    ge_of_tendsto' (hL i j) (fun n => hMlow _ i j hb ha)
                  have hCpos : 0 < ∑ j, c j := by
                    obtain ⟨i0⟩ := ‹Nonempty ι›
                    obtain ⟨j0, -⟩ := hrow i0
                    exact Finset.sum_pos (fun j _ => hc j) ⟨j0, Finset.mem_univ _⟩
                  have hLpos : ∀ i j, bi i = bj j → 0 < A i j → 0 < L i j := fun i j hb ha =>
                    lt_of_lt_of_le (div_pos (mul_pos (hr i) hδ) hCpos) (hLlow i j hb ha)
                  -- step 3
                  have hwt : ∀ X : ι → κ → ℝ, (∀ i, ∑ j, X i j = r i) → (∀ j, ∑ i, X i j = c j / ρ (bj j)) →
                      ∑ i, ∑ j, X i j * ((bj j : ℝ) - bi i) =
                        ∑ j, c j / ρ (bj j) * bj j - ∑ i, r i * bi i := by
                    intro X hXr hXc
                    simp only [mul_sub, Finset.sum_sub_distrib]
                    congr 1
                    · rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl (fun j _ => ?_)
                      rw [← Finset.sum_mul, hXc]
                    · refine Finset.sum_congr rfl (fun i _ => ?_)
                      rw [← Finset.sum_mul, hXr]
                  have hMs0 : ∑ i, ∑ j, Ms i j * ((bj j : ℝ) - bi i) = 0 := by
                    refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
                    by_cases h : bi i = bj j
                    · rw [hMs, if_pos h, h, sub_self, mul_zero]
                    · rw [hMs, if_neg h, zero_mul]
                  have hLs0 : ∑ i, ∑ j, L i j * ((bj j : ℝ) - bi i) = 0 := by
                    rw [hwt L hLrow hLcol, ← hwt Ms hMr hMc, hMs0]
                  have hterm : ∀ i j, 0 ≤ L i j * ((bj j : ℝ) - bi i) := by
                    intro i j
                    rcases (hA i j).lt_or_eq with ha | ha
                    · have := htri i j ha
                      have : (bi i : ℝ) ≤ bj j := by exact_mod_cast this
                      exact mul_nonneg (hLnn i j) (sub_nonneg.2 this)
                    · rw [hL0 i j ha.symm, zero_mul]
                  have hLoff : ∀ i j, bi i ≠ bj j → L i j = 0 := by
                    intro i j hb
                    have h0 : L i j * ((bj j : ℝ) - bi i) = 0 := by
                      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
                        (fun j _ => hterm i j))).1 hLs0 i (Finset.mem_univ _)
                      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm i j)).1 this j
                        (Finset.mem_univ _)
                    rcases (hA i j).lt_or_eq with ha | ha
                    · have h' := htri i j ha
                      have : (bi i : ℝ) < bj j := by exact_mod_cast lt_of_le_of_ne h' hb
                      rcases mul_eq_zero.1 h0 with h | h
                      · exact h
                      · exact absurd h (sub_pos.2 this).ne'
                    · exact hL0 i j ha.symm
                  -- step 4
                  let T : ((ι → ℝ) × (κ → ℝ)) →ₗ[ℝ] (ι × κ → ℝ) :=
                    { toFun := fun ab p => if bi p.1 = bj p.2 ∧ 0 < A p.1 p.2 then ab.1 p.1 + ab.2 p.2 else 0
                      map_add' := by
                        intro x y; funext p
                        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
                        split_ifs
                        · exact add_add_add_comm _ _ _ _
                        · exact (add_zero 0).symm
                      map_smul' := by
                        intro t x; funext p
                        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
                        split_ifs
                        · exact (mul_add _ _ _).symm
                        · exact (mul_zero t).symm }
                  have hTapp : ∀ ab p, T ab p =
                      if bi p.1 = bj p.2 ∧ 0 < A p.1 p.2 then ab.1 p.1 + ab.2 p.2 else 0 := fun _ _ => rfl
                  have hVcl : IsClosed ((LinearMap.range T : Submodule ℝ (ι × κ → ℝ)) : Set (ι × κ → ℝ)) :=
                    Submodule.closed_of_finiteDimensional _
                  let z : ℕ → (ι × κ → ℝ) := fun n p => if bi p.1 = bj p.2 ∧ 0 < A p.1 p.2 then
                    Real.log (sinkhornM A r c (φ n) p.1 p.2) - Real.log (A p.1 p.2) else 0
                  have hzV : ∀ n, z n ∈ LinearMap.range T := by
                    intro n
                    obtain ⟨x, y, hx, hy, h⟩ := hMsc (φ n)
                    refine ⟨(fun i => Real.log (x i), fun j => Real.log (y j)), ?_⟩
                    funext p
                    rw [hTapp]
                    simp only [z]
                    split_ifs with hp
                    · rw [h, Real.log_mul (mul_pos hp.2 (hx p.1)).ne' (hy p.2).ne',
                        Real.log_mul hp.2.ne' (hx p.1).ne', add_assoc, add_sub_cancel_left]
                    · rfl
                  let zL : ι × κ → ℝ := fun p => if bi p.1 = bj p.2 ∧ 0 < A p.1 p.2 then
                    Real.log (L p.1 p.2) - Real.log (A p.1 p.2) else 0
                  have hz : Tendsto z atTop (𝓝 zL) := by
                    refine tendsto_pi_nhds.2 (fun p => ?_)
                    simp only [z, zL]
                    split_ifs with hp
                    · exact ((hL p.1 p.2).log (hLpos p.1 p.2 hp.1 hp.2).ne').sub tendsto_const_nhds
                    · exact tendsto_const_nhds
                  have hzLV : zL ∈ LinearMap.range T :=
                    hVcl.mem_of_tendsto hz (Eventually.of_forall hzV)
                  obtain ⟨⟨α, β⟩, hαβ⟩ := hzLV
                  have hD : ∀ i j, bi i = bj j → 0 < A i j →
                      Real.log (L i j) - Real.log (Ms i j) = (α i - Real.log (u i)) + (β j - Real.log (v j)) := by
                    intro i j hb ha
                    have e := congrFun hαβ (i, j)
                    rw [hTapp] at e
                    simp only [zL, hb, ha, and_self, if_true] at e
                    rw [hMs, if_pos hb, Real.log_mul (mul_pos ha (hu i)).ne' (hv j).ne',
                      Real.log_mul ha.ne' (hu i).ne']
                    linarith only [e]
                  have hoff : ∀ i j, ¬ (bi i = bj j ∧ 0 < A i j) → L i j = 0 ∧ Ms i j = 0 := by
                    intro i j hn
                    by_cases hb : bi i = bj j
                    · have ha : A i j = 0 := le_antisymm (not_lt.1 (fun h => hn ⟨hb, h⟩)) (hA i j)
                      refine ⟨hL0 i j ha, ?_⟩
                      rw [hMs, if_pos hb, ha, zero_mul, zero_mul]
                    · exact ⟨hLoff i j hb, by rw [hMs, if_neg hb]⟩
                  have hkey : ∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ (x - y) * (Real.log x - Real.log y) ∧
                      ((x - y) * (Real.log x - Real.log y) = 0 → x = y) := by
                    intro x y hx hy
                    rcases lt_trichotomy x y with h | h | h
                    · have := Real.log_lt_log hx h
                      have hp : 0 < (x - y) * (Real.log x - Real.log y) :=
                        mul_pos_of_neg_of_neg (sub_neg.2 h) (sub_neg.2 this)
                      exact ⟨hp.le, fun h0 => absurd h0 hp.ne'⟩
                    · subst h; rw [sub_self, zero_mul]; exact ⟨le_rfl, fun _ => rfl⟩
                    · have := Real.log_lt_log hy h
                      have hp : 0 < (x - y) * (Real.log x - Real.log y) :=
                        mul_pos (sub_pos.2 h) (sub_pos.2 this)
                      exact ⟨hp.le, fun h0 => absurd h0 hp.ne'⟩
                  let a : ι → ℝ := fun i => α i - Real.log (u i)
                  let b : κ → ℝ := fun j => β j - Real.log (v j)
                  have hsum0 : ∑ i, ∑ j, (L i j - Ms i j) * (a i + b j) = 0 := by
                    simp only [mul_add, Finset.sum_add_distrib]
                    have e1 : ∑ i, ∑ j, (L i j - Ms i j) * a i = 0 := by
                      refine Finset.sum_eq_zero (fun i _ => ?_)
                      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hLrow, hMr, sub_self, zero_mul]
                    have e2 : ∑ i, ∑ j, (L i j - Ms i j) * b j = 0 := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_eq_zero (fun j _ => ?_)
                      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hLcol, hMc, sub_self, zero_mul]
                    rw [e1, e2, add_zero]
                  have hMspos : ∀ i j, bi i = bj j → 0 < A i j → 0 < Ms i j := by
                    intro i j hb ha
                    rw [hMs, if_pos hb]; exact mul_pos (mul_pos ha (hu i)) (hv j)
                  have hterm2 : ∀ i j, 0 ≤ (L i j - Ms i j) * (a i + b j) := by
                    intro i j
                    by_cases hp : bi i = bj j ∧ 0 < A i j
                    · have := hD i j hp.1 hp.2
                      simp only [a, b]; rw [← this]
                      exact (hkey _ _ (hLpos i j hp.1 hp.2) (hMspos i j hp.1 hp.2)).1
                    · obtain ⟨h1, h2⟩ := hoff i j hp
                      rw [h1, h2, sub_self, zero_mul]
                  intro i j
                  by_cases hp : bi i = bj j ∧ 0 < A i j
                  · have h0 : (L i j - Ms i j) * (a i + b j) = 0 := by
                      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
                        (fun j _ => hterm2 i j))).1 hsum0 i (Finset.mem_univ _)
                      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm2 i j)).1 this j
                        (Finset.mem_univ _)
                    have := hD i j hp.1 hp.2
                    simp only [a, b] at h0; rw [← this] at h0
                    exact (hkey _ _ (hLpos i j hp.1 hp.2) (hMspos i j hp.1 hp.2)).2 h0
                  · obtain ⟨h1, h2⟩ := hoff i j hp
                    rw [h1, h2]
                have hMf : Tendsto (fun k => (fun i j => sinkhornM A r c k i j : ι → κ → ℝ)) atTop
                    (𝓝 (fun i j => Ms i j)) := by
                  refine tendsto_of_subseq_tendsto (fun ns hns => ?_)
                  let K : Set (ι → κ → ℝ) := Set.pi Set.univ (fun i => Set.pi Set.univ (fun _ => Set.Icc 0 (r i)))
                  have hK : IsCompact K := isCompact_univ_pi (fun i => isCompact_univ_pi (fun _ => isCompact_Icc))
                  have hmem : ∀ n, (fun i j => sinkhornM A r c (ns n) i j : ι → κ → ℝ) ∈ K := by
                    intro n
                    simp only [K, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
                    exact fun i j => ⟨hMnn _ i j, hMle _ i j⟩
                  obtain ⟨L, -, ψ, hψ, hconv⟩ := hK.tendsto_subseq hmem
                  refine ⟨ψ, ?_⟩
                  have hLMs := hlim (ns ∘ ψ) (hns.comp hψ.tendsto_atTop) L
                    (fun i j => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hconv i) j)
                  have hL : L = fun i j => Ms i j := funext fun i => funext fun j => hLMs i j
                  rw [hL] at hconv
                  exact hconv
                have hMe : ∀ i j, Tendsto (fun k => sinkhornM A r c k i j) atTop (𝓝 (Ms i j)) :=
                  fun i j => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hMf i) j
                have hNe : ∀ i j, Tendsto (fun k => sinkhornN A r c k i j) atTop
                    (𝓝 (ρ (bi i) * Ms i j)) := by
                  intro i j
                  have hp := tendsto_pi_nhds.1 h1 i
                  have h := ((hMe i j).mul hp).div_const (r i)
                  have hri := (hr i).ne'
                  have e1 : Ms i j * (ρ (bi i) * r i) / r i = ρ (bi i) * Ms i j := by
                    rw [← mul_assoc, mul_div_assoc, div_self hri, mul_one, mul_comm]
                  rw [e1] at h
                  refine h.congr (fun k => ?_)
                  show r i / (∑ j, sinkhornN A r c k i j) * sinkhornN A r c k i j *
                    (∑ j, sinkhornN A r c k i j) / r i = sinkhornN A r c k i j
                  rw [mul_comm (r i / _), mul_assoc, div_mul_cancel₀ _ (hppos k i).ne', mul_div_assoc,
                    div_self hri, mul_one]
                exact ⟨tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hMe i j,
                  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hNe i j⟩

              set_option maxHeartbeats 0 in
              have partG : ∀ (ch : ExtremeChain A r c) (rc : RefinedChain ch) (B : (k : Fin ch.θ) → (a : Fin (rc.α k)) →
                        Matrix {i // i ∈ rc.I k a} {j // j ∈ rc.J k a} ℝ) (hB : ∀ (k : Fin ch.θ) (a : Fin (rc.α k)),
                        IsScaling (fun (i : {i // i ∈ rc.I k a}) (j : {j // j ∈ rc.J k a}) => A i j)
                          (fun i => r i / ch.Rk k) (fun j => c j / ch.Ck k) (B k a)), (∃ (bi : ι → ℕ) (bj : κ → ℕ) (ρ : ℕ → ℝ) (u : ι → ℝ) (v : κ → ℝ), (∀ n, 0 < ρ n) ∧ Antitone ρ ∧ (∀ i j, 0 < A i j → bi i ≤ bj j) ∧ (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧ (∀ i j, blockDiag rc ch.Rk B i j = if bi i = bj j then A i j * u i * v j else 0) ∧ (∀ i, ∑ j, blockDiag rc ch.Rk B i j = r i) ∧ (∀ j, ∑ i, blockDiag rc ch.Rk B i j = c j / ρ (bj j)) ∧ (∀ i j, blockDiag rc ch.Ck B i j = ρ (bi i) * blockDiag rc ch.Rk B i j)) := by
                intro ch rc B hB
                clear partA1 partA1cd partA2a partA2b partB1 partB2 partC1 partC2
                classical
                have hXanti : ∀ k k' : Fin (ch.θ+1), k ≤ k' → ch.X k' ⊆ ch.X k :=
                  fun k k' h => ch.X_anti.antitone h
                have hYmono : ∀ k k' : Fin (ch.θ+1), k ≤ k' → ch.Y k ⊆ ch.Y k' :=
                  fun k k' h => ch.Y_mono.monotone h
                have hXr : ∀ k (a b : Fin (rc.α k + 1)), a ≤ b → rc.Xr k b ⊆ rc.Xr k a :=
                  fun k a b h => (rc.X_anti k).antitone h
                have hYr : ∀ k (a b : Fin (rc.α k + 1)), a ≤ b → rc.Yr k a ⊆ rc.Yr k b :=
                  fun k a b h => (rc.Y_mono k).monotone h
                have hXr_lo : ∀ k b, rc.Xr k b ⊆ ch.X k.castSucc := fun k b => by
                  rw [← rc.start_X k]; exact hXr k 0 b (Fin.zero_le _)
                have hXr_hi : ∀ k b, ch.X k.succ ⊆ rc.Xr k b := fun k b => by
                  rw [← rc.last_X k]; exact hXr k b _ (Fin.le_last _)
                have hYr_lo : ∀ k b, rc.Yr k b ⊆ ch.Y k.succ := fun k b => by
                  rw [← rc.last_Y k]; exact hYr k b _ (Fin.le_last _)
                have hYr_hi : ∀ k b, ch.Y k.castSucc ⊆ rc.Yr k b := fun k b => by
                  rw [← rc.start_Y k]; exact hYr k 0 b (Fin.zero_le _)
                have hstab : ∀ k b, SinkhornHall.IsStable A (rc.Xr k b) (rc.Yr k b) := fun k b => (rc.mem k b).1
                -- extreme point criterion
                have hseg1 : ∀ (a b s p q t : ℝ), 0 < a → 0 < b → a + b = 1 → s ≠ 0 → s * (p - t) ≤ 0 →
                    s * (q - t) ≤ 0 → a * p + b * q = t → p = t ∧ q = t := by
                  intro a b s p q t ha hb hab hs hp hq he
                  have hsum : a * (s * (p - t)) + b * (s * (q - t)) = 0 := by
                    linear_combination s * he - (s * t) * hab
                  have t1 := mul_nonpos_of_nonneg_of_nonpos ha.le hp
                  have t2 := mul_nonpos_of_nonneg_of_nonpos hb.le hq
                  have u1 : a * (s * (p - t)) = 0 := le_antisymm t1 (by linarith only [hsum, t2])
                  have u2 : b * (s * (q - t)) = 0 := le_antisymm t2 (by linarith only [hsum, t1])
                  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp u1).resolve_left ha.ne')).resolve_left hs),
                    sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp u2).resolve_left hb.ne')).resolve_left hs)⟩
                have hext : ∀ (P : ℝ × ℝ) (s1 s2 : ℝ), s1 ≠ 0 → s2 ≠ 0 → P ∈ stablePoints A r c →
                    (∀ z ∈ stablePoints A r c, s1 * (z.1 - P.1) ≤ 0 ∧ s2 * (z.2 - P.2) ≤ 0) →
                    P ∈ (convS A r c).extremePoints ℝ := by
                  intro P s1 s2 hs1 hs2 hP hz
                  have hconv : convS A r c ⊆
                      {z : ℝ × ℝ | s1 * (z.1 - P.1) ≤ 0 ∧ s2 * (z.2 - P.2) ≤ 0} := by
                    apply convexHull_min hz
                    intro x hx y hy a b ha hb hab
                    obtain ⟨hx1, hx2⟩ := hx
                    obtain ⟨hy1, hy2⟩ := hy
                    show s1 * ((a • x + b • y).1 - P.1) ≤ 0 ∧ s2 * ((a • x + b • y).2 - P.2) ≤ 0
                    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                    have e1 : s1 * (a * x.1 + b * y.1 - P.1) =
                        a * (s1 * (x.1 - P.1)) + b * (s1 * (y.1 - P.1)) := by
                      linear_combination (s1 * P.1) * hab
                    have e2 : s2 * (a * x.2 + b * y.2 - P.2) =
                        a * (s2 * (x.2 - P.2)) + b * (s2 * (y.2 - P.2)) := by
                      linear_combination (s2 * P.2) * hab
                    rw [e1, e2]
                    exact ⟨add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx1) (mul_nonpos_of_nonneg_of_nonpos hb hy1),
                      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx2) (mul_nonpos_of_nonneg_of_nonpos hb hy2)⟩
                  rw [mem_extremePoints_iff_left]
                  refine ⟨subset_convexHull ℝ _ hP, ?_⟩
                  intro x1 hx1 x2 hx2 hseg
                  obtain ⟨a, b, ha, hb, hab, hP'⟩ := hseg
                  have h1 := hconv hx1
                  have h2 := hconv hx2
                  obtain ⟨h11, h12⟩ := h1
                  obtain ⟨h21, h22⟩ := h2
                  have e1 : a * x1.1 + b * x2.1 = P.1 := by
                    have := congrArg Prod.fst hP'
                    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this; exact this
                  have e2 : a * x1.2 + b * x2.2 = P.2 := by
                    have := congrArg Prod.snd hP'
                    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this; exact this
                  have q1 := hseg1 a b s1 _ _ _ ha hb hab hs1 h11 h21 e1
                  have q2 := hseg1 a b s2 _ _ _ ha hb hab hs2 h12 h22 e2
                  exact Prod.ext q1.1 q2.1
                have hR : 0 < ∑ i, r i := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
                obtain ⟨i0⟩ := ‹Nonempty ι›
                obtain ⟨j0, -⟩ := hrow i0
                have hC : 0 < ∑ j, c j := Finset.sum_pos (fun j _ => hc j) ⟨j0, Finset.mem_univ _⟩
                have hE1 : IsExtremeStable A r c Finset.univ ∅ := by
                  have hst : SinkhornHall.IsStable A Finset.univ ∅ :=
                    fun i _ j hj => absurd hj (Finset.notMem_empty j)
                  refine ⟨hst, ?_, ?_⟩
                  · intro h
                    exact hR.ne' (congrArg Prod.fst h)
                  · apply hext _ 1 (-1) one_ne_zero (neg_ne_zero.mpr one_ne_zero) ⟨Finset.univ, ∅, hst, rfl⟩
                    rintro z ⟨X, Y, hXY, rfl⟩
                    refine ⟨?_, ?_⟩
                    · show 1 * (∑ i ∈ X, r i - ∑ i, r i) ≤ 0
                      rw [one_mul, sub_nonpos]
                      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) (fun i _ _ => (hr i).le)
                    · show -1 * (∑ j ∈ Y, c j - ∑ j ∈ ∅, c j) ≤ 0
                      rw [Finset.sum_empty, sub_zero, neg_one_mul, neg_nonpos]
                      exact Finset.sum_nonneg (fun j _ => (hc j).le)
                have hE2 : IsExtremeStable A r c ∅ Finset.univ := by
                  have hst : SinkhornHall.IsStable A ∅ Finset.univ :=
                    fun i hi _ _ => absurd hi (Finset.notMem_empty i)
                  refine ⟨hst, ?_, ?_⟩
                  · intro h
                    exact hC.ne' (congrArg Prod.snd h)
                  · apply hext _ (-1) 1 (neg_ne_zero.mpr one_ne_zero) one_ne_zero ⟨∅, Finset.univ, hst, rfl⟩
                    rintro z ⟨X, Y, hXY, rfl⟩
                    refine ⟨?_, ?_⟩
                    · show -1 * (∑ i ∈ X, r i - ∑ i ∈ ∅, r i) ≤ 0
                      rw [Finset.sum_empty, sub_zero, neg_one_mul, neg_nonpos]
                      exact Finset.sum_nonneg (fun j _ => (hr j).le)
                    · show 1 * (∑ j ∈ Y, c j - ∑ j, c j) ≤ 0
                      rw [one_mul, sub_nonpos]
                      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Y) (fun i _ _ => (hc i).le)
                obtain ⟨k1, hk1X, hk1Y⟩ := ch.complete _ _ hE1
                obtain ⟨k2, hk2X, hk2Y⟩ := ch.complete _ _ hE2
                have hX0 : ch.X 0 = Finset.univ := Finset.eq_univ_of_forall fun i =>
                  hXanti 0 k1 (Fin.zero_le _) (hk1X ▸ Finset.mem_univ i)
                have hY0 : ch.Y 0 = ∅ := Finset.subset_empty.mp (hk1Y ▸ hYmono 0 k1 (Fin.zero_le _))
                have hXl : ch.X (Fin.last _) = ∅ := Finset.subset_empty.mp (hk2X ▸ hXanti k2 _ (Fin.le_last _))
                have hYl : ch.Y (Fin.last _) = Finset.univ := Finset.eq_univ_of_forall fun j =>
                  hYmono k2 _ (Fin.le_last _) (hk2Y ▸ Finset.mem_univ j)
                -- lambda facts
                have hlam : ∀ k : Fin ch.θ, 0 < ch.Rk k ∧ 0 < ch.Ck k ∧
                    (1 - rc.lam k) * ch.Rk k = rc.lam k * ch.Ck k ∧ 0 < rc.lam k := by
                  intro k
                  have m0 := rc.mem k 0
                  rw [rc.start_X, rc.start_Y] at m0
                  have m1 := rc.mem k (Fin.last _)
                  rw [rc.last_X, rc.last_Y] at m1
                  have v1 := m0.2 _ _ m1.1
                  have v2 := m1.2 _ _ m0.1
                  have hlt : k.castSucc < k.succ := Fin.castSucc_lt_succ
                  have hsubX : ch.X k.succ ⊆ ch.X k.castSucc := hXanti _ _ hlt.le
                  have hsubY : ch.Y k.castSucc ⊆ ch.Y k.succ := hYmono _ _ hlt.le
                  have eR : ∑ i ∈ ch.X k.castSucc, r i = ch.Rk k + ∑ i ∈ ch.X k.succ, r i := by
                    unfold ExtremeChain.Rk ExtremeChain.I
                    rw [Finset.sum_sdiff hsubX]
                  have eC : ∑ j ∈ ch.Y k.succ, c j = ch.Ck k + ∑ j ∈ ch.Y k.castSucc, c j := by
                    unfold ExtremeChain.Ck ExtremeChain.J
                    rw [Finset.sum_sdiff hsubY]
                  have hRpos : 0 < ch.Rk k := by
                    unfold ExtremeChain.Rk ExtremeChain.I
                    apply Finset.sum_pos (fun i _ => hr i)
                    rw [Finset.sdiff_nonempty]
                    intro h
                    exact (ch.X_anti hlt).ne (Finset.Subset.antisymm hsubX h)
                  have hCpos : 0 < ch.Ck k := by
                    unfold ExtremeChain.Ck ExtremeChain.J
                    apply Finset.sum_pos (fun j _ => hc j)
                    rw [Finset.sdiff_nonempty]
                    intro h
                    exact (ch.Y_mono hlt).ne (Finset.Subset.antisymm hsubY h)
                  have heq : (1 - rc.lam k) * ch.Rk k = rc.lam k * ch.Ck k := by
                    rw [eR, eC] at v1 v2
                    linarith only [v1, v2]
                  have hl := (rc.lam_crit k).1
                  have hlpos : 0 < rc.lam k := by
                    rcases hl.1.lt_or_eq with h | h
                    · exact h
                    · rw [← h, sub_zero, one_mul, zero_mul] at heq; exact absurd heq hRpos.ne'
                  exact ⟨hRpos, hCpos, heq, hlpos⟩
                have hratio_pos : ∀ k, 0 < ch.Ck k / ch.Rk k := fun k => div_pos (hlam k).2.1 (hlam k).1
                have hratio_anti : ∀ k k' : Fin ch.θ, k ≤ k' → ch.Ck k' / ch.Rk k' ≤ ch.Ck k / ch.Rk k := by
                  intro k k' hkk
                  obtain ⟨R1, C1, e1, l1⟩ := hlam k
                  obtain ⟨R2, C2, e2, l2⟩ := hlam k'
                  have hl : rc.lam k ≤ rc.lam k' := rc.lam_mono.monotone hkk
                  rw [div_le_div_iff₀ R2 R1]
                  have key : rc.lam k * rc.lam k' * (ch.Ck k * ch.Rk k' - ch.Ck k' * ch.Rk k) =
                      ch.Rk k * ch.Rk k' * (rc.lam k' - rc.lam k) := by
                    linear_combination (-(rc.lam k' * ch.Rk k')) * e1 + (rc.lam k * ch.Rk k) * e2
                  have h0 : 0 ≤ rc.lam k * rc.lam k' * (ch.Ck k * ch.Rk k' - ch.Ck k' * ch.Rk k) :=
                    key ▸ mul_nonneg (mul_pos R1 R2).le (sub_nonneg.mpr hl)
                  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (mul_pos l1 l2)).mp h0)
                -- discrete step lemma
                have hstep : ∀ (n : ℕ) (P : Fin (n+1) → Prop), P 0 → ¬ P (Fin.last n) →
                    ∃ k : Fin n, P k.castSucc ∧ ¬ P k.succ := by
                  intro n P h0 hl
                  by_contra hne
                  push Not at hne
                  have : ∀ m (hm : m < n + 1), P ⟨m, hm⟩ := by
                    intro m
                    induction m with
                    | zero => intro hm; exact h0
                    | succ m ih => intro hm; exact hne ⟨m, Nat.lt_of_succ_lt_succ hm⟩ (ih (Nat.lt_of_succ_lt hm))
                  exact hl (this n (Nat.lt_succ_self n))
                have hmemI : ∀ i k a, i ∈ rc.I k a ↔ i ∈ rc.Xr k a.castSucc ∧ i ∉ rc.Xr k a.succ := by
                  intro i k a; unfold RefinedChain.I; exact Finset.mem_sdiff
                have hmemJ : ∀ j k a, j ∈ rc.J k a ↔ j ∈ rc.Yr k a.succ ∧ j ∉ rc.Yr k a.castSucc := by
                  intro j k a; unfold RefinedChain.J; exact Finset.mem_sdiff
                have hrowblk : ∀ i, ∃ k a, i ∈ rc.I k a := by
                  intro i
                  obtain ⟨k, hk1, hk2⟩ := hstep ch.θ (fun m => i ∈ ch.X m)
                    (by show i ∈ ch.X 0; rw [hX0]; exact Finset.mem_univ i)
                    (by show i ∉ ch.X (Fin.last ch.θ); rw [hXl]; exact Finset.notMem_empty i)
                  obtain ⟨a, ha1, ha2⟩ := hstep (rc.α k) (fun b => i ∈ rc.Xr k b)
                    (by show i ∈ rc.Xr k 0; rw [rc.start_X]; exact hk1)
                    (by show i ∉ rc.Xr k (Fin.last (rc.α k)); rw [rc.last_X]; exact hk2)
                  exact ⟨k, a, (hmemI _ _ _).mpr ⟨ha1, ha2⟩⟩
                have hcolblk : ∀ j, ∃ k a, j ∈ rc.J k a := by
                  intro j
                  obtain ⟨k, hk1, hk2⟩ := hstep ch.θ (fun m => j ∉ ch.Y m)
                    (by show j ∉ ch.Y 0; rw [hY0]; exact Finset.notMem_empty j)
                    (by show ¬ j ∉ ch.Y (Fin.last ch.θ); rw [hYl]; exact not_not.mpr (Finset.mem_univ j))
                  obtain ⟨a, ha1, ha2⟩ := hstep (rc.α k) (fun b => j ∉ rc.Yr k b)
                    (by show j ∉ rc.Yr k 0; rw [rc.start_Y]; exact hk1)
                    (by show ¬ j ∉ rc.Yr k (Fin.last (rc.α k)); rw [rc.last_Y]; exact hk2)
                  exact ⟨k, a, (hmemJ _ _ _).mpr ⟨not_not.mp ha2, ha1⟩⟩
                have hN1 : ∀ i k0 a0 k (b : Fin (rc.α k + 1)), i ∈ rc.I k0 a0 → k < k0 → i ∈ rc.Xr k b := by
                  intro i k0 a0 k b hi hk
                  exact hXr_hi k b (hXanti _ _ (Fin.succ_le_castSucc_iff.mpr hk) (hXr_lo k0 _ ((hmemI _ _ _).mp hi).1))
                have hN1' : ∀ j k0 a0 k (b : Fin (rc.α k + 1)), j ∈ rc.J k0 a0 → k < k0 → j ∉ rc.Yr k b := by
                  intro j k0 a0 k b hj hk hb
                  exact ((hmemJ _ _ _).mp hj).2
                    (hYr_hi k0 _ (hYmono _ _ (Fin.succ_le_castSucc_iff.mpr hk) (hYr_lo k b hb)))
                have hIuniq : ∀ i k a k' a', i ∈ rc.I k a → i ∈ rc.I k' a' → k = k' ∧ (a : ℕ) = a' := by
                  intro i k a k' a' h1 h2
                  rcases lt_trichotomy k k' with h | rfl | h
                  · exact absurd (hN1 i k' a' k a.succ h2 h) ((hmemI _ _ _).mp h1).2
                  · refine ⟨rfl, ?_⟩
                    rcases lt_trichotomy (a : ℕ) a' with h | h | h
                    · exact absurd (hXr k _ _ (Fin.succ_le_castSucc_iff.mpr (Fin.lt_def.mpr h))
                        ((hmemI _ _ _).mp h2).1) ((hmemI _ _ _).mp h1).2
                    · exact h
                    · exact absurd (hXr k _ _ (Fin.succ_le_castSucc_iff.mpr (Fin.lt_def.mpr h))
                        ((hmemI _ _ _).mp h1).1) ((hmemI _ _ _).mp h2).2
                  · exact absurd (hN1 i k a k' a'.succ h1 h) ((hmemI _ _ _).mp h2).2
                have hJuniq : ∀ j k a k' a', j ∈ rc.J k a → j ∈ rc.J k' a' → k = k' ∧ (a : ℕ) = a' := by
                  intro j k a k' a' h1 h2
                  rcases lt_trichotomy k k' with h | rfl | h
                  · exact absurd ((hmemJ _ _ _).mp h1).1 (hN1' j k' a' k a.succ h2 h)
                  · refine ⟨rfl, ?_⟩
                    rcases lt_trichotomy (a : ℕ) a' with h | h | h
                    · exact absurd (hYr k _ _ (Fin.succ_le_castSucc_iff.mpr (Fin.lt_def.mpr h))
                        ((hmemJ _ _ _).mp h1).1) ((hmemJ _ _ _).mp h2).2
                    · exact h
                    · exact absurd (hYr k _ _ (Fin.succ_le_castSucc_iff.mpr (Fin.lt_def.mpr h))
                        ((hmemJ _ _ _).mp h2).1) ((hmemJ _ _ _).mp h1).2
                  · exact absurd ((hmemJ _ _ _).mp h2).1 (hN1' j k a k' a'.succ h1 h)
                choose kI aI hI using hrowblk
                choose kJ aJ hJ using hcolblk
                have hB' : ∀ (k : Fin ch.θ) (a : Fin (rc.α k)), ∃ (x : {i // i ∈ rc.I k a} → ℝ)
                    (y : {j // j ∈ rc.J k a} → ℝ), (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧
                    (∀ i j, B k a i j = A i j * x i * y j) ∧ (∀ i, ∑ j, B k a i j = r i / ch.Rk k) ∧
                    (∀ j, ∑ i, B k a i j = c j / ch.Ck k) := hB
                choose x y hx hy hBxy hBrow hBcol using hB'
                have hevalI : ∀ (s : Fin ch.θ → ℝ) i j, blockDiag rc s B i j =
                    if h : j ∈ rc.J (kI i) (aI i) then s (kI i) * B (kI i) (aI i) ⟨i, hI i⟩ ⟨j, h⟩ else 0 := by
                  intro s i j
                  unfold blockDiag
                  rw [Finset.sum_eq_single (kI i)]
                  · rw [Finset.sum_eq_single (aI i)]
                    · by_cases hj : j ∈ rc.J (kI i) (aI i)
                      · rw [dif_pos ⟨hI i, hj⟩, dif_pos hj]
                      · rw [dif_neg (fun h => hj h.2), dif_neg hj]
                    · intro a _ ha
                      rw [dif_neg]
                      rintro ⟨h1, _⟩
                      exact ha (Fin.ext (hIuniq _ _ _ _ _ h1 (hI i)).2)
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro k _ hk
                    apply Finset.sum_eq_zero
                    intro a _
                    rw [dif_neg]
                    rintro ⟨h1, _⟩
                    exact hk (hIuniq _ _ _ _ _ h1 (hI i)).1
                  · intro h; exact absurd (Finset.mem_univ _) h
                have hevalJ : ∀ (s : Fin ch.θ → ℝ) i j, blockDiag rc s B i j =
                    if h : i ∈ rc.I (kJ j) (aJ j) then s (kJ j) * B (kJ j) (aJ j) ⟨i, h⟩ ⟨j, hJ j⟩ else 0 := by
                  intro s i j
                  unfold blockDiag
                  rw [Finset.sum_eq_single (kJ j)]
                  · rw [Finset.sum_eq_single (aJ j)]
                    · by_cases hi : i ∈ rc.I (kJ j) (aJ j)
                      · rw [dif_pos ⟨hi, hJ j⟩, dif_pos hi]
                      · rw [dif_neg (fun h => hi h.1), dif_neg hi]
                    · intro a _ ha
                      rw [dif_neg]
                      rintro ⟨_, h1⟩
                      exact ha (Fin.ext (hJuniq _ _ _ _ _ h1 (hJ j)).2)
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro k _ hk
                    apply Finset.sum_eq_zero
                    intro a _
                    rw [dif_neg]
                    rintro ⟨_, h1⟩
                    exact hk (hJuniq _ _ _ _ _ h1 (hJ j)).1
                  · intro h; exact absurd (Finset.mem_univ _) h
                have hy_indep : ∀ j k a k' a' (h : j ∈ rc.J k a) (h' : j ∈ rc.J k' a'),
                    y k a ⟨j, h⟩ = y k' a' ⟨j, h'⟩ := by
                  intro j k a k' a' h h'
                  obtain ⟨hk, ha⟩ := hJuniq _ _ _ _ _ h h'
                  subst hk
                  obtain rfl : a = a' := Fin.ext ha
                  rfl
                have hsumdite : ∀ (k : Fin ch.θ) (a : Fin (rc.α k)) (f : {j // j ∈ rc.J k a} → ℝ),
                    ∑ j, (if h : j ∈ rc.J k a then f ⟨j, h⟩ else 0) = ∑ j', f j' := by
                  intro k a f
                  rw [← Finset.sum_attach_eq_sum_dite, Finset.univ_eq_attach]
                have hsumdite' : ∀ (k : Fin ch.θ) (a : Fin (rc.α k)) (f : {i // i ∈ rc.I k a} → ℝ),
                    ∑ i, (if h : i ∈ rc.I k a then f ⟨i, h⟩ else 0) = ∑ i', f i' := by
                  intro k a f
                  rw [← Finset.sum_attach_eq_sum_dite, Finset.univ_eq_attach]
                have hθ : 0 < ch.θ := Nat.lt_of_le_of_lt (Nat.zero_le _) (kI i0).isLt
                obtain ⟨N, hN⟩ : ∃ N : Fin ch.θ → ℕ,
                    ∀ k, N k = ∑ k' ∈ Finset.univ.filter (fun k' => k' < k), rc.α k' := ⟨_, fun _ => rfl⟩
                have hNstep : ∀ k k' : Fin ch.θ, k < k' → N k + rc.α k ≤ N k' := by
                  intro k k' hkk
                  rw [hN, hN, add_comm,
                    ← Finset.sum_insert (s := Finset.univ.filter (fun k' => k' < k)) (f := rc.α)
                      (fun h => lt_irrefl k (Finset.mem_filter.mp h).2)]
                  apply Finset.sum_le_sum_of_subset
                  intro z hz
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  rcases Finset.mem_insert.mp hz with rfl | h
                  · exact hkk
                  · exact (Finset.mem_filter.mp h).2.trans hkk
                have hN0 : N ⟨0, hθ⟩ = 0 := by
                  rw [hN]
                  apply Finset.sum_eq_zero
                  intro k hk
                  exact absurd (Fin.lt_def.mp (Finset.mem_filter.mp hk).2) (Nat.not_lt_zero _)
                obtain ⟨S, hS⟩ : ∃ S : ℕ → Finset (Fin ch.θ), ∀ n, S n = Finset.univ.filter (fun k => N k ≤ n) :=
                  ⟨_, fun _ => rfl⟩
                have hSne : ∀ n, (S n).Nonempty := fun n => ⟨⟨0, hθ⟩, by
                  rw [hS]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN0.trans_le (Nat.zero_le n)⟩⟩
                obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ, ∀ n, ρ n = (S n).inf' (hSne n) (fun k => ch.Ck k / ch.Rk k) :=
                  ⟨_, fun _ => rfl⟩
                have hρpos : ∀ n, 0 < ρ n := by
                  intro n; rw [hρ, Finset.lt_inf'_iff]; intro k _; exact hratio_pos k
                have hρanti : Antitone ρ := by
                  intro n m hnm
                  rw [hρ, hρ]
                  have hsub : S n ⊆ S m := by
                    rw [hS, hS]; intro k hk
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans hnm⟩
                  exact Finset.inf'_mono _ hsub _
                have hρval : ∀ (k : Fin ch.θ) (a : ℕ), a < rc.α k → ρ (N k + a) = ch.Ck k / ch.Rk k := by
                  intro k a ha
                  rw [hρ]
                  apply le_antisymm
                  · exact Finset.inf'_le _ (by
                      rw [hS]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩)
                  · apply Finset.le_inf'
                    intro k' hk'
                    rw [hS] at hk'
                    apply hratio_anti
                    by_contra hlt
                    exact absurd ((Finset.mem_filter.mp hk').2.trans_lt (Nat.add_lt_add_left ha _))
                      (not_lt.mpr (hNstep k k' (lt_of_not_ge hlt)))
                obtain ⟨bi, hbi⟩ : ∃ bi : ι → ℕ, ∀ i, bi i = N (kI i) + (aI i : ℕ) := ⟨_, fun _ => rfl⟩
                obtain ⟨bj, hbj⟩ : ∃ bj : κ → ℕ, ∀ j, bj j = N (kJ j) + (aJ j : ℕ) := ⟨_, fun _ => rfl⟩
                obtain ⟨u, hu⟩ : ∃ u : ι → ℝ, ∀ i, u i = ch.Rk (kI i) * x (kI i) (aI i) ⟨i, hI i⟩ :=
                  ⟨_, fun _ => rfl⟩
                obtain ⟨v, hv⟩ : ∃ v : κ → ℝ, ∀ j, v j = y (kJ j) (aJ j) ⟨j, hJ j⟩ := ⟨_, fun _ => rfl⟩
                have hρbi : ∀ i, ρ (bi i) = ch.Ck (kI i) / ch.Rk (kI i) := fun i => by
                  rw [hbi]; exact hρval _ _ (aI i).isLt
                have hρbj : ∀ j, ρ (bj j) = ch.Ck (kJ j) / ch.Rk (kJ j) := fun j => by
                  rw [hbj]; exact hρval _ _ (aJ j).isLt
                have htrJ : ∀ j k (a : Fin (rc.α k)) k' (a' : Fin (rc.α k')), k = k' → (a : ℕ) = a' → j ∈ rc.J k' a' →
                    j ∈ rc.J k a := by
                  intro j k a k' a' hk ha h
                  subst hk
                  obtain rfl : a = a' := Fin.ext ha
                  exact h
                have hsame : ∀ i j, bi i = bj j ↔ j ∈ rc.J (kI i) (aI i) := by
                  intro i j
                  rw [hbi, hbj]
                  constructor
                  · intro h
                    have hk : kI i = kJ j := by
                      rcases lt_trichotomy (kI i) (kJ j) with hl | hl | hl
                      · exact absurd h (ne_of_lt (lt_of_lt_of_le (Nat.add_lt_add_left (aI i).isLt _)
                          ((hNstep _ _ hl).trans (Nat.le_add_right _ _))))
                      · exact hl
                      · exact absurd h (ne_of_gt (lt_of_lt_of_le (Nat.add_lt_add_left (aJ j).isLt _)
                          ((hNstep _ _ hl).trans (Nat.le_add_right _ _))))
                    have hNe : N (kI i) = N (kJ j) := by rw [hk]
                    exact htrJ j _ _ _ _ hk (by rw [hNe] at h; exact Nat.add_left_cancel h) (hJ j)
                  · intro h
                    obtain ⟨hk, ha⟩ := hJuniq _ _ _ _ _ h (hJ j)
                    have hNe : N (kI i) = N (kJ j) := by rw [hk]
                    rw [hNe, ha]
                have htrI : ∀ i k (a : Fin (rc.α k)) k' (a' : Fin (rc.α k')), k = k' → (a : ℕ) < a' →
                    i ∈ rc.I k' a' → i ∈ rc.Xr k a.succ := by
                  intro i k a k' a' hk ha h
                  subst hk
                  exact hXr _ _ _ (Fin.succ_le_castSucc_iff.mpr (Fin.lt_def.mpr ha)) ((hmemI _ _ _).mp h).1
                refine ⟨bi, bj, ρ, u, v, hρpos, hρanti, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro i j hAij
                  by_contra hlt
                  push Not at hlt
                  rw [hbi, hbj] at hlt
                  have hjY : j ∈ rc.Yr (kJ j) (aJ j).succ := ((hmemJ _ _ _).mp (hJ j)).1
                  rcases lt_trichotomy (kJ j) (kI i) with hl | hl | hl
                  · exact hstab _ _ i (hN1 i _ _ _ _ (hI i) hl) j hjY hAij
                  · have hNe : N (kI i) = N (kJ j) := by rw [hl]
                    exact hstab _ _ i (htrI i _ _ _ _ hl
                      (by rw [hNe] at hlt; exact Nat.lt_of_add_lt_add_left hlt) (hI i)) j hjY hAij
                  · exact absurd hlt (not_lt.mpr ((Nat.add_lt_add_left (aI i).isLt _).le.trans
                      ((hNstep _ _ hl).trans (Nat.le_add_right _ _))))
                · intro i; rw [hu]; exact mul_pos (hlam _).1 (hx _ _ _)
                · intro j; rw [hv]; exact hy _ _ _
                · intro i j
                  rw [hevalI]
                  by_cases hj : j ∈ rc.J (kI i) (aI i)
                  · rw [dif_pos hj, if_pos ((hsame i j).mpr hj), hBxy, hu, hv,
                      hy_indep j (kJ j) (aJ j) (kI i) (aI i) (hJ j) hj]
                    ring
                  · rw [dif_neg hj, if_neg (fun h => hj ((hsame i j).mp h))]
                · intro i
                  rw [Finset.sum_congr rfl (fun j _ => hevalI ch.Rk i j)]
                  have := hsumdite (kI i) (aI i) (fun j' => ch.Rk (kI i) * B (kI i) (aI i) ⟨i, hI i⟩ j')
                  rw [this, ← Finset.mul_sum, hBrow, mul_div_assoc']
                  exact mul_div_cancel_left₀ _ (hlam (kI i)).1.ne'
                · intro j
                  rw [Finset.sum_congr rfl (fun i _ => hevalJ ch.Rk i j)]
                  have := hsumdite' (kJ j) (aJ j) (fun i' => ch.Rk (kJ j) * B (kJ j) (aJ j) i' ⟨j, hJ j⟩)
                  rw [this, ← Finset.mul_sum, hBcol, hρbj, div_div_eq_mul_div, mul_div_assoc', mul_comm]
                · intro i j
                  rw [hevalI, hevalI, hρbi]
                  by_cases hj : j ∈ rc.J (kI i) (aI i)
                  · rw [dif_pos hj, dif_pos hj, ← mul_assoc, div_mul_cancel₀ _ (hlam (kI i)).1.ne']
                  · rw [dif_neg hj, dif_neg hj, mul_zero]

              have hE := partA1
              have hcd := partA1cd (fun X Y t ht h1 h2 => (hE X Y).2 ⟨t, ht, h1, h2⟩)
              refine ⟨?_, fun ch rc => ⟨fun k a => ?_, fun B hB => ?_⟩⟩
              · obtain ⟨ch⟩ := partA2a hE
                exact ⟨ch, partA2b hE hcd.1 hcd.2 ch⟩
              · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := partB2 ch rc k a
                exact partB1 _ _ (fun i => r i / ch.Rk k) (fun j => c j / ch.Ck k) h1 h2
                  (fun i => div_pos (hr i) h3) (fun j => div_pos (hc j) h4) h5 h6 h7
              · obtain ⟨bi, bj, ρ, u, v, hρ, hρa, htri, hu, hv, hMs, hMr, hMc, hN⟩ := partG ch rc B hB
                obtain ⟨c1, c2, c3⟩ := partC1 bi bj ρ hρ hρa htri _ u v hu hv hMs hMr hMc
                obtain ⟨d1, d2⟩ := partC2 bi bj ρ hρ hρa htri _ u v hu hv hMs hMr hMc c1 c2 c3
                refine ⟨d1, ?_⟩
                have : blockDiag rc ch.Ck B = fun i j => ρ (bi i) * blockDiag rc ch.Rk B i j := by
                  ext i j; exact hN i j
                rw [this]; exact d2
