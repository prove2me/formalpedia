-- Prove2me | solution 1 for NonAbelianDMNRG.Recursion.eq_44
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T20:11:44.792347+00:00
-- url     : https://prove2.me/submissions/ede5d575-a75d-4ff3-96c2-aca2cab5f7c8

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_e6.hex_ab.Def_NonAbelianDMNRG_Recursion_Multiplets
open Matrix
open scoped Kronecker ComplexOrder

theorem eq21_orth {ι : Type} {n : Type} [Fintype n] [DecidableEq n] (d : ι → ℕ)
    (s : Finset ι) (C : (i : ι) → Matrix n (Fin (d i)) ℂ)
    (hiso : ∀ i ∈ s, (C i)ᴴ * C i = 1) (hcompl : ∑ i ∈ s, C i * (C i)ᴴ = 1)
    (a b : ι) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) : (C a)ᴴ * C b = 0 := by
  classical
  have hsum : ∑ i ∈ s, ((C i)ᴴ * C a)ᴴ * ((C i)ᴴ * C a) = 1 := by
    have : ∑ i ∈ s, ((C i)ᴴ * C a)ᴴ * ((C i)ᴴ * C a) =
        (C a)ᴴ * (∑ i ∈ s, C i * (C i)ᴴ) * C a := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [conjTranspose_mul, Matrix.mul_assoc]
    rw [this, hcompl, Matrix.mul_one, hiso a ha]
  rw [← Finset.add_sum_erase s _ ha, hiso a ha, conjTranspose_one, Matrix.mul_one,
    add_eq_left] at hsum
  have htr := congrArg Matrix.trace hsum
  rw [Matrix.trace_sum, Matrix.trace_zero] at htr
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    (posSemidef_conjTranspose_mul_self ((C i)ᴴ * C a)).trace_nonneg)).mp htr b hb'
  rw [trace_conjTranspose_mul_self_eq_zero_iff] at h0
  simpa [conjTranspose_mul] using congrArg conjTranspose h0

section eq21
open NonAbelianDMNRG.Recursion

set_option linter.unusedSectionVars false
variable {Lab : Type} (dim : Lab → ℕ) (couple : Lab → Lab → Finset Lab)
    (cg : (q Q Q' : Lab) → Matrix (Fin (dim q) × Fin (dim Q)) (Fin (dim Q')) ℂ)
    {K Λ : Type} [Fintype K] [DecidableEq K] [Fintype Λ] [DecidableEq Λ]
    (Qu : K → Lab) (ql : Λ → Lab)

theorem eq21_B_diag (u : K) (l : Λ) (a : Fin (dim (Qu u))) (k : Fin (dim (ql l)))
    (Q' : {Q' // Q' ∈ couple (ql l) (Qu u)}) (m : Fin (dim Q'.1)) :
    canonicalBasis dim couple cg Qu ql (⟨u, a⟩, ⟨l, k⟩) ⟨⟨(u, l), Q'⟩, m⟩ =
      cg (ql l) (Qu u) Q'.1 (k, a) m := by
  simp [canonicalBasis]

theorem eq21_B_ne (x : Multiplets dim Qu × Multiplets dim ql) (c : Can couple Qu ql)
    (m : Fin (dim c.2.1)) (h : ¬(x.1.1 = c.1.1 ∧ x.2.1 = c.1.2)) :
    canonicalBasis dim couple cg Qu ql x ⟨c, m⟩ = 0 := by
  simp only [canonicalBasis, of_apply]
  exact dif_neg h

theorem eq21_col (F : Multiplets dim Qu × Multiplets dim ql → ℂ) (c : Can couple Qu ql)
    (m : Fin (dim c.2.1)) :
    ∑ y, F y * canonicalBasis dim couple cg Qu ql y ⟨c, m⟩ =
      ∑ k : Fin (dim (ql c.1.2)), ∑ a : Fin (dim (Qu c.1.1)),
        F (⟨c.1.1, a⟩, ⟨c.1.2, k⟩) * cg (ql c.1.2) (Qu c.1.1) c.2.1 (k, a) m := by
  obtain ⟨⟨u0, l0⟩, Q0⟩ := c
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  refine (Fintype.sum_eq_single u0 fun u hu => ?_).trans ?_
  · exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun y _ => by
      rw [eq21_B_ne dim couple cg Qu ql _ _ _ (fun h => hu h.1), mul_zero]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_sigma]
  refine (Fintype.sum_eq_single l0 fun l hl => ?_).trans ?_
  · exact Finset.sum_eq_zero fun k _ => by
      rw [eq21_B_ne dim couple cg Qu ql _ _ _ (fun h => hl h.2), mul_zero]
  exact Finset.sum_congr rfl fun k _ => by rw [eq21_B_diag]

theorem eq21_row (F : Multiplets dim (canLabel couple Qu ql) → ℂ) (u : K) (a : Fin (dim (Qu u)))
    (l : Λ) (k : Fin (dim (ql l))) :
    ∑ z, canonicalBasis dim couple cg Qu ql (⟨u, a⟩, ⟨l, k⟩) z * F z =
      ∑ Q' : {Q' // Q' ∈ couple (ql l) (Qu u)}, ∑ m : Fin (dim Q'.1),
        cg (ql l) (Qu u) Q'.1 (k, a) m * F ⟨⟨(u, l), Q'⟩, m⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine (Fintype.sum_eq_single (u, l) fun p hp => ?_).trans ?_
  · exact Finset.sum_eq_zero fun Q' _ => Finset.sum_eq_zero fun m _ => by
      rw [eq21_B_ne dim couple cg Qu ql _ _ _ (fun h => hp (Prod.ext h.1.symm h.2.symm)),
        zero_mul]
  exact Finset.sum_congr rfl fun Q' _ => Finset.sum_congr rfl fun m _ => by rw [eq21_B_diag]

end eq21

open NonAbelianDMNRG.Recursion in
theorem eq21_main {G : Type} [Group G] {Lab : Type} [DecidableEq Lab] (dim : Lab → ℕ)
    (π : (Q : Lab) → G →* Matrix.unitaryGroup (Fin (dim Q)) ℂ)
    (couple : Lab → Lab → Finset Lab)
    (cg : (q Q Q' : Lab) → Matrix (Fin (dim q) × Fin (dim Q)) (Fin (dim Q')) ℂ)
    (hiso : ∀ q Q : Lab, ∀ Q' ∈ couple q Q, (cg q Q Q')ᴴ * cg q Q Q' = 1)
    (hint : ∀ q Q : Lab, ∀ Q' ∈ couple q Q, ∀ g : G,
      ((π q g : Matrix (Fin (dim q)) (Fin (dim q)) ℂ) ⊗ₖ
          (π Q g : Matrix (Fin (dim Q)) (Fin (dim Q)) ℂ)) * cg q Q Q' =
        cg q Q Q' * (π Q' g : Matrix (Fin (dim Q')) (Fin (dim Q')) ℂ))
    (hcompl : ∀ q Q : Lab, ∑ Q' ∈ couple q Q, cg q Q Q' * (cg q Q Q')ᴴ = 1)
    {K Λ : Type} [Fintype K] [DecidableEq K] [Fintype Λ] [DecidableEq Λ]
    (Qu : K → Lab) (ql : Λ → Lab) :
    (canonicalBasis dim couple cg Qu ql)ᴴ * canonicalBasis dim couple cg Qu ql = 1 ∧
    canonicalBasis dim couple cg Qu ql * (canonicalBasis dim couple cg Qu ql)ᴴ = 1 ∧
    ∀ g : G, newRep dim π Qu ql g * canonicalBasis dim couple cg Qu ql =
      canonicalBasis dim couple cg Qu ql * multipletRep dim π (canLabel couple Qu ql) g := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨c, m⟩ ⟨c', m'⟩
    simp only [mul_apply, conjTranspose_apply]
    rw [eq21_col dim couple cg Qu ql (fun y => star (canonicalBasis dim couple cg Qu ql y ⟨c, m⟩))]
    obtain ⟨⟨u0, l0⟩, Q0⟩ := c
    obtain ⟨⟨u1, l1⟩, Q1⟩ := c'
    by_cases h : u1 = u0 ∧ l1 = l0
    · obtain ⟨rfl, rfl⟩ := h
      simp only [eq21_B_diag]
      have key : ∀ (A B : Lab) (x : Fin (dim A)) (y : Fin (dim B)),
          (∑ k : Fin (dim (ql l1)), ∑ a : Fin (dim (Qu u1)),
            star (cg (ql l1) (Qu u1) A (k, a) x) * cg (ql l1) (Qu u1) B (k, a) y) =
          ((cg (ql l1) (Qu u1) A)ᴴ * cg (ql l1) (Qu u1) B) x y := by
        intro A B x y; simp [mul_apply, Fintype.sum_prod_type]
      rw [key]
      by_cases hQ : Q0 = Q1
      · subst hQ
        rw [hiso _ _ _ Q0.2]
        simp [one_apply]
      · rw [eq21_orth dim _ (cg (ql l1) (Qu u1)) (hiso _ _) (hcompl _ _) _ _ Q0.2 Q1.2
          (fun h => hQ (Subtype.ext h)), one_apply_ne]
        · rfl
        · intro e
          have := congrArg (fun z => z.1) e
          simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at this
          exact hQ this
    · rw [one_apply_ne]
      · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => ?_
        rw [eq21_B_ne dim couple cg Qu ql _ _ _ h, star_zero, zero_mul]
      · intro e
        have := congrArg (fun z => z.1.1) e
        simp only [Prod.mk.injEq] at this
        exact h ⟨this.1.symm, this.2.symm⟩
  · ext ⟨⟨u, a⟩, ⟨l, k⟩⟩ ⟨⟨u', a'⟩, ⟨l', k'⟩⟩
    simp only [mul_apply, conjTranspose_apply]
    rw [eq21_row dim couple cg Qu ql
      (fun z => star (canonicalBasis dim couple cg Qu ql (⟨u', a'⟩, ⟨l', k'⟩) z))]
    by_cases h : u' = u ∧ l' = l
    · obtain ⟨rfl, rfl⟩ := h
      simp only [eq21_B_diag]
      have hc := congrFun (congrFun (hcompl (ql l') (Qu u')) (k, a)) (k', a')
      rw [Matrix.sum_apply, ← Finset.sum_coe_sort] at hc
      simp only [mul_apply, conjTranspose_apply] at hc
      rw [hc]
      simp [one_apply, and_comm]
    · rw [one_apply_ne]
      · exact Finset.sum_eq_zero fun Q' _ => Finset.sum_eq_zero fun m _ => by
          rw [eq21_B_ne dim couple cg Qu ql _ _ _ h, star_zero, mul_zero]
      · intro e
        exact h ⟨(congrArg (fun z => z.1.1) e).symm, (congrArg (fun z => z.2.1) e).symm⟩
  · intro g
    ext ⟨⟨u, a⟩, ⟨l, k⟩⟩ ⟨c, m⟩
    simp only [mul_apply]
    rw [eq21_col dim couple cg Qu ql (fun y => newRep dim π Qu ql g (⟨u, a⟩, ⟨l, k⟩) y),
      eq21_row dim couple cg Qu ql
        (fun z => multipletRep dim π (canLabel couple Qu ql) g z ⟨c, m⟩)]
    obtain ⟨⟨u0, l0⟩, Q0⟩ := c
    by_cases h : u = u0 ∧ l = l0
    · obtain ⟨rfl, rfl⟩ := h
      rw [Fintype.sum_eq_single Q0]
      · have h2 := congrFun (congrFun (hint (ql l) (Qu u) Q0 Q0.2 g) (k, a)) m
        simp only [mul_apply, kroneckerMap_apply, Fintype.sum_prod_type] at h2
        simp only [newRep, multipletRep, kroneckerMap_apply, blockDiagonal'_apply_eq]
        rw [← h2]
        exact Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun a' _ => by ring
      · intro Q' hQ'
        refine Finset.sum_eq_zero fun m' _ => ?_
        simp only [multipletRep]
        rw [blockDiagonal'_apply_ne, mul_zero]
        intro e
        simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at e
        exact hQ' e
    · refine (Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun a' _ => ?_).trans
        (Finset.sum_eq_zero fun Q' _ => Finset.sum_eq_zero fun m' _ => ?_).symm
      · simp only [newRep, multipletRep, kroneckerMap_apply]
        by_cases hu : u = u0
        · rw [blockDiagonal'_apply_ne _ _ _ (fun e => h ⟨hu, e⟩), mul_zero, zero_mul]
        · rw [blockDiagonal'_apply_ne _ _ _ hu, zero_mul, zero_mul]
      · simp only [multipletRep]
        rw [blockDiagonal'_apply_ne, mul_zero]
        intro e
        have := congrArg (fun z => z.1) e
        simp only [Prod.mk.injEq] at this
        exact h this


theorem eq43_block {G : Type} [Group G] {Lab : Type} [DecidableEq Lab] (dim : Lab → ℕ)
    (π : (Q : Lab) → G →* Matrix.unitaryGroup (Fin (dim Q)) ℂ)
    (hirr : ∀ Q : Lab, Representation.IsIrreducible (NonAbelianDMNRG.Recursion.labelRep dim π Q))
    (hineq : ∀ Q Q' : Lab, Q ≠ Q' →
      IsEmpty (Representation.Equiv (NonAbelianDMNRG.Recursion.labelRep dim π Q)
        (NonAbelianDMNRG.Recursion.labelRep dim π Q')))
    (Q Q' : Lab) (B : Matrix (Fin (dim Q)) (Fin (dim Q')) ℂ)
    (hB : ∀ g : G, (π Q g : Matrix (Fin (dim Q)) (Fin (dim Q)) ℂ) * B =
      B * (π Q' g : Matrix (Fin (dim Q')) (Fin (dim Q')) ℂ)) :
    ∃ c : ℂ, ∀ (m : Fin (dim Q)) (m' : Fin (dim Q')),
      B m m' = if Q = Q' ∧ m.val = m'.val then c else 0 := by
  let f : Representation.IntertwiningMap (NonAbelianDMNRG.Recursion.labelRep dim π Q')
      (NonAbelianDMNRG.Recursion.labelRep dim π Q) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (Matrix.toLin' B) (fun g v => by
      change B *ᵥ ((π Q' g : Matrix (Fin (dim Q')) (Fin (dim Q')) ℂ) *ᵥ v) =
        (π Q g : Matrix (Fin (dim Q)) (Fin (dim Q)) ℂ) *ᵥ (B *ᵥ v)
      rw [mulVec_mulVec, mulVec_mulVec, hB])
  by_cases hQ : Q = Q'
  · subst hQ
    have := hirr Q
    obtain ⟨c, hc⟩ :=
      (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
        (ρ := NonAbelianDMNRG.Recursion.labelRep dim π Q)).2 f
    have hBc : B = c • 1 := by
      apply Matrix.toLin'.injective
      have := congrArg Representation.IntertwiningMap.toLinearMap hc
      rw [LinearEquiv.map_smul, Matrix.toLin'_one]
      rw [Representation.IntertwiningMap.algebraMap_apply,
        Representation.IntertwiningMap.toLinearMap_smul] at this
      exact this.symm
    refine ⟨c, fun m m' => ?_⟩
    rw [hBc]
    simp [one_apply, Fin.val_inj]
  · have := hirr Q
    have := hirr Q'
    have := hineq Q' Q (Ne.symm hQ)
    have hf : f = 0 := Subsingleton.elim _ _
    have hB0 : B = 0 := by
      apply Matrix.toLin'.injective
      have := congrArg Representation.IntertwiningMap.toLinearMap hf
      rw [map_zero]
      exact this
    exact ⟨0, fun m m' => by simp [hB0, hQ]⟩

theorem eq43_main {G : Type} [Group G] {Lab : Type} [DecidableEq Lab] (dim : Lab → ℕ)
    (π : (Q : Lab) → G →* Matrix.unitaryGroup (Fin (dim Q)) ℂ)
    (hirr : ∀ Q : Lab, Representation.IsIrreducible (NonAbelianDMNRG.Recursion.labelRep dim π Q))
    (hineq : ∀ Q Q' : Lab, Q ≠ Q' →
      IsEmpty (Representation.Equiv (NonAbelianDMNRG.Recursion.labelRep dim π Q)
        (NonAbelianDMNRG.Recursion.labelRep dim π Q')))
    {I : Type} [Fintype I] [DecidableEq I] (Qi : I → Lab)
    (X : Matrix (NonAbelianDMNRG.Recursion.Multiplets dim Qi)
      (NonAbelianDMNRG.Recursion.Multiplets dim Qi) ℂ)
    (hX : ∀ g : G, NonAbelianDMNRG.Recursion.multipletRep dim π Qi g * X *
      (NonAbelianDMNRG.Recursion.multipletRep dim π Qi g)ᴴ = X) :
    ∃ x : I → I → ℂ, ∀ (i j : I) (m : Fin (dim (Qi i))) (m' : Fin (dim (Qi j))),
      X ⟨i, m⟩ ⟨j, m'⟩ = if Qi i = Qi j ∧ m.val = m'.val then x i j else 0 := by
  have hu1 : ∀ n (U : Matrix.unitaryGroup (Fin n) ℂ),
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * U = 1 := fun _ U =>
    Unitary.star_mul_self_of_mem U.2
  have hcomm : ∀ g : G, NonAbelianDMNRG.Recursion.multipletRep dim π Qi g * X =
      X * NonAbelianDMNRG.Recursion.multipletRep dim π Qi g := by
    intro g
    have hV : (NonAbelianDMNRG.Recursion.multipletRep dim π Qi g)ᴴ *
        NonAbelianDMNRG.Recursion.multipletRep dim π Qi g = 1 := by
      simp only [NonAbelianDMNRG.Recursion.multipletRep, blockDiagonal'_conjTranspose,
        ← blockDiagonal'_mul, hu1]
      exact blockDiagonal'_one
    calc _ = NonAbelianDMNRG.Recursion.multipletRep dim π Qi g * X *
          ((NonAbelianDMNRG.Recursion.multipletRep dim π Qi g)ᴴ *
            NonAbelianDMNRG.Recursion.multipletRep dim π Qi g) := by rw [hV, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hX]
  have hblk : ∀ i j : I, ∃ c : ℂ, ∀ (m : Fin (dim (Qi i))) (m' : Fin (dim (Qi j))),
      X ⟨i, m⟩ ⟨j, m'⟩ = if Qi i = Qi j ∧ m.val = m'.val then c else 0 := by
    intro i j
    have hB : ∀ g : G, (π (Qi i) g : Matrix (Fin (dim (Qi i))) (Fin (dim (Qi i))) ℂ) *
        (Matrix.of fun m m' => X ⟨i, m⟩ ⟨j, m'⟩ : Matrix (Fin (dim (Qi i))) (Fin (dim (Qi j))) ℂ) =
        (Matrix.of fun m m' => X ⟨i, m⟩ ⟨j, m'⟩ : Matrix (Fin (dim (Qi i))) (Fin (dim (Qi j))) ℂ) *
          (π (Qi j) g : Matrix (Fin (dim (Qi j))) (Fin (dim (Qi j))) ℂ) := by
      intro g
      have hl : ∀ (A : (k : I) → Matrix (Fin (dim (Qi k))) (Fin (dim (Qi k))) ℂ)
          (Y : Matrix (NonAbelianDMNRG.Recursion.Multiplets dim Qi)
            (NonAbelianDMNRG.Recursion.Multiplets dim Qi) ℂ) (m : Fin (dim (Qi i)))
          (m' : Fin (dim (Qi j))),
          (blockDiagonal' A * Y) ⟨i, m⟩ ⟨j, m'⟩ = ∑ k, A i m k * Y ⟨i, k⟩ ⟨j, m'⟩ := by
        intro A Y m m'
        rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
        · simp [blockDiagonal'_apply]
        · intro b _ hb
          exact Finset.sum_eq_zero fun k _ => by simp [blockDiagonal'_apply, Ne.symm hb]
        · simp
      have hr : ∀ (A : (k : I) → Matrix (Fin (dim (Qi k))) (Fin (dim (Qi k))) ℂ)
          (Y : Matrix (NonAbelianDMNRG.Recursion.Multiplets dim Qi)
            (NonAbelianDMNRG.Recursion.Multiplets dim Qi) ℂ) (m : Fin (dim (Qi i)))
          (m' : Fin (dim (Qi j))),
          (Y * blockDiagonal' A) ⟨i, m⟩ ⟨j, m'⟩ = ∑ k, Y ⟨i, m⟩ ⟨j, k⟩ * A j k m' := by
        intro A Y m m'
        rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single j]
        · simp [blockDiagonal'_apply]
        · intro b _ hb
          exact Finset.sum_eq_zero fun k _ => by simp [blockDiagonal'_apply, hb]
        · simp
      ext m m'
      have := congrFun (congrFun (hcomm g) ⟨i, m⟩) ⟨j, m'⟩
      simp only [NonAbelianDMNRG.Recursion.multipletRep] at this
      rw [hl, hr] at this
      simpa only [mul_apply, of_apply] using this
    obtain ⟨c, hc⟩ := eq43_block dim π hirr hineq (Qi i) (Qi j) _ hB
    exact ⟨c, fun m m' => by simpa using hc m m'⟩
  choose x hx using hblk
  exact ⟨x, hx⟩

open NonAbelianDMNRG.Recursion in
theorem solution {G : Type} [Group G] {Lab : Type} [DecidableEq Lab] (dim : Lab → ℕ)
    (π : (Q : Lab) → G →* Matrix.unitaryGroup (Fin (dim Q)) ℂ)
    (hirr : ∀ Q : Lab, Representation.IsIrreducible (labelRep dim π Q))
    (hineq : ∀ Q Q' : Lab, Q ≠ Q' →
      IsEmpty (Representation.Equiv (labelRep dim π Q) (labelRep dim π Q')))
    (couple : Lab → Lab → Finset Lab)
    (cg : (q Q Q' : Lab) → Matrix (Fin (dim q) × Fin (dim Q)) (Fin (dim Q')) ℂ)
    (hiso : ∀ q Q : Lab, ∀ Q' ∈ couple q Q, (cg q Q Q')ᴴ * cg q Q Q' = 1)
    (hint : ∀ q Q : Lab, ∀ Q' ∈ couple q Q, ∀ g : G,
      ((π q g : Matrix (Fin (dim q)) (Fin (dim q)) ℂ) ⊗ₖ
          (π Q g : Matrix (Fin (dim Q)) (Fin (dim Q)) ℂ)) * cg q Q Q' =
        cg q Q Q' * (π Q' g : Matrix (Fin (dim Q')) (Fin (dim Q')) ℂ))
    (hcompl : ∀ q Q : Lab, ∑ Q' ∈ couple q Q, cg q Q Q' * (cg q Q Q')ᴴ = 1)
    {K Λ : Type} [Fintype K] [DecidableEq K] [Fintype Λ] [DecidableEq Λ]
    (Qu : K → Lab) (ql : Λ → Lab)
    (R : Matrix (Multiplets dim Qu × Multiplets dim ql) (Multiplets dim Qu × Multiplets dim ql) ℂ)
    (hR : ∀ g : G, newRep dim π Qu ql g * R * (newRep dim π Qu ql g)ᴴ = R) :
    ∃ r : Can couple Qu ql → Can couple Qu ql → ℂ,
      ∀ (i j : Can couple Qu ql) (m : Fin (dim (canLabel couple Qu ql i)))
        (m' : Fin (dim (canLabel couple Qu ql j))),
        ((canonicalBasis dim couple cg Qu ql)ᴴ * R * canonicalBasis dim couple cg Qu ql)
            ⟨i, m⟩ ⟨j, m'⟩ =
          if canLabel couple Qu ql i = canLabel couple Qu ql j ∧ m.val = m'.val then r i j
          else 0 := by
  obtain ⟨hWW, hWW', hUW⟩ := eq21_main dim π couple cg hiso hint hcompl Qu ql
  set W := canonicalBasis dim couple cg Qu ql
  refine eq43_main dim π hirr hineq (canLabel couple Qu ql) _ fun g => ?_
  set M := multipletRep dim π (canLabel couple Qu ql) g
  set U := newRep dim π Qu ql g
  have hM : M = Wᴴ * U * W := by
    rw [Matrix.mul_assoc, hUW g, ← Matrix.mul_assoc, hWW, Matrix.one_mul]
  have hMh : Mᴴ = Wᴴ * Uᴴ * W := by
    rw [hM, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [hMh, hM]
  calc Wᴴ * U * W * (Wᴴ * R * W) * (Wᴴ * Uᴴ * W)
      = Wᴴ * U * (W * Wᴴ) * R * (W * Wᴴ) * Uᴴ * W := by simp only [Matrix.mul_assoc]
    _ = Wᴴ * (U * R * Uᴴ) * W := by rw [hWW']; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = Wᴴ * R * W := by rw [hR g]
