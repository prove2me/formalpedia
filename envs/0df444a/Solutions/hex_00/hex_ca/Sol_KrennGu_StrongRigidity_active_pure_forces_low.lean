-- Prove2me | solution 1 for KrennGu.StrongRigidity.active_pure_forces_low
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-18T20:34:31.100542+00:00
-- url     : https://prove2.me/submissions/65d0ba82-5c0c-49a5-ade5-50354dc4625d

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_58.hex_ef.Def_KrennGu_EqSystem
import Definitions.hex_72.hex_ce.Def_KrennGu_StrongRigidity

set_option autoImplicit false

namespace KrennGu.StrongRigidity

section MatrixLemmas

variable {F : Type*} [Field F] {D : ℕ}
/-- Two actual-column identities and one pure column force a single
off-diagonal entry in the unlocked block and two nonzero rows in the other
locked column. This local algebra works over every field. -/
theorem pure_column_spike
    (M : Fin D → Fin D → F) (A B : Fin D → F)
    (c d : Fin D) (hcd : c ≠ d)
    (hc : ActualColumnIdentity M A c)
    (hd : ActualColumnIdentity M B d)
    (hA : ∀ j, j ≠ c → A j = 0)
    (hM : ∃ j k, M j k ≠ 0) :
    (∀ j k, (j ≠ c ∨ k ≠ d) → M j k = 0) ∧
    M c d ≠ 0 ∧ B c ≠ 0 ∧ B d ≠ 0 ∧
    (∀ j, j ≠ c → j ≠ d → B j = 0) := by
  obtain ⟨P, C, hP, _, q, heq⟩ := hc
  obtain ⟨P', C', hP', hC', q', heq'⟩ := hd
  have hrow : ∀ j, j ≠ c → ∀ k, M j k = 0 := by
    intro j hj k
    have h := heq j k
    simp only [hA j hj, zero_mul, add_zero, hj, false_and, if_false] at h
    exact (mul_eq_zero.mp h).resolve_right hP
  have hdd : B d * q' d = C' := by
    have h := heq' d d
    simpa [hrow d hcd.symm] using h
  have hBd : B d ≠ 0 := left_ne_zero_of_mul (hdd ▸ hC')
  have hqd : q' d ≠ 0 := right_ne_zero_of_mul (hdd ▸ hC')
  have hq0 : ∀ k, k ≠ d → q' k = 0 := by
    intro k hk
    have h := heq' d k
    simp only [hrow d hcd.symm k, zero_mul, zero_add, hk, and_false,
      if_false] at h
    exact (mul_eq_zero.mp h).resolve_left hBd
  have hcol : ∀ k, k ≠ d → M c k = 0 := by
    intro k hk
    have h := heq' c k
    simp only [hq0 k hk, mul_zero, add_zero, hcd, false_and, if_false] at h
    exact (mul_eq_zero.mp h).resolve_right hP'
  have hsupp : ∀ j k, (j ≠ c ∨ k ≠ d) → M j k = 0 := by
    intro j k hjk
    by_cases hj : j = c
    · subst j
      exact hcol k (hjk.resolve_left (fun h => h rfl))
    · exact hrow j hj k
  have hm : M c d ≠ 0 := by
    intro h0
    obtain ⟨j, k, hjk⟩ := hM
    by_cases hj : j = c
    · subst j
      by_cases hk : k = d
      · subst k; exact hjk h0
      · exact hjk (hcol k hk)
    · exact hjk (hrow j hj k)
  have hBc : B c ≠ 0 := by
    intro h0
    have h := heq' c d
    simp only [h0, zero_mul, add_zero, hcd, false_and, if_false] at h
    exact mul_ne_zero hm hP' h
  refine ⟨hsupp, hm, hBc, hBd, ?_⟩
  intro j hjc hjd
  have h := heq' j d
  simp only [hrow j hjc d, zero_mul, zero_add, hjd, false_and, if_false] at h
  exact (mul_eq_zero.mp h).resolve_right hqd

/-- A matrix supported in row `d` with a nonzero `(d,d)` entry cannot
have an actual-column identity with a distinct nonzero spike at `(c,c)`.
This is the opposite-endpoint obstruction. -/
theorem row_supported_no_other_spike
    (M : Fin D → Fin D → F) (A : Fin D → F)
    (c d : Fin D) (hcd : c ≠ d)
    (hrow : ∀ j k, j ≠ d → M j k = 0)
    (hdd : M d d ≠ 0) : ¬ ActualColumnIdentity M A c := by
  rintro ⟨P, C, hP, hC, q, heq⟩
  have hcc : A c * q c = C := by
    have h := heq c c
    simpa [hrow c c hcd] using h
  have hAc : A c ≠ 0 := left_ne_zero_of_mul (hcc ▸ hC)
  have hqd : q d = 0 := by
    have h := heq c d
    simp only [hrow c d hcd, zero_mul, zero_add, hcd.symm, and_false,
      if_false] at h
    exact (mul_eq_zero.mp h).resolve_left hAc
  have h := heq d d
  simp only [hqd, mul_zero, add_zero, hcd.symm, false_and, if_false] at h
  exact mul_ne_zero hdd hP h

end MatrixLemmas

variable {F : Type*} [Field F] {N : ℕ}
/-- The locked injection and its one unlocked complement exhaust all
neighbors. No support assumption is needed for this finite cardinality fact. -/
theorem LocalData.neighbor_cases (hN : 3 ≤ N)
    {W : WeightsN N (N - 2) F} {u : Fin N} (data : LocalData W u)
    (z : Fin N) (hzu : z ≠ u) :
    z = data.unlocked ∨ ∃ c, (data.locked c).1 = z := by
  classical
  by_contra h
  push Not at h
  obtain ⟨hzw, hnlock⟩ := h
  let lockedSet : Finset (Fin N) := Finset.univ.image (fun c => (data.locked c).1)
  have hcard : lockedSet.card = N - 2 := by
    rw [Finset.card_image_of_injective _
      (fun c d h => data.locked.injective (Subtype.ext h)), Finset.card_fin]
  have hsubset : lockedSet ⊆ ((Finset.univ.erase u).erase data.unlocked).erase z := by
    intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨hnlock c, data.locked_ne_unlocked c, (data.locked c).2⟩
  have hlt := Finset.card_le_card hsubset
  have hwm : data.unlocked ∈ (Finset.univ : Finset (Fin N)).erase u := by
    simp [data.unlocked_ne]
  have hzm : z ∈ ((Finset.univ : Finset (Fin N)).erase u).erase data.unlocked := by
    simp [hzw, hzu]
  rw [hcard, Finset.card_erase_of_mem hzm, Finset.card_erase_of_mem hwm,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin] at hlt
  omega
theorem LocalData.unlocked_nonzero_of_active
    {W : WeightsN N (N - 2) F} {u : Fin N} (data : LocalData W u)
    (c : Fin (N - 2)) (hc : c ∈ data.active) :
    ∃ j k, W (mkEdge u data.unlocked j k) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have he := data.zero_active h
  rw [he] at hc
  exact Finset.notMem_empty c hc

/-- At a two-active vertex, an inactive color row is isolated to its own
pure locked edge. This is the formal local input to matching uniqueness. -/
theorem LocalData.inactive_row_isolated (hN : 3 ≤ N)
    {W : WeightsN N (N - 2) F} {u : Fin N} (data : LocalData W u)
    (hcard : data.active.card = 2) (c : Fin (N - 2)) (hc : c ∉ data.active)
    (v : Fin N) (hvu : v ≠ u) (hvc : v ≠ (data.locked c).1)
    (k : Fin (N - 2)) : W (mkEdge u v c k) = 0 := by
  classical
  rcases data.neighbor_cases hN v hvu with rfl | ⟨d, hd⟩
  · exact data.unlocked_support hcard c k (Or.inl hc)
  · rw [← hd]
    by_cases hkd : k = d
    · subst k
      by_cases hda : d ∈ data.active
      · exact data.locked_support hcard d hda c hc
      · have hcd : c ≠ d := by
          intro h
          exact hvc (hd.symm.trans (congrArg (fun x => (data.locked x).1) h.symm))
        exact (data.inactive_pure d hda).1 c d (Or.inl hcd)
    · exact (data.locking d).1 c k hkd

/-- There cannot be two distinct active locked edges that are both pure.
The identity's dependence on the actual locked column is essential. -/
theorem LocalData.at_most_one_pure_active
    {W : WeightsN N (N - 2) F} {u : Fin N} (data : LocalData W u)
    (c d : Fin (N - 2)) (hc : c ∈ data.active) (hd : d ∈ data.active)
    (hpc : PureEdge W u (data.locked c).1 c)
    (hpd : PureEdge W u (data.locked d).1 d) : c = d := by
  by_contra hcd
  have h := pure_column_spike
    (fun j k => W (mkEdge u data.unlocked j k))
    (fun j => W (mkEdge u (data.locked c).1 j c))
    (fun j => W (mkEdge u (data.locked d).1 j d)) c d hcd
    (data.coefficient c hc) (data.coefficient d hd)
    (fun j hj => hpc.1 j c (Or.inl hj))
    (data.unlocked_nonzero_of_active c hc)
  exact h.2.2.1 (hpd.1 c d (Or.inl hcd))

/-- The unlocked edge of a two-active vertex cannot be pure in any color. -/
theorem LocalData.two_active_unlocked_not_pure
    {W : WeightsN N (N - 2) F} {u : Fin N} (data : LocalData W u)
    (hcard : data.active.card = 2) : ¬ ∃ e, PureEdge W u data.unlocked e := by
  classical
  rintro ⟨e, he⟩
  obtain ⟨d, hd, hde⟩ := Finset.exists_mem_ne (by omega : 1 < data.active.card) e
  exact row_supported_no_other_spike
    (fun j k => W (mkEdge u data.unlocked j k))
    (fun j => W (mkEdge u (data.locked d).1 j d)) d e hde
    (fun j k hj => he.1 j k (Or.inl hj)) he.2 (data.coefficient d hd)

end KrennGu.StrongRigidity

open KrennGu KrennGu.StrongRigidity in
theorem solution {F : Type*} [Field F] {N : ℕ} (hN : 3 ≤ N)
    (W : WeightsN N (N - 2) F) (data : ∀ u : Fin N, LocalData W u)
    (u : Fin N) (c d : Fin (N - 2)) (hcd : c ≠ d)
    (hc : c ∈ (data u).active) (hd : d ∈ (data u).active)
    (hpc : PureEdge W u ((data u).locked c).1 c) :
    let z := ((data u).locked d).1
    (data z).active.card ≤ 1 ∧ (data z).unlocked = u ∧
    (∀ j k, (j ≠ c ∨ k ≠ d) → W (mkEdge u (data u).unlocked j k) = 0) ∧
    W (mkEdge u (data u).unlocked c d) ≠ 0 ∧
    W (mkEdge u z c d) ≠ 0 ∧ W (mkEdge u z d d) ≠ 0 ∧
    ¬ ∃ e, PureEdge W u z e := by
  classical
  let du := data u
  let z := (du.locked d).1
  let dz := data z
  have hz : z ≠ u := (du.locked d).2
  have hswap : ∀ j k, W (mkEdge z u j k) = W (mkEdge u z k j) := by
    intro j k
    rw [mkEdge_symm z u j k hz]
  have hlocal := pure_column_spike
    (fun j k => W (mkEdge u du.unlocked j k))
    (fun j => W (mkEdge u (du.locked c).1 j c))
    (fun j => W (mkEdge u z j d)) c d hcd
    (du.coefficient c hc) (du.coefficient d hd)
    (fun j hj => hpc.1 j c (Or.inl hj))
    (du.unlocked_nonzero_of_active c hc)
  obtain ⟨hsupp, hm, hBc, hBd, _⟩ := hlocal
  have hdc : W (mkEdge z u d c) ≠ 0 := by rwa [hswap]
  have hdd : W (mkEdge z u d d) ≠ 0 := by rwa [hswap]
  have hwz : dz.unlocked = u := by
    rcases dz.neighbor_cases hN u hz.symm with h | ⟨e, he⟩
    · exact h.symm
    · have hce : c = e := by
        by_contra hne
        have h0 := (dz.locking e).1 d c hne
        rw [he] at h0
        exact hdc h0
      have hde : d = e := by
        by_contra hne
        have h0 := (dz.locking e).1 d d hne
        rw [he] at h0
        exact hdd h0
      exact False.elim (hcd (hce.trans hde.symm))
  have hlow : dz.active.card ≤ 1 := by
    by_contra hnot
    have hle := dz.card_le
    have htwo : dz.active.card = 2 := by omega
    have hcz : c ∈ dz.active := by
      by_contra hne
      have h0 := dz.unlocked_support htwo d c (Or.inr hne)
      rw [hwz] at h0
      exact hdc h0
    have hrow : ∀ j k, j ≠ d → W (mkEdge z dz.unlocked j k) = 0 := by
      intro j k hj
      rw [hwz, hswap]
      exact (du.locking d).1 k j hj
    have hdd' : W (mkEdge z dz.unlocked d d) ≠ 0 := by rwa [hwz]
    exact row_supported_no_other_spike
      (fun j k => W (mkEdge z dz.unlocked j k))
      (fun j => W (mkEdge z (dz.locked c).1 j c)) c d hcd hrow hdd'
      (dz.coefficient c hcz)
  have hnonpure : ¬ ∃ e, PureEdge W u z e := by
    rintro ⟨e, he⟩
    have hce : c = e := by
      by_contra hne
      exact hBc (he.1 c d (Or.inl hne))
    have hde : d = e := by
      by_contra hne
      exact hBc (he.1 c d (Or.inr hne))
    exact hcd (hce.trans hde.symm)
  exact ⟨hlow, hwz, hsupp, hm, hBc, hBd, hnonpure⟩
