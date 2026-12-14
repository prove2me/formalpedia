-- Prove2me | solution 1 for AHU.ArithLB.lemma_12_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T00:23:02.459288+00:00
-- url     : https://prove2.me/submissions/be4d0133-43a8-4f21-803a-41b383d5a0b0

import Mathlib
import Definitions.hex_3d.hex_98.Def_AHU_ArithLB_LinIndepModConst

open MvPolynomial AHU.ArithLB

private lemma isConstVec_sub_smul {τ F : Type*} [CommRing F] {m : ℕ}
    {w₁ w₂ : Fin m → MvPolynomial τ F} (h₁ : IsConstVec w₁) (h₂ : IsConstVec w₂) (α β : F) :
    IsConstVec (fun j => C α * w₁ j - C β * w₂ j) := by
  intro j
  rcases h₁ j with ⟨c₁, hc₁⟩
  rcases h₂ j with ⟨c₂, hc₂⟩
  refine ⟨α * c₁ - β * c₂, ?_⟩
  simp [hc₁, hc₂, map_sub, map_mul]

private lemma sum_coe_eq_sum_erase_add {α M : Type*} [AddCommMonoid M] [DecidableEq α]
    (S : Finset α) (a : α) (ha : a ∈ S) (f : S → M) :
    ∑ i : S, f i = f ⟨a, ha⟩ +
      ∑ t : (S.erase a : Finset α), f ⟨t.1, Finset.mem_of_mem_erase t.2⟩ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨a, ha⟩ : S))]
  congr 1
  refine Finset.sum_bij
    (fun (i : S) (hi : i ∈ Finset.univ.erase ⟨a, ha⟩) =>
      (⟨i.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext h), i.2⟩⟩ :
        (S.erase a : Finset α)))
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x _ y _ hxy
    exact Subtype.ext (Subtype.mk.inj hxy)
  · intro t _
    refine ⟨⟨t.1, Finset.mem_of_mem_erase t.2⟩,
      Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp t.2).1 (congrArg Subtype.val h),
        Finset.mem_univ _⟩, rfl⟩
  · intro _ _; rfl

private lemma linIndepModConst_subset {τ F : Type*} [CommRing F] {m k : ℕ}
    (v : Fin k → Fin m → MvPolynomial τ F) {S T : Finset (Fin k)} (hTS : T ⊆ S)
    (hS : LinIndepModConst (fun i : S => v i)) :
    LinIndepModConst (fun i : T => v i) := by
  classical
  intro u hu
  let u' : S → F := fun i => if h : i.1 ∈ T then u ⟨i.1, h⟩ else 0
  have hsum : ∀ j, ∑ i : S, C (u' i) * v i.1 j = ∑ i : T, C (u i) * v i.1 j := by
    intro j
    rw [Finset.univ_eq_attach, Finset.univ_eq_attach]
    have h1 : ∑ x ∈ S.attach, C (u' x) * v x.1 j =
        ∑ x ∈ S, (if h : x ∈ T then C (u ⟨x, h⟩) * v x j else 0) := by
      rw [← Finset.sum_attach S (fun x => if h : x ∈ T then C (u ⟨x, h⟩) * v x j else 0)]
      refine Finset.sum_congr rfl ?_
      intro x _
      dsimp only [u']
      split_ifs <;> simp
    rw [h1]
    have h2 : ∑ x ∈ S, (if h : x ∈ T then C (u ⟨x, h⟩) * v x j else 0) =
        ∑ x ∈ T, (if h : x ∈ T then C (u ⟨x, h⟩) * v x j else 0) := by
      symm
      refine Finset.sum_subset hTS ?_
      intro x _ hx
      simp [hx]
    rw [h2, ← Finset.sum_attach T]
    refine Finset.sum_congr rfl ?_
    intro x _
    simp [x.2]
  have hu' : IsConstVec (fun j => ∑ i : S, C (u' i) * v i.1 j) := by
    intro j
    dsimp only
    rw [hsum j]
    exact hu j
  have hzero := hS u' hu'
  intro t
  have hmem : t.1 ∈ S := hTS t.2
  have := hzero ⟨t.1, hmem⟩
  simpa [u', t.2] using this

theorem solution {F : Type*} [Field F] {n m k q : ℕ} (hk : 0 < k)
    (v : Fin k → Fin m → MvPolynomial (Fin n) F)
    (hq : ∃ S : Finset (Fin k), S.card = q ∧ LinIndepModConst (fun i : S => v i))
    (b : Fin k → F) :
    ∃ T : Finset (Fin k), (⟨0, hk⟩ : Fin k) ∉ T ∧ T.card = q - 1 ∧
      LinIndepModConst (fun i : T => fun j => v i j + C (b i) * v ⟨0, hk⟩ j) := by
  classical
  let z : Fin k := ⟨0, hk⟩
  let w : Fin k → Fin m → MvPolynomial (Fin n) F := fun i j => v i j + C (b i) * v z j
  rcases hq with ⟨S, hScard, hSind⟩
  cases q with
  | zero =>
    refine ⟨∅, by simp, by simp, ?_⟩
    intro u _ i
    exact (Finset.notMem_empty i.1 i.2).elim
  | succ q' =>
    by_cases hz : z ∈ S
    · refine ⟨S.erase z, Finset.notMem_erase z S, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hz, hScard]
      · intro u hu
        let T := S.erase z
        let u' : S → F := fun i =>
          if h : i.1 = z then ∑ t : T, u t * b t.1
          else u ⟨i.1, Finset.mem_erase.mpr ⟨h, i.2⟩⟩
        have hsum : ∀ j, ∑ i : S, C (u' i) * v i.1 j = ∑ t : T, C (u t) * w t.1 j := by
          intro j
          rw [sum_coe_eq_sum_erase_add S z hz (fun i => C (u' i) * v i.1 j)]
          have hterm1 : C (u' ⟨z, hz⟩) * v z j = ∑ t : T, C (u t) * (C (b t.1) * v z j) := by
            have hu'z : u' ⟨z, hz⟩ = ∑ t : T, u t * b t.1 := by simp [u']
            rw [hu'z, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro t _
            rw [map_mul, mul_assoc]
          have hterm2 : ∑ t : T, C (u' ⟨t.1, Finset.mem_of_mem_erase t.2⟩) * v t.1 j =
              ∑ t : T, C (u t) * v t.1 j := by
            refine Finset.sum_congr rfl ?_
            intro t _
            have hne : t.1 ≠ z := (Finset.mem_erase.mp t.2).1
            simp only [u', dif_neg hne]
            rfl
          rw [hterm1, hterm2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro t _
          dsimp only [w]
          ring
        have hu' : IsConstVec (fun j => ∑ i : S, C (u' i) * v i.1 j) := by
          intro j
          dsimp only
          rw [hsum j]
          exact hu j
        have hzero := hSind u' hu'
        intro t
        have htne : t.1 ≠ z := (Finset.mem_erase.mp t.2).1
        have htmem : t.1 ∈ S := Finset.mem_of_mem_erase t.2
        have := hzero ⟨t.1, htmem⟩
        simpa [u', htne] using this
    · by_cases hwind : LinIndepModConst (fun i : S => w i)
      · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        rcases hne with ⟨i0, hi0⟩
        refine ⟨S.erase i0, fun h => hz (Finset.mem_of_mem_erase h), ?_, ?_⟩
        · rw [Finset.card_erase_of_mem hi0, hScard]
        · exact linIndepModConst_subset w (Finset.erase_subset i0 S) hwind
      · unfold LinIndepModConst at hwind
        push Not at hwind
        rcases hwind with ⟨u, hu_const, i0, hi0⟩
        let α : F := ∑ i : S, u i * b i.1
        have hα : α ≠ 0 := by
          intro hα0
          have hvconst : IsConstVec (fun j => ∑ i : S, C (u i) * v i.1 j) := by
            intro j
            dsimp only
            have heq : ∑ i : S, C (u i) * w i.1 j = ∑ i : S, C (u i) * v i.1 j := by
              have hexp : ∑ i : S, C (u i) * w i.1 j =
                  (∑ i : S, C (u i) * v i.1 j) + C α * v z j := by
                have h1 : C α * v z j = ∑ i : S, C (u i) * (C (b i.1) * v z j) := by
                  simp only [α, map_sum, Finset.sum_mul, map_mul, mul_assoc]
                rw [h1, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl ?_
                intro i _
                dsimp only [w]
                ring
              rw [hexp, hα0, map_zero, zero_mul, add_zero]
            rw [← heq]
            exact hu_const j
          exact hi0 (hSind u hvconst i0)
        refine ⟨S.erase i0.1, fun h => hz (Finset.mem_of_mem_erase h), ?_, ?_⟩
        · rw [Finset.card_erase_of_mem i0.2, hScard]
        · let T := S.erase i0.1
          intro c hc_const
          let c' : S → F := fun i =>
            if h : i.1 = i0.1 then 0 else c ⟨i.1, Finset.mem_erase.mpr ⟨h, i.2⟩⟩
          have hc'_sum : ∀ j, ∑ i : S, C (c' i) * w i.1 j = ∑ t : T, C (c t) * w t.1 j := by
            intro j
            rw [sum_coe_eq_sum_erase_add S i0.1 i0.2 (fun i => C (c' i) * w i.1 j)]
            have h0 : C (c' ⟨i0.1, i0.2⟩) * w i0.1 j = 0 := by simp [c']
            rw [h0, zero_add]
            refine Finset.sum_congr rfl ?_
            intro t _
            have hne : t.1 ≠ i0.1 := (Finset.mem_erase.mp t.2).1
            simp only [c', dif_neg hne]
          let β : F := ∑ i : S, c' i * b i.1
          let d : S → F := fun i => α * c' i - β * u i
          have hdb : ∑ i : S, d i * b i.1 = 0 := by
            have : ∑ i : S, d i * b i.1 =
                α * (∑ i : S, c' i * b i.1) - β * (∑ i : S, u i * b i.1) := by
              simp only [d, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
            rw [this]
            change α * β - β * α = 0
            ring
          have hd_const : IsConstVec (fun j => ∑ i : S, C (d i) * v i.1 j) := by
            have hc'_const : IsConstVec (fun j => ∑ i : S, C (c' i) * w i.1 j) := by
              intro j
              dsimp only
              rw [hc'_sum j]
              exact hc_const j
            have hcomb := isConstVec_sub_smul hc'_const hu_const α β
            intro j
            dsimp only
            have heq : ∑ i : S, C (d i) * v i.1 j =
                C α * (∑ i : S, C (c' i) * w i.1 j) - C β * (∑ i : S, C (u i) * w i.1 j) := by
              have h1 : ∑ i : S, C (d i) * w i.1 j =
                  C α * (∑ i : S, C (c' i) * w i.1 j) - C β * (∑ i : S, C (u i) * w i.1 j) := by
                simp only [d, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc,
                  ← Finset.mul_sum]
              have h2 : ∑ i : S, C (d i) * w i.1 j =
                  (∑ i : S, C (d i) * v i.1 j) + C (∑ i : S, d i * b i.1) * v z j := by
                have h3 : C (∑ i : S, d i * b i.1) * v z j =
                    ∑ i : S, C (d i) * (C (b i.1) * v z j) := by
                  simp only [map_sum, Finset.sum_mul, map_mul, mul_assoc]
                rw [h3, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl ?_
                intro i _
                dsimp only [w]
                ring
              rw [hdb, map_zero, zero_mul, add_zero] at h2
              rw [← h2, h1]
            rw [heq]
            exact hcomb j
          have hd0 := hSind d hd_const
          have hβ : β = 0 := by
            have h1 := hd0 i0
            dsimp only [d, c'] at h1
            rw [dif_pos rfl] at h1
            simp only [mul_zero, zero_sub, neg_eq_zero] at h1
            exact (mul_eq_zero.mp h1).resolve_right hi0
          intro t
          have htne : t.1 ≠ i0.1 := (Finset.mem_erase.mp t.2).1
          have htmem : t.1 ∈ S := Finset.mem_of_mem_erase t.2
          have h1 := hd0 ⟨t.1, htmem⟩
          dsimp only [d, c'] at h1
          rw [dif_neg htne] at h1
          simp only [hβ, zero_mul, sub_zero] at h1
          exact (mul_eq_zero.mp h1).resolve_left hα
