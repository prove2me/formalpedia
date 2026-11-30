-- Prove2me | solution 1 for LinMatroidSecretary.Online.alg1_accept
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:58:30.727909+00:00
-- url     : https://prove2.me/submissions/94e58df5-2a1a-42cf-9314-e992936a4eef

import Mathlib
import Definitions.hex_4c.hex_88.Def_LinMatroidSecretary_Online_Algorithm

open LinMatroidSecretary.Online Finset

namespace ACCAux

theorem tbl_cast {F : Type*} [Field F] {d : ℕ} (k c c' : ℕ) (h : c = c')
    (l : Fin c → Fin d → F) (l' : Fin c' → Fin d → F) (hl : ∀ j, l j = l' (Fin.cast h j))
    (j : Fin c) (W : Submodule F (Fin d → F)) :
    (tbl k c l).p j W = (tbl k c' l').p (Fin.cast h j) W := by
  subst h
  have : l = l' := funext fun j => by simpa using hl j
  subst this
  simp

end ACCAux

open ACCAux in
theorem solution {F : Type*} [Field F] {d n : ℕ} {R : Type*} [Fintype R] [LinearOrder R]
    (k : ℕ) (v : R → Fin d → F) (σ : Fin n ≃ R) (b : Fin n → Bool) (t : Fin n) :
    acceptProb (alg1 (n := n) k) v σ b t =
      if (t : ℕ) + 1 ≤ k then 0
      else pSet v k (prefixSet σ ((t : ℕ) + 1)) (σ t)
        (Submodule.span F (v '' (prefixAlg σ b t : Set R))) := by
  classical
  simp only [acceptProb, alg1]
  by_cases hk : (t : ℕ) + 1 ≤ k
  · simp [hk]
  rw [if_neg hk, if_neg hk]
  set X := prefixSet σ ((t : ℕ) + 1) with hXdef
  -- τ : the observed elements
  set τ : Fin ((t : ℕ) + 1) → R := fun j => σ ⟨j.val, by omega⟩ with hτ
  have hτinj : Function.Injective τ := by
    intro a a' h
    have := σ.injective h
    ext; simpa using congrArg Fin.val this
  have hXτ : X = univ.image τ := by
    ext y
    simp only [hXdef, prefixSet, mem_image, mem_filter, mem_univ, true_and, hτ]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s.val, hs⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨j.val, by omega⟩, j.isLt, rfl⟩
  have hX : X.card = (t : ℕ) + 1 := by
    rw [hXτ, card_image_of_injective _ hτinj, card_univ, Fintype.card_fin]
  have hmemτ : ∀ j, τ j ∈ X := fun j => by rw [hXτ]; exact mem_image_of_mem _ (mem_univ _)
  have hsurj : ∀ y, y ∈ X → ∃ j, τ j = y := by
    intro y hy; rw [hXτ] at hy; simpa using hy
  have hσt : σ t = τ (Fin.last _) := by simp [hτ]
  have hσtX : σ t ∈ X := hσt ▸ hmemτ _
  rw [pSet, dif_pos hσtX]
  set e := X.orderIsoOfFin rfl with he
  -- rank of τ j
  have hrank : ∀ j : Fin ((t : ℕ) + 1),
      (univ.filter fun j' : Fin ((t : ℕ) + 1) => obsCmp σ t j' j = true).card
        = (e.symm ⟨τ j, hmemτ j⟩ : ℕ) := by
    intro j
    have h1 : (univ.filter fun j' : Fin ((t : ℕ) + 1) => obsCmp σ t j' j = true)
        = univ.filter fun j' => τ j' < τ j := by
      ext j'; simp [obsCmp, hτ]
    rw [h1]
    have h2 : (univ.filter fun j' : Fin ((t : ℕ) + 1) => τ j' < τ j).card
        = (X.filter fun x => x < τ j).card := by
      rw [hXτ, filter_image, card_image_of_injective _ hτinj]
    rw [h2]
    have h3 : (X.filter fun x => x < τ j).card
        = ((univ : Finset (Fin X.card)).filter fun i => i < e.symm ⟨τ j, hmemτ j⟩).card := by
      symm
      refine card_bij (fun i _ => (e i : R)) ?_ ?_ ?_
      · intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        refine mem_filter.2 ⟨(e i).2, ?_⟩
        have := e.lt_iff_lt.2 hi
        rw [OrderIso.apply_symm_apply] at this
        exact this
      · intro i _ i' _ h
        exact e.injective (Subtype.ext h)
      · intro x hx
        rw [mem_filter] at hx
        refine ⟨e.symm ⟨x, hx.1⟩, ?_, by simp⟩
        simp only [mem_filter, mem_univ, true_and]
        exact e.symm.lt_iff_lt.2 (by simpa using hx.2)
    rw [h3]
    have h4 : ((univ : Finset (Fin X.card)).filter fun i => i < e.symm ⟨τ j, hmemτ j⟩)
        = Finset.Iio (e.symm ⟨τ j, hmemτ j⟩) := by ext; simp
    rw [h4, Fin.card_Iio]
  have hrk : ∀ j : Fin ((t : ℕ) + 1),
      Fin.cast hX.symm (rankObs (obsCmp σ t) j) = e.symm ⟨τ j, hmemτ j⟩ := by
    intro j
    apply Fin.ext
    simp only [rankObs, Fin.val_cast]
    rw [hrank j]
    apply Nat.mod_eq_of_lt
    have := (e.symm ⟨τ j, hmemτ j⟩).isLt
    omega
  have hsorted : ∀ r : Fin ((t : ℕ) + 1),
      sortedObs (obsVecs v σ t) (obsCmp σ t) r = sortedVecs v X (Fin.cast hX.symm r) := by
    intro r
    have hex : ∃ j, rankObs (obsCmp σ t) j = r := by
      obtain ⟨j, hj⟩ := hsurj _ (e (Fin.cast hX.symm r)).2
      refine ⟨j, ?_⟩
      have := hrk j
      have h5 : e.symm ⟨τ j, hmemτ j⟩ = Fin.cast hX.symm r := by
        rw [e.symm_apply_eq]; exact Subtype.ext hj
      rw [h5] at this
      exact (Fin.cast_injective hX.symm) this
    simp only [sortedObs, dif_pos hex, sortedVecs]
    have hspec := Classical.choose_spec hex
    set j0 := Classical.choose hex
    have h6 := hrk j0
    rw [hspec, eq_comm, e.symm_apply_eq] at h6
    rw [← Finset.coe_orderIsoOfFin_apply, ← he, ← h6]
    rfl
  have hspan : Submodule.span F (Set.range fun j : {j : Fin (t : ℕ) // pastDec b t j = true} =>
        obsVecs v σ t j.1.castSucc) = Submodule.span F (v '' (prefixAlg σ b t : Set R)) := by
    congr 1
    ext y
    simp only [Set.mem_range, Set.mem_image, prefixAlg, coe_image, coe_filter, mem_univ,
      true_and, Subtype.exists, pastDec, obsVecs]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨σ ⟨j.val, by omega⟩, ⟨⟨j.val, by omega⟩, ⟨j.isLt, hj⟩, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨s, ⟨hs, hb⟩, rfl⟩, rfl⟩
      exact ⟨⟨s.val, hs⟩, by simpa using hb, by simp⟩
  rw [hspan, tblSet, tbl_cast k _ _ hX.symm _ (sortedVecs v X) hsorted, hrk (Fin.last _)]
  congr 2
