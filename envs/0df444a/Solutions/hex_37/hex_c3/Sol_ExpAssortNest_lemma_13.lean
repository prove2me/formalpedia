-- Prove2me | solution 1 for ExpAssortNest.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:12:27.796899+00:00
-- url     : https://prove2.me/submissions/a4cf6af0-5e55-4440-a985-bb58b4b7f2d9

import Definitions.hex_64.hex_b3.Def_ExpAssortNest_Design
open ExpAssortNest Finset

theorem solution {n L b : ℕ} (σ : Fin n → Fin L → Fin b) (hσ : IsEncoding σ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (N N' : Finset (Fin n))
    (hN : N ∈ P.parts) (hN' : N' ∈ P.parts) (hne : N ≠ N')
    (h2 : 2 ≤ N.card) (h2' : 2 ≤ N'.card) :
    ∃ S ∈ design σ, ∃ S' ∈ design σ, S ≠ Finset.univ ∧ S' ≠ Finset.univ ∧
      (N ∩ S).Nonempty ∧ (N ∩ S').Nonempty ∧ (N' ∩ S).Nonempty ∧ (N' ∩ S').Nonempty ∧
      (N ∩ S ⊂ N ∨ N ∩ S' ⊂ N) ∧ (N' ∩ S ⊂ N' ∨ N' ∩ S' ⊂ N') ∧
      (N ∩ S, N' ∩ S) ≠ (N ∩ S', N' ∩ S') ∧ (N ∩ S', N' ∩ S') ≠ (N, N') := by
  classical
  have splitNest (A : Finset (Fin n)) (hc : 2 ≤ A.card) (keep : Fin n) :
      ∃ S ∈ design σ, keep ∈ S ∧ (A ∩ S).Nonempty ∧ ∃ x ∈ A, x ∉ S := by
    obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp hc
    have diff : ∃ l, σ u l ≠ σ v l := by
      by_contra! h
      exact ne (hσ.2.2 (funext h))
    obtain ⟨l,hl⟩ := diff
    have offer (x y : Fin n) (hx : x ∈ A) (hy : y ∈ A)
        (h : σ keep l ≠ σ x l) (h' : σ y l ≠ σ x l) :
        ∃ S ∈ design σ, keep ∈ S ∧ (A ∩ S).Nonempty ∧ ∃ z ∈ A, z ∉ S := by
      refine ⟨assort σ l (σ x l),mem_image_of_mem _ (mem_univ (l,σ x l)),?_,⟨y,mem_inter.mpr ⟨hy,?_⟩⟩,x,hx,?_⟩ <;> simp [assort,h,h']
    by_cases he : σ keep l = σ u l
    · exact offer v u hv hu (he ▸ hl) hl
    · exact offer u v hu hv he hl.symm
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < N'.card)
  obtain ⟨S,hs,js,meet,x,hx,xs⟩ := splitNest N h2 j
  obtain ⟨R,hr,xr,meet',y,hy,yr⟩ := splitNest N' h2' x
  have proper {A B : Finset (Fin n)} {z} (ha : z ∈ A) (hb : z ∉ B) : A ∩ B ⊂ A :=
    ssubset_of_subset_of_ne inter_subset_left (fun e => hb (mem_inter.mp (e ▸ ha)).2)
  refine ⟨S,hs,R,hr,fun e => xs (e ▸ mem_univ _),fun e => yr (e ▸ mem_univ _),
    meet,⟨x,mem_inter.mpr ⟨hx,xr⟩⟩,⟨j,mem_inter.mpr ⟨hj,js⟩⟩,meet',Or.inl (proper hx xs),
    Or.inr (proper hy yr),?_,?_⟩
  · intro e
    have he : N ∩ S = N ∩ R := congrArg Prod.fst e
    exact xs (mem_inter.mp (he ▸ mem_inter.mpr ⟨hx,xr⟩)).2
  · intro e
    exact (proper hy yr).ne (congrArg Prod.snd e)
