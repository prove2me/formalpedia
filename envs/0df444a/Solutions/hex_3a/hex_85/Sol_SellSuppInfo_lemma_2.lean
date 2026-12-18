-- Prove2me | solution 1 for SellSuppInfo.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:53:24.851088+00:00
-- url     : https://prove2.me/submissions/f1449d0e-5a44-4f62-bbda-2927a88ecaad

import Theorems.hex_6f.hex_36.Thm_SellSuppInfo_lemma_1

open SellSuppInfo

theorem solution {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A)
    (T : Set (Signal Ω)) (hT : T.Finite) :
    FullSurplusExtraction D T ↔ ∀ π ∈ T, Vlow D T π = Ubar D - U D π := by
  classical
  letI := hT.fintype
  have lower (σ π : Signal Ω) (hp : π ∈ T) : V D σ π ≤ maxValue D T σ :=
    le_ciSup (Set.finite_range (fun p : T => V D σ p)).bddAbove (⟨π,hp⟩ : T)
  constructor
  · rintro ⟨σ,t,⟨hic,_⟩,he⟩ π hp
    have hl := lemma_1 D T hT π hp
    obtain ⟨s,hs,hs'⟩ := hl.1
    apply le_antisymm
    · refine (hl.2 (show maxValue D T (σ π) ∈ minmaxValues D T π from
        ⟨σ π,(he π hp).1,rfl⟩)).trans ?_
      letI : Nonempty T := ⟨⟨π,hp⟩⟩
      apply ciSup_le
      intro q
      have h := hic q q.property π hp
      have hq : V D (σ q) q = Ubar D - U D q := by rw [V,(he q q.property).1]
      rw [hq,(he q q.property).2,(he π hp).2] at h
      linarith
    · rw [← hs', ← hs]
      exact lower s π hp
  · intro he
    have pick (π : Signal Ω) (hp : π ∈ T) := (lemma_1 D T hT π hp).1
    choose! σ hσ using pick
    refine ⟨σ,fun π => Ubar D - U D π,⟨?_,?_⟩,fun π hp => ⟨(hσ π hp).1,rfl⟩⟩
    · intro π hp q hq
      have h := lower (σ q) π hp
      rw [(hσ q hq).2,he q hq] at h
      rw [show V D (σ π) π = Ubar D - U D π by rw [V,(hσ π hp).1]]
      linarith
    · intro π hp
      simp [V,(hσ π hp).1]
