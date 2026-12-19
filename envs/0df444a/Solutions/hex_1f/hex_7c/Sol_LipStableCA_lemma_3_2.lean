-- Prove2me | solution 1 for LipStableCA.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:32:57.121974+00:00
-- url     : https://prove2.me/submissions/5d1fa9e7-caa6-4e99-b1bb-52b7d75c4c7c

import Definitions.hex_75.hex_28.Def_LipStableCA_weightedVCG

open LipStableCA

private theorem first_spec {α : Type*} (ord : LinearOrder α) (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) : firstMaximizerOn ord s hs f ∈ s ∧
    (∀ b ∈ s, f b ≤ f (firstMaximizerOn ord s hs f)) ∧
    (∀ b ∈ s, (∀ c ∈ s, f c ≤ f b) → ord.le (firstMaximizerOn ord s hs f) b) := by
  classical
  letI := ord
  let D := s.filter fun a => ∀ b ∈ s, f b ≤ f a
  have hd : D.Nonempty := by
    obtain ⟨a,ha,hh⟩ := Finset.exists_max_image s f hs
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,hh⟩⟩
  have hx := Finset.mem_filter.mp (D.min'_mem hd)
  refine ⟨hx.1,hx.2,?_⟩
  intro b hb hh
  exact D.min'_le b (Finset.mem_filter.mpr ⟨hb,hh⟩)

private theorem winner_spec {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) (τ : ℝ) (z v : Fin n → ℝ) :
    winnerSet ord Q J τ z v ∈ feasibleFamily Q J ∧
    ∀ I ∈ feasibleFamily Q J, weightedValue τ z v I ≤ weightedValue τ z v (winnerSet ord Q J τ z v) := by
  have h := first_spec ord (feasibleFamily Q J) ⟨∅,empty_mem_feasibleFamily Q J⟩ (weightedValue τ z v)
  exact ⟨h.1,h.2.1⟩

private theorem feasible_erase {n m : ℕ} {Q : Fin n → Finset (Fin m)} {J I : Finset (Fin n)}
    (hI : I ∈ feasibleFamily Q J) (i : Fin n) : I.erase i ∈ feasibleFamily Q J := by
  classical
  obtain ⟨hsub,hd⟩ := Finset.mem_filter.mp hI
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans
    (Finset.mem_powerset.mp hsub)), fun a ha b hb => hd a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)⟩

private noncomputable def noBid {n m : ℕ} (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n))
    (τ : ℝ) (z v : Fin n → ℝ) (i : Fin n) :=
  ((feasibleFamily Q J).filter fun I => i ∉ I).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨empty_mem_feasibleFamily Q J, by simp⟩⟩ (weightedValue τ z v)

private theorem scal_identity {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) (τ : ℝ) (z v w : Fin n → ℝ) (i : Fin n)
    (he : ∀ j, j ≠ i → w j = v j) :
    Real.exp (τ*z i) * ((if i ∈ winnerSet ord Q J τ z w then v i else 0) - scalarPay ord Q J τ z w i) =
      weightedValue τ z v (winnerSet ord Q J τ z w) - noBid Q J τ z v i := by
  have hx : ∀ I : Finset (Fin n), i ∉ I → weightedValue τ z w I = weightedValue τ z v I := by
    intro I hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [he j (by rintro rfl; contradiction)]
  have hnb : noBid Q J τ z w i = noBid Q J τ z v i := by
    unfold noBid
    apply Finset.sup'_congr _ rfl
    exact fun I hI => hx _ (Finset.mem_filter.mp hI).2
  let I := winnerSet ord Q J τ z w
  have hw := winner_spec ord Q J τ z w
  by_cases hi : i ∈ I
  · have hu : weightedValue τ z v I = Real.exp (τ*z i)*v i + weightedValue τ z v (I.erase i) :=
      (Finset.add_sum_erase I (fun j => Real.exp (τ*z j) * v j) hi).symm
    change Real.exp (τ*z i) * ((if i ∈ I then v i else 0) - _) = weightedValue τ z v I - _
    rw [if_pos hi, scalarPay, if_pos hi]
    change _ * (v i - _ * (noBid Q J τ z w i - weightedValue τ z w (I.erase i))) = _
    rw [hnb,hx _ (Finset.notMem_erase _ _),hu,mul_sub,← mul_assoc,mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
    ring
  · have ho : noBid Q J τ z w i = weightedValue τ z w I := by
      apply le_antisymm
      · apply Finset.sup'_le
        exact fun J hJ => hw.2 J (Finset.mem_filter.mp hJ).1
      · exact Finset.le_sup' (f := weightedValue τ z w) (Finset.mem_filter.mpr ⟨hw.1,hi⟩)
    rw [scalarPay,if_neg hi,if_neg hi,← hnb,ho,hx I hi]
    simp [I]

theorem solution {n m : ℕ} (ord : LinearOrder (Finset (Fin n))) (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n))
    {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1) (z : Fin n → ℝ) :
    ScalarTruthful (fun v => winnerSet ord Q J (tauOf ϵ) z v) (fun v => scalarPay ord Q J (tauOf ϵ) z v) ∧
    ∀ v : Fin n → ℝ, (∀ h, 0 ≤ v h) → ∀ i,
      0 ≤ (if i ∈ winnerSet ord Q J (tauOf ϵ) z v then v i else 0) - scalarPay ord Q J (tauOf ϵ) z v i ∧
        0 ≤ scalarPay ord Q J (tauOf ϵ) z v i := by
  let τ := tauOf ϵ
  constructor
  · intro i v x _ _
    apply le_of_mul_le_mul_left _ (Real.exp_pos (τ*z i))
    rw [scal_identity ord Q J τ z v (Function.update v i x) i (by intro j hj; simp [hj]),
      scal_identity ord Q J τ z v v i (fun _ _ => rfl)]
    apply sub_le_sub
    · exact (winner_spec ord Q J τ z v).2 _ (winner_spec ord Q J τ z (Function.update v i x)).1
    · exact le_rfl
  · intro v _ i
    have hw := winner_spec ord Q J τ z v
    constructor
    · apply nonneg_of_mul_nonneg_right _ (Real.exp_pos (τ*z i))
      rw [scal_identity ord Q J τ z v v i (fun _ _ => rfl)]
      apply sub_nonneg.mpr
      apply Finset.sup'_le
      exact fun I hI => hw.2 _ (Finset.mem_filter.mp hI).1
    · unfold scalarPay
      split
      · apply mul_nonneg (by positivity)
        apply sub_nonneg.mpr
        exact Finset.le_sup' (f := weightedValue τ z v) (Finset.mem_filter.mpr
          ⟨feasible_erase hw.1 i, Finset.notMem_erase _ _⟩)
      · exact le_rfl
