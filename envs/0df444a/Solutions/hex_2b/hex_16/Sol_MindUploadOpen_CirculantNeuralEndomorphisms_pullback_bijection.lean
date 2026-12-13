-- Prove2me | solution 1 for MindUploadOpen.CirculantNeuralEndomorphisms.pullback_bijection
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T11:06:40.884679+00:00
-- url     : https://prove2.me/submissions/6fe3dd75-86cf-42c3-91f1-23210d91591e

import Definitions.hex_e9.hex_79.Def_MOP_CirculantNeuralEndomorphisms

noncomputable section
open MindUploadOpen.CirculantNeuralEndomorphisms

theorem pb_sum_apply {n : ℕ} (s : Finset (Fin n)) (g : Fin n → Fin n → ZMod 2) (i : Fin n) :
    (∑ c ∈ s, g c) i = ∑ c ∈ s, g c i :=
  map_sum (Pi.evalRingHom (fun _ : Fin n => ZMod 2) i) g s

theorem pb_key (n : ℕ) (ψ : (Fin n → ZMod 2) →+* ZMod 2) : ∃ j, ∀ f, ψ f = f j := by
  have hsum : ∑ k, ψ (Pi.single k 1) = 1 := by
    rw [← map_sum, ← map_one ψ]
    congr 1
    ext i
    simp [pb_sum_apply, Pi.single_apply]
  have h01 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  obtain ⟨j, hj⟩ : ∃ j, ψ (Pi.single j 1) = 1 := by
    by_contra h
    push_neg at h
    have : ∀ k, ψ (Pi.single k 1) = 0 := fun k => by
      by_contra h'; exact h k (h01 _ h')
    simp [this] at hsum
  have horth : ∀ k, k ≠ j → ψ (Pi.single k 1) = 0 := by
    intro k hk
    have : (Pi.single k 1 : Fin n → ZMod 2) * Pi.single j 1 = 0 := by
      ext i
      by_cases h1 : i = k
      · subst h1; simp [Pi.single_apply, hk]
      · simp [Pi.single_apply, h1]
    have h2 := congrArg ψ this
    rw [map_mul, hj, map_zero] at h2
    simpa using h2
  refine ⟨j, fun f => ?_⟩
  have hf : f = ∑ k ∈ Finset.univ.filter (fun k => f k = 1), (Pi.single k 1 : Fin n → ZMod 2) := by
    ext i
    simp only [pb_sum_apply, Pi.single_apply]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : f i = 1
    · simp [h]
    · have : f i = 0 := by
        have : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
        exact this _ h
      simp [this]
  conv_lhs => rw [hf]
  rw [map_sum]
  have : ∀ k ∈ Finset.univ.filter (fun k => f k = 1),
      ψ (Pi.single k 1) = if k = j then 1 else 0 := by
    intro k _
    by_cases h : k = j
    · subst h; simp [hj]
    · simp [h, horth k h]
  rw [Finset.sum_congr rfl this]
  simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : f j = 1
  · simp [h]
  · have : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
    simp [h, this _ h]

theorem solution
    (n p : ℕ) (hp : 0 < p) (hpn : p < n) :
    Function.Bijective (neuralPullback n p) ∧
      endomorphismCount n p = codeMapCount n p := by
  have hb : Function.Bijective (neuralPullback n p) := by
    constructor
    · intro q q' h
      apply Subtype.ext
      funext i
      have h1 := congrArg (fun x : NeuralEndomorphisms n p => x.val (Pi.single (q.val i) 1) i) h
      by_contra hne
      simp [neuralPullback, pullback] at h1
      simp [Pi.single_apply, Ne.symm hne] at h1
    · intro φ
      have : ∀ i, ∃ j, ∀ f, φ.val f i = f j := fun i =>
        pb_key n ((Pi.evalRingHom (fun _ : Fin n => ZMod 2) i).comp φ.val)
      choose q hq using this
      have hqφ : φ.val = pullback n q := by
        ext f i
        exact hq i f
      refine ⟨⟨q, ?_⟩, ?_⟩
      · have := φ.property
        rw [hqφ] at this
        exact this
      · exact Subtype.ext hqφ.symm
  exact ⟨hb, Nat.card_congr (Equiv.ofBijective _ hb).symm⟩
