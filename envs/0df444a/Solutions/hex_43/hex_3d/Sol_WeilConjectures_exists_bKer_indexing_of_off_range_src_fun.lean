-- Prove2me | solution 1 for WeilConjectures.exists_bKer_indexing_of_off_range_src_fun
-- status  : ACCEPTED   (disprove)
-- author  : @DerDachDecker
-- created : 2026-12-01T02:06:45.312935+00:00
-- url     : https://prove2.me/submissions/810bfd77-9531-46d1-ba6c-56e1093e7aa7

import Mathlib

theorem solution : ¬ (∀
    {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial K))
    {n : ℕ} (e : Fin n ↪ ι)
    {m : ℕ}
    (bKer : Module.Basis (Fin m) (Polynomial K)
      (LinearMap.ker (Matrix.toLin' M)))
    (f : ι → (ι → Polynomial K))
    (hker : ∀ i, (∀ j : Fin n, e j ≠ i) →
      f i ∈ LinearMap.ker (Matrix.toLin' M)),
    ∃ (σ : {i : ι // ∀ j : Fin n, e j ≠ i} ≃ Fin m),
      ∀ i (h : ∀ j : Fin n, e j ≠ i),
        f i = (bKer (σ ⟨i, h⟩) : ι → Polynomial K)) := by
  intro H
  have htop : LinearMap.ker (Matrix.toLin' (0 : Matrix (Fin 1) (Fin 1) (Polynomial ℚ))) = ⊤ := by
    rw [LinearMap.ker_eq_top]; ext x; simp [Matrix.toLin'_apply]
  let b : Module.Basis (Fin 1) (Polynomial ℚ)
      (LinearMap.ker (Matrix.toLin' (0 : Matrix (Fin 1) (Fin 1) (Polynomial ℚ)))) :=
    ((Pi.basisFun (Polynomial ℚ) (Fin 1)).map (LinearEquiv.ofTop ⊤ rfl).symm).map
      (LinearEquiv.ofEq _ _ htop.symm)
  obtain ⟨σ, hσ⟩ := @H ℚ (Fin 1) _ _ _ 0 0 (Function.Embedding.ofIsEmpty) 1 b (fun _ => 0)
    (fun i _ => by simp)
  have h0 := hσ 0 (fun j => j.elim0)
  apply b.ne_zero (σ ⟨0, fun j => j.elim0⟩)
  exact Subtype.ext h0.symm
