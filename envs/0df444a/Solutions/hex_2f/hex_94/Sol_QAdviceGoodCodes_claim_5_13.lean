-- Prove2me | solution 1 for QAdviceGoodCodes.claim_5_13
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:45.10166+00:00
-- url     : https://prove2.me/submissions/58fcb734-737c-4475-a6a2-246e12b45a26

import Mathlib
import Definitions.hex_6c.hex_5f.Def_QAdviceGoodCodes_Fourier

set_option autoImplicit false

open QAdviceGoodCodes

theorem solution {Sg : Type} [Fintype Sg] [DecidableEq Sg] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ (π : Equiv.Perm Sg) (G : Sg → Bool), biasW p (G ∘ π) = biasW p G) ∧
    ∀ (n : ℕ) (π : Equiv.Perm (Fin n × Sg)) (G : Fin n → Sg → Bool),
      biasN p (fun i σ => G (π (i, σ)).1 (π (i, σ)).2) = biasN p G := by
  constructor
  · intro π G
    exact Equiv.prod_comp π (fun a => if G a then p else 1 - p)
  · intro n π G
    simpa only [Fintype.prod_prod_type, biasN, biasW] using
      Equiv.prod_comp π (fun x => if G x.1 x.2 then p else 1 - p)
