-- Prove2me | Definitions.hex_44.hex_89.Def_HRC_CORE4
-- name    : HRC_CORE4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T17:09:20.590394+00:00
-- url     : https://prove2.me/theorems/44891c78-44eb-52bb-86e5-2c5def3ae0ab
-- title:
--   Hypergraph recovery library, part CORE4 (CORE)
-- statement:
--   Part `HRC_CORE4` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.CORE.OrcInst`: CORE / OrcInst — the oracle component (ORC, Tq = `coreTq n k`) and its contract
--
--   It builds on the parts `HRC_CORE2`, `HRC_ORC2`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Mathlib
import Definitions.hex_a3.hex_e4.Def_HRC_CORE2
import Definitions.hex_a7.hex_a1.Def_HRC_ORC2

section
open PunctSketch
namespace HypRecov.CORE
open HypRecov.ALG HypRecov.PR HypRecov.MEAS
variable {n r k : ℕ}
def orcComp (n r k : ℕ) : OrcC n r k where
  N := ORC.orcCoins n r k (coreTq n k)
  md := ORC.orcMd n r k (coreTq n k)
  g := ORC.orcG n r k (coreTq n k)
  query := ORC.orcQuery n r k (coreTq n k)
  md_pos := by
    intro ρ m hm
    unfold ORC.orcMd at hm
    simp only [List.mem_append] at hm
    rcases hm with h | h
    · rw [List.eq_of_mem_replicate h]; unfold ORC.liftMod; positivity
    · rw [List.eq_of_mem_replicate h]; exact (ORC.orcPrime_fact n r k (coreTq n k) ρ).out.pos
theorem net_eq_yOf {q : ℕ} (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r)
    (σ : List (Finset (Fin n) × ℤ)) (hσ : IsValidStream E q σ) (B : Finset (Fin n))
    (hB : B.card = q) : net σ B = yOf r (indF E) B := by
  rw [hσ.2 B hB]
  unfold yOf indF
  rw [Finset.sum_boole]
  congr 2
  ext e
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨he, hBe⟩; exact ⟨⟨hE e he, hBe⟩, he⟩
  · rintro ⟨⟨-, hBe⟩, he⟩; exact ⟨he, hBe⟩
theorem one_le_coreTq (hn : 1 ≤ n) : 1 ≤ coreTq n k := by
  unfold coreTq Bpass
  have : 1 ≤ n * n := Nat.one_le_iff_ne_zero.2 (by positivity)
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
theorem orc_spec (hr : 2 ≤ r) (hrn : r ≤ n) (hk : 3 ≤ k) :
    OrcSpec (orcComp n r k) (1 / (64 * coreTq n k)) := by
  intro E hE σ hσ D hD S
  exact ORC.orcQuery_prob hr hk (one_le_coreTq (by omega)) E hE (net σ)
    (fun B hB => net_eq_yOf E hE σ hσ B hB) D hD S
end HypRecov.CORE

end


