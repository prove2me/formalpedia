-- Prove2me | Definitions.hex_c3.hex_02.Def_HRC_TOP3
-- name    : HRC_TOP3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T20:05:48.684544+00:00
-- url     : https://prove2.me/theorems/c3020014-08c4-5dcb-bc68-24bf71e36209
-- title:
--   Hypergraph recovery library, part TOP3 (TOP, TOPF)
-- statement:
--   Part `HRC_TOP3` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.TOP.CoreInstG`: TOP / CoreInstG — the core run with GUARDED fragment functionals
--
--   - `Solutions.TOPF.CoreInstG`: TOPF / CoreInstG — `HypRecov.theorem_1_1`'s statement for CORE's guarded core run
--
--   It builds on the parts `HRC_CORE5`, `HRC_TOPF1`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Definitions.hex_6b.hex_8d.Def_HRC_CORE5
import Definitions.hex_3a.hex_d6.Def_HRC_TOPF1

section
open PunctSketch
namespace HypRecov.TOP
def coreGG (n r k : ℕ) (ρ : List Bool) (i : ℕ) (A : List ℕ) : ℕ :=
  if A.length = qid r k then CORE.coreG n r k ρ i A else 0
def coreSkG : CoreSk :=
  ⟨CORE.coreN, CORE.coreMd, coreGG, CORE.decCore⟩
theorem regV_guard {n : ℕ} (q m : ℕ) (g : List ℕ → ℕ) (y : Finset (Fin n) → ℤ) :
    CORE.regV q m (fun A => if A.length = q then g A else 0) y = CORE.regV q m g y := by
  unfold CORE.regV
  congr 2
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases hB : B.card = q
  · simp [hB, ALG.M.length_canon]
  · simp [hB]
theorem coreVals_coreSkG (n r k : ℕ) (ρ : List Bool) (y : Finset (Fin n) → ℤ) :
    coreVals coreSkG n r k ρ y = coreVals coreSk n r k ρ y := by
  unfold coreVals CORE.valsOf
  apply List.map_congr_left
  intro i _
  exact regV_guard _ _ _ _
theorem theorem_1_1_of_certs_coreG (hsize : CoreSize) (hcerts : ∃ C c : ℕ, Certs coreSkG C c) :
    ∃ (A : LinearSketch) (C c : ℕ), ∀ (n r k : ℕ) (η : ℝ), 2 ≤ r → r ≤ n → 2 ≤ k → 0 < η →
      η < 1 / 4 →
      SketchGuarantee A C c n r k (n * r * k) η (qid r k) (fun E out => IsCorrect E k out) :=
  theorem_1_1_of_certs coreSkG (fun n r k ρ => CORE.coreMd_pos n r k ρ) hsize
    (fun n r k hr hrn hk E hE σ hσ => by
      simp only [coreVals_coreSkG]
      exact CORE.core_prob hr hrn hk E hE σ hσ) hcerts
end HypRecov.TOP

end
section
open PunctSketch
namespace HypRecov.TOPF
theorem theorem_1_1_of_certsF_coreG (hsize : TOP.CoreSize)
    (hcerts : ∃ C c : ℕ, IMPL.TOPC.CertsF TOP.coreSkG C c) :
    ∃ (A : LinearSketch) (C c : ℕ), ∀ (n r k : ℕ) (η : ℝ), 2 ≤ r → r ≤ n → 2 ≤ k → 0 < η →
      η < 1 / 4 →
      SketchGuarantee A C c n r k (n * r * k) η (qid r k) (fun E out => IsCorrect E k out) :=
  theorem_1_1_of_certsF TOP.coreSkG (fun n r k ρ => CORE.coreMd_pos n r k ρ) hsize
    (fun n r k hr hrn hk E hE σ hσ => by
      simp only [TOP.coreVals_coreSkG]
      exact CORE.core_prob hr hrn hk E hE σ hσ) hcerts
end HypRecov.TOPF

end


