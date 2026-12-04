-- Prove2me | solution 1 for GlobalTheory.SatInd.DCoset.entry_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:39:11.792192+00:00
-- url     : https://prove2.me/submissions/8227f15d-fbe9-49cc-a121-2322efff3e6d

import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GEquivIntL
import Definitions.hex_97.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDoubleCosetFiniteLeftCosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial Formalism.UG GlobalTheory.SatInd
noncomputable section
open GlobalTheory GlobalTheory.SatInd GlobalTheory.SatInd.DCoset
variable {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.SatInd.DCoset
theorem _root_.solution {n : ℕ} {A B : Matrix (Fin n) (Fin n) K} {α β : WithZero (Multiplicative ℤ)}
    (hA : ∀ i j, (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) (A i j) ≤ α)
    (hB : ∀ i j, (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) (B i j) ≤ β) :
    ∀ i j, (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) ((A * B) i j) ≤ α * β := by
  intro i j
  rw [Matrix.mul_apply]
  exact Valuation.map_sum_le _ (fun k _ => by rw [map_mul]; exact mul_le_mul' (hA i k) (hB k j))
end GlobalTheory.SatInd.DCoset
