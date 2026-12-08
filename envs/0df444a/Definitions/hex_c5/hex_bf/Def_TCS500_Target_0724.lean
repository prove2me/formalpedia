-- Prove2me | Definitions.hex_c5.hex_bf.Def_TCS500_Target_0724
-- name    : TCS500_Target_0724
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T18:00:53.069486+00:00
-- url     : https://prove2.me/theorems/c5bf130e-7a5e-5306-aa08-24e57724ff6f
-- title:
--   Convex optimization with nearly linear memory · formal model (TCS-0724)
-- statement:
--   Formal definitions for the TCS-0724 problem on Convex optimization with nearly linear memory. The named proposition is the target of the corresponding public TCS500 theorem.
-- source:
--   TCS-0724. TCS500 Atlas. https://vaclavrozhon.github.io/atlas/#TCS-0724

import Definitions.hex_b0.hex_77.Def_TCS500_B_Numerical

set_option autoImplicit true

namespace Atlas500.B
open scoped BigOperators ENNReal
open MeasureTheory
noncomputable section
open Classical
def attainableMemoryError {d M : ℕ} (t : ℕ) (ε : ℝ) : Prop :=
  ∃ (query : Fin t → Cube M → Vec d) (update : Fin t → Cube M → ℝ → Vec d → Cube M) (out : Cube M → Vec d),
  ∀ f : Vec d → ℝ, ConvexOn ℝ Set.univ f → (∀ x y, |f x-f y| ≤ distanceE x y) →
  ∀ minim : Vec d, lengthE minim ≤ 1 → (∀ x, f minim ≤ f x) → ∀ (st : Fin (t+1) → Cube M),
  st 0 = (fun _=>false) → (∀ i : Fin t, let x := query i (st i.castSucc)
    ∃ g, (∀ y, f x + dot g (y-x) ≤ f y) ∧ st i.succ=update i (st i.castSucc) (f x) g) →
    f (out (st (Fin.last t))) ≤ f minim + ε
end
end Atlas500.B

namespace Atlas500.B

/-- TCS-0724. With O(d log d) retained bits and adversarial choices of
subgradients, can a deterministic first-order method improve the query
exponent for attaining additive error 1/d by a fixed positive amount? -/
def tcs0724SubquadraticQueries : Prop :=
  ∃ δ memoryConstant queryConstant : ℝ,
    0 < δ ∧ 0 < memoryConstant ∧ 0 < queryConstant ∧
    ∃ firstDimension : ℕ, 2 ≤ firstDimension ∧ ∀ d ≥ firstDimension,
      ∃ retainedBits queries : ℕ,
        (retainedBits : ℝ) ≤ memoryConstant * d * Real.log d ∧
        (queries : ℝ) ≤ queryConstant * (d : ℝ) ^ ((2 : ℝ) - δ) ∧
        @attainableMemoryError d retainedBits queries (1 / (d : ℝ))

end Atlas500.B

noncomputable def TCS500_Target_0724 : Prop := Atlas500.B.tcs0724SubquadraticQueries


