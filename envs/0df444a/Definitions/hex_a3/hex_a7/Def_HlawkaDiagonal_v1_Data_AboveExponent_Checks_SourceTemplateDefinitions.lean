-- Prove2me | Definitions.hex_a3.hex_a7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceTemplateDefinitions
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceTemplateDefinitions
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T07:56:08.566007+00:00
-- url     : https://prove2.me/theorems/a3a75a5f-427e-5de6-909a-e5b979826e78
-- title:
--   Arithmetic checker interface: SourceTemplateDefinitions
-- statement:
--   The exact rational data, witness types and computational interfaces from HlawkaSchatten.AboveExponent.Checks.SourceTemplateDefinitions. Only the audited required interface is exported; substantive certificate facts are separate theorem items.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/SourceTemplateDefinitions.lean; Git blob 79aa460067eb756bcf45b6e0b09b9f74efee906a; source SHA-256 179a63ef4dca26b23a2a3ba04f4e2bd816b3dd824ed443bd56cba20ca92e8efd; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_fd.hex_e1.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_IndexedGraph
import Definitions.hex_ad.hex_d4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_VaryingPowerTrace
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
open HlawkaSchatten.BelowExponent.Vertex

open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed

structure TemplateData where
  candidates : Array RatBounds
  powers : Array ((FixedPowerWitness × FixedPowerWitness) ×
    (FixedPowerWitness × FixedPowerWitness))

section ParametricCore

variable {M : Type → Type} [Monad M]

end ParametricCore

private noncomputable def realReadOne (values : Array ℝ) (i : ℕ) (f : ℝ → ℝ) : Option ℝ :=
  (values[i]?).map f

private noncomputable def realReadTwo (values : Array ℝ) (i j : ℕ) (f : ℝ → ℝ → ℝ) : Option ℝ := do
  let a ← values[i]?
  let b ← values[j]?
  pure (f a b)

noncomputable def realPrimitive (data : TemplateData) (inputs values : Array ℝ) :
    Operation → Option ℝ
  | .input i => inputs[i]?
  | .rational q => some (q : ℝ)
  | .endpoint i upper => do
      let _ ← values[i]?
      let I ← data.candidates[i]?
      pure ((if upper then I.hi else I.lo : ℚ) : ℝ)
  | .copy i => values[i]?
  | .add i j => realReadTwo values i j (fun a b => a + b)
  | .sub i j => realReadTwo values i j (fun a b => a - b)
  | .mul i j => realReadTwo values i j (fun a b => a * b)
  | .divide i j => realReadTwo values i j (fun a b => a / b)
  | .negate i => realReadOne values i (fun a => -a)
  | .square i => realReadOne values i (fun a => a ^ (2 : ℕ))
  | .natPower i n => realReadOne values i (fun a => a ^ n)
  | .rootHalf i => realReadOne values i (fun a => a ^ (1/2 : ℝ))
  | .realPower i j _ _ => realReadTwo values i j (fun a b => a ^ b)
  | .maximum i j => realReadTwo values i j max
  | .minimum i j => realReadTwo values i j min

structure RealNormalizedRoots where
  a : ℝ
  u : ℝ
  r : ℝ
  C : ℝ
  d : ℝ
  nStar : ℝ
  PStar : ℝ
  h : ℝ
  tau : ℝ
  lam : ℝ
  A : ℝ

noncomputable def normalizedModel (p tau mu : ℝ) : RealNormalizedRoots :=
  let a := (3 : ℝ) ^ (-1 / p)
  let u := (2 + tau ^ p) ^ (-1 / p)
  let r := (1 - tau) / 2
  let C := (1 + 2 * r ^ p) ^ (-1 / p)
  ⟨a,u,r,C,tau*u,a/((2-tau)*u),2*a/((2-tau)*C),1+2*r,tau,mu,2-mu⟩

def shapeWitness : FixedPowerWitness where
  lowerNumerator := 0
  lowerInteger := 0
  lowerTrace := []
  lowerResult := RatBounds.point 1
  upperNumerator := 0
  upperInteger := 0
  upperTrace := []
  upperResult := RatBounds.point 1

def erasePowerWitnesses : Operation → Operation
  | .realPower i j _ _ =>
      .realPower i j (shapeWitness,shapeWitness) (shapeWitness,shapeWitness)
  | op => op
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate


