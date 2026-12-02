-- Prove2me | solution 1 for GlobalTheory.Dict.ColVac.mul_mem_tens_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:28:00.349859+00:00
-- url     : https://prove2.me/submissions/8e4c57b8-21ca-4d27-997a-5b208327fb15

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacter
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpec
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaVacuumUnitaryColumnChangeUnitFactor
import Theorems.hex_83.hex_e1.Thm_GlobalTheory_Dict_ColVac_mul_mem_tens_of_moves
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ColVac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ}
namespace GlobalTheory.Dict.ColVac
theorem _root_.solution {Λ Λ' : Lt E n} {K : Lt E r} {h : Matrix (Fin n) (Fin n) E}
    (hu : ccT h * h = 1) (m : Moves h Λ Λ') (y : Matrix (Fin n) (Fin r) E) :
    h * y ∈ tens Λ' K ↔ y ∈ tens Λ K := by
  have hh : h * ccT h = 1 := mul_eq_one_comm.mp hu
  have m' : Moves (ccT h) Λ' Λ := fun v => by
    rw [m (ccT h *ᵥ v), Matrix.mulVec_mulVec, hh, Matrix.one_mulVec]
  constructor
  · intro hy
    have := mul_mem_tens_of_moves m' hy
    rwa [← Matrix.mul_assoc, hu, Matrix.one_mul] at this
  · intro hy
    exact mul_mem_tens_of_moves m hy
end GlobalTheory.Dict.ColVac
