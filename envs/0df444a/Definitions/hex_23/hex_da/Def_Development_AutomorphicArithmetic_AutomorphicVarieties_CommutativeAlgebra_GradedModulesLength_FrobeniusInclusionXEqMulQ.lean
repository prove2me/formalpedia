-- Prove2me | Definitions.hex_23.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_FrobeniusInclusionXEqMulQ
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_FrobeniusInclusionXEqMulQ
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T14:45:10.833144+00:00
-- url     : https://prove2.me/theorems/23dae9bf-0a92-55ed-85e0-bd5874130ae1
-- title:
--   Frobenius Inclusion XEq Mul Q
-- statement:
--   Definitions and structural lemmas for Frobenius Inclusion XEq Mul Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/FrobeniusInclusionXEqMulQ.lean

import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_d1.hex_fd.Thm_UpperTheory_V_Alg_M_mem_oz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Alg.M.mem_oz


set_option autoImplicit false
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M
noncomputable section
namespace UpperTheory.V.Alg.M.NumericalFunctions
def sh : Multiplicative (ℤ × ℤ) →* Module.End ℤ (ℤ × ℤ → ℤ) where
  toFun v := LinearMap.funLeft ℤ ℤ (fun p => p - v.toAdd)
  map_one' := by ext f p; simp [LinearMap.funLeft]
  map_mul' v w := by
    refine LinearMap.ext fun f => funext fun p => ?_
    simp [LinearMap.funLeft, sub_sub]
def φ : AddMonoidAlgebra ℤ (ℤ × ℤ) →ₐ[ℤ] Module.End ℤ (ℤ × ℤ → ℤ) :=
  AddMonoidAlgebra.lift ℤ _ _ sh
def x (v : ℤ × ℤ) : AddMonoidAlgebra ℤ (ℤ × ℤ) := AddMonoidAlgebra.single v 1
def mons {τ : Type} (w : τ → ℤ × ℤ) (S : Finset τ) (p : ℤ × ℤ) : Set (τ →₀ ℕ) :=
  {ν | (∀ j ∉ S, ν j = 0) ∧ Finsupp.weight w ν = p}
def N {τ : Type} (w : τ → ℤ × ℤ) (S : Finset τ) (p : ℤ × ℤ) : ℤ := (mons w S p).ncard
def lam : Deg 3 →+ ℤ × ℤ where
  toFun d := (2 * d 0 + 4 * d 2, 2 * d 1 + 2 * d 2)
  map_zero' := by simp
  map_add' a b := by ext <;> simp <;> ring
end UpperTheory.V.Alg.M.NumericalFunctions


