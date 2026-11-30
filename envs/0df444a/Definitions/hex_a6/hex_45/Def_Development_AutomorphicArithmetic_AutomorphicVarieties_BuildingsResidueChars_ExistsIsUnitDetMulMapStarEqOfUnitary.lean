-- Prove2me | Definitions.hex_a6.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsIsUnitDetMulMapStarEqOfUnitary
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsIsUnitDetMulMapStarEqOfUnitary
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:19:49.615184+00:00
-- url     : https://prove2.me/theorems/a6458097-5bd1-538e-9380-3480badd8533
-- title:
--   Exists Is Unit Det Mul Map Star Eq Of Unitary
-- statement:
--   Definitions and structural lemmas for Exists Is Unit Det Mul Map Star Eq Of Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsIsUnitDetMulMapStarEqOfUnitary.lean

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob Matrix
namespace UpperTheory.V.T.UnitaryGeneratorRelations
variable {K : Type} [Field K] [CharZero K] {Δ : K}
def om (K : Type) [Field K] (Δ : K) : Lsq K Δ := ⟨0, 1⟩
theorem star_smulK (r : K) (z : Lsq K Δ) : star (r • z) = r • star z := by
  ext <;> simp
def S (B : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) : (Fin 3 → Lsq K Δ) →ₗ[K] (Fin 3 → Lsq K Δ) where
  toFun v := B *ᵥ star v
  map_add' x y := by rw [star_add, mulVec_add]
  map_smul' r x := by
    have : star (r • x) = r • star x := by
      funext i
      exact star_smulK r (x i)
    rw [this, RingHom.id_apply, mulVec_smul]
end UpperTheory.V.T.UnitaryGeneratorRelations


