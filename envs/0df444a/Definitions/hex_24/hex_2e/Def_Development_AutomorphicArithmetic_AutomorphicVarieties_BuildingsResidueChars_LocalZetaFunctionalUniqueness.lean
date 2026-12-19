-- Prove2me | Definitions.hex_24.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LocalZetaFunctionalUniqueness
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LocalZetaFunctionalUniqueness
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T05:54:59.87268+00:00
-- url     : https://prove2.me/theorems/242e1be4-830c-5c93-bcee-a1517ba79881
-- title:
--   Local Zeta Functional Uniqueness
-- statement:
--   Definitions and structural lemmas for Local Zeta Functional Uniqueness, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/LocalZetaFunctionalUniqueness.lean

import Definitions.hex_bd.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LaurentBlockInduction_LdDefs
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Polynomial GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Parabolic
open GroundTheory.Automorphic.GodementJacquet
open scoped NNReal Classical ValuativeRel
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
namespace UpperTheory.V.Z.Gam
section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
def ballInd (r : ℕ) (a : F) : F → ℂ :=
  {x : F | x - a ∈ GroundTheory.LocalField.valBall F (r : ℤ)}.indicator 1
end
section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β : Fin n → ℕ}
end
section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {β : Fin n → ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
end
end UpperTheory.V.Z.Gam


