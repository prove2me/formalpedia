-- Prove2me | Definitions.hex_a5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensionalArchRestrictionSpaceOfWei
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensionalArchRestrictionSpaceOfWei
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T22:53:26.045432+00:00
-- url     : https://prove2.me/theorems/a59660fb-8b6a-564f-ab8f-d546b35d109c
-- title:
--   Exists Finite Dimensional Arch Restriction Space Of Wei
-- statement:
--   Definitions and structural lemmas for Exists Finite Dimensional Arch Restriction Space Of Wei, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDimensionalArchRestrictionSpaceOfWei.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_01.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryAdmissibleFiniteMultiplicity
import Definitions.hex_f2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueWeightDefiniteUnitaryAt
import Definitions.hex_2e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePartAtOwnWeightNeBot
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.DefU.CoefSp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def coef (W : GlobalTheory.DefU.Wt E n) : Module.Dual ℂ (Module.End ℂ W.Sp) →ₗ[ℂ] (infU E n → ℂ) :=
  LinearMap.pi fun x => LinearMap.applyₗ (W.rep x)
def C (W : GlobalTheory.DefU.Wt E n) : Submodule ℂ (infU E n → ℂ) := LinearMap.range (coef W)
instance (W : GlobalTheory.DefU.Wt E n) : FiniteDimensional ℂ (C W) := LinearMap.finiteDimensional_range _
def Y (W : GlobalTheory.DefU.Wt E n) : Submodule ℂ (UA E n → ℂ) :=
  ⨅ g : UA E n, (C W).comap (LinearMap.funLeft ℂ ℂ fun x : infU E n => g * (x : UA E n))
end GlobalTheory.DefU.CoefSp
end


