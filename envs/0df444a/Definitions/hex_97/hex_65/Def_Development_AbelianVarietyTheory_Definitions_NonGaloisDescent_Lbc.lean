-- Prove2me | Definitions.hex_97.hex_65.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Lbc
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Lbc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:24:12.08999+00:00
-- url     : https://prove2.me/theorems/97658779-d7a3-5e87-8cdf-ace919c50793
-- title:
--   Lbc
-- statement:
--   Definitions and structural lemmas for Lbc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/Lbc.lean

import Mathlib
import Definitions.hex_f1.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsOrbitProd
import Definitions.hex_06.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsLevelProjLevelProj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open GlobalTheory.LocGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.FunExt
def lbc : BCRel := fun K L _ _ _ _ _ v u x X =>
  ∃ f : v.adicCompletion K →+* u.adicCompletion L, Continuous f ∧
    (∀ z : K, f (algebraMap K _ z) = algebraMap L _ (algebraMap K L z)) ∧
    letI : Algebra (v.adicCompletion K) (u.adicCompletion L) := f.toAlgebra
    ∀ s : u.adicCompletion L ≃ₐ[v.adicCompletion K] u.adicCompletion L, s ≠ 1 → GlobalTheory.LBC.IsLBCCl s x X
end GlobalTheory.FunExt
end


