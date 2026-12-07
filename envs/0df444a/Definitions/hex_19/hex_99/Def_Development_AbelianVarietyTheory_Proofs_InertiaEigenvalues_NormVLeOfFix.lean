-- Prove2me | Definitions.hex_19.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormVLeOfFix
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormVLeOfFix
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:46.942096+00:00
-- url     : https://prove2.me/theorems/1999a5fe-9fea-5e29-afcf-adc7d20c5e1b
-- title:
--   Norm VLe Of Fix
-- statement:
--   Definitions and structural lemmas for Norm VLe Of Fix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormVLeOfFix.lean

import Mathlib
import Definitions.hex_5b.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsLocExtFinrankEq
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupRestriction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
noncomputable section
open scoped Pointwise
namespace GlobalTheory.WeilRestrict
section
variable {K L Ω : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field Ω]
  [Algebra K Ω] [Algebra L Ω] [Algebra K L] [IsScalarTower K L Ω]
def liftG (τ : G K Ω) (hτ : ∀ x : L, τ (algebraMap L Ω x) = algebraMap L Ω x) : G L Ω :=
  AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) hτ
end
end GlobalTheory.WeilRestrict


