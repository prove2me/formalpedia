-- Prove2me | Definitions.hex_0c.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_HasExponentMulOfIsUnram
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_HasExponentMulOfIsUnram
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:28:58.513141+00:00
-- url     : https://prove2.me/theorems/0c8007c5-f594-5d3a-8ad2-e1dd712a4cf5
-- title:
--   Has Exponent Mul Of Is Unram
-- statement:
--   Definitions and structural lemmas for Has Exponent Mul Of Is Unram, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/HasExponentMulOfIsUnram.lean

import Definitions.hex_b4.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DeligneLocalConstants_6164282d955fb84b
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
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
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Pf1.LocalLanglands
section Tate
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ψ : AddChar k Circle} {χ : kˣ →* ℂˣ} {t : ℝ} {e : ℂ}
end Tate
section WDTwist
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}
  {E : Type} [Field E] [NumberField E] [Algebra E Ω] [IsAlgClosure E Ω] {w : HeightOneSpectrum (𝓞 E)}
  {h : IsPlaceOver A w}
end WDTwist
end PositivityTheory.Pf1.LocalLanglands
end


