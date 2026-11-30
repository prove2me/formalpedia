-- Prove2me | Definitions.hex_a7.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSemiAbelianModelSplitSpecialFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSemiAbelianModelSplitSpecialFibre
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:42:14.550969+00:00
-- url     : https://prove2.me/theorems/a7017c3c-ac8b-5021-8497-e9859c2c7a0d
-- title:
--   Exists Semi Abelian Model Split Special Fibre
-- statement:
--   Definitions and structural lemmas for Exists Semi Abelian Model Split Special Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSemiAbelianModelSplitSpecialFibre.lean

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtIsGtOfTorusExtension
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_9f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteTorusExtensionOfModel
import Theorems.hex_71.hex_43.Thm_GlobalTheory_isLocalHom_integralClosureToPadicAlgClIntegers
import Theorems.hex_01.hex_a3.Thm_GlobalTheory_isLocalHom_of_injective_integralClosure
import Theorems.hex_30.hex_f7.Thm_GlobalTheory_mapIntegralClosure_padicInt_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SplitReduction
open IsLocalRing
variable {p : ℕ} [Fact p.Prime]
noncomputable def residueEmb (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K] :
    ResidueField (integralClosure ℤ_[p] K) →+* GlobalTheory.ZJ.kb p :=
  haveI := isLocalHom_integralClosureToPadicAlgClIntegers K
  ResidueField.map (integralClosureToPadicAlgClIntegers K)
noncomputable def intIncl {K K' : IntermediateField ℚ_[p] (PadicAlgCl p)} (h : K ≤ K') :
    integralClosure ℤ_[p] K →+* integralClosure ℤ_[p] K' :=
  ((IntermediateField.inclusion h).restrictScalars ℤ_[p]).mapIntegralClosure
instance isLocalHom_intIncl {K K' : IntermediateField ℚ_[p] (PadicAlgCl p)} (h : K ≤ K') : IsLocalHom (intIncl h) :=
  isLocalHom_of_injective_integralClosure _ (mapIntegralClosure_padicInt_injective (IntermediateField.inclusion h))
end GlobalTheory.SplitReduction
namespace GlobalTheory
end GlobalTheory


