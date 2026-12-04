-- Prove2me | solution 1 for GlobalTheory.ToricAssembly.toric_properties_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:22:19.554653+00:00
-- url     : https://prove2.me/submissions/6c50f4cc-daa7-459e-a834-5a39b004747e

import Mathlib
import Definitions.hex_3b.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BoundedDenominatorsOfBeta
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_02.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricSumEqHeckeLValueMulAuxiliaryFactorsStatement
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VpBounds
import Definitions.hex_7d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassTermBoundBetaOfToricDenominator
import Definitions.hex_74.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricPropertiesAllOfBound
import Theorems.hex_8c.hex_36.Thm_GlobalTheory_ToricAssembly_toricSumFormula
import Theorems.hex_28.hex_3a.Thm_GlobalTheory_ToricAssembly_gen_toric_properties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.ToricDistribution
open GlobalTheory GlobalTheory.ToricAssembly
namespace GlobalTheory.ToricAssembly
theorem _root_.solution (hA : GlobalTheory.Published.GlobalArtinReciprocity) (hB : ClassTermBound) (D : D7)
    (ht : IsToricElt D.ntw) :
    ∃ N0 : D.ntw.Tw → ℕ, BlochKatoReduction.adm9 D N0 ∧ BlochKatoReduction.adm10 D ∧
      ∀ i, D.ntw.NonzeroIndexPlace i → ∀ lam : D.ntw.abelian₂ i, (∃ s : ℤ, BlochKatoReduction.Gen.SOk D.ntw i lam s) → ∑ δ, D.ntw.th i ∅ lam δ ≠ 0 :=
  gen_toric_properties hA toricSumFormula hB ht
end GlobalTheory.ToricAssembly
