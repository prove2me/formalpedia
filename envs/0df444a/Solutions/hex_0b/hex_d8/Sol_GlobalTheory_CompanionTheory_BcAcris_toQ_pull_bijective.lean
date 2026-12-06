-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BcAcris.toQ_pull_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:40:32.102179+00:00
-- url     : https://prove2.me/submissions/f19988f5-10d8-492e-8813-f9306a946fea

import Mathlib
import Definitions.hex_64.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_BWMorL
import Definitions.hex_c7.hex_0f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_OB
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_bb.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilpotentIdentityMorphismCompatStatement
import Definitions.hex_b1.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAcrisTruncatedWittStatement
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c0.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrisZeroSurjective
import Theorems.hex_39.hex_1d.Thm_GlobalTheory_CompanionTheory_BcAcris_mapH_bijective
import Theorems.hex_c8.hex_19.Thm_GlobalTheory_CompanionTheory_BcAcris_pullC_bijective
import Theorems.hex_c9.hex_0b.Thm_GlobalTheory_CompanionTheory_BcAcris_toQ_bijective
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BcAcris
universe w w'
variable {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L))
variable {Λ : Type} [CommRing Λ] (c : Λ →+* b.R)
namespace GlobalTheory.CompanionTheory.BcAcris
theorem _root_.solution (hQ : ∀ T, Q T) (j : ℕ) : Function.Bijective ((toQ Q c).pull j) :=
  mapH_bijective _ (fun n => pullC_bijective Q hQ _ rfl (toQ_bijective Q c) n) j
end GlobalTheory.CompanionTheory.BcAcris
