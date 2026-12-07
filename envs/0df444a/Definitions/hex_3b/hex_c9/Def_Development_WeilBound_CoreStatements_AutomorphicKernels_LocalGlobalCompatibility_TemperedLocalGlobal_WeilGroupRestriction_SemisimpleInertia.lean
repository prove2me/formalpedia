-- Prove2me | Definitions.hex_3b.hex_c9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_SemisimpleInertia
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_SemisimpleInertia
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T18:32:58.887487+00:00
-- url     : https://prove2.me/theorems/3bc91acf-f4f0-5af3-8b43-807acb26dd28
-- title:
--   Semisimple Inertia
-- statement:
--   Definitions and structural lemmas for Semisimple Inertia, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/SemisimpleInertia.lean

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_4e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialOfCountZero
import Definitions.hex_91.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnramifiedCharOfCuspidalSpherical
import Definitions.hex_9d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedRepTemperedParameter
import Definitions.hex_db.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsSumMultiplicityOne_ba179bc8104ed7c4
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_e1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BernsteinZelevinskyFinitenessHolds
import Definitions.hex_1c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZelevinskyGrothendieckPolynomialRingOfSegments
import Definitions.hex_bc.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankEquivariantFunctionalsCongr
import Definitions.hex_4f.hex_81.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_GrothendieckRingPolynomialOfSeg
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Pf1.CLGD.K
namespace SemisimpleInertia
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
end SemisimpleInertia
end PositivityTheory.Pf1.CLGD.K
end


