-- Prove2me | Definitions.hex_9a.hex_e0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsTateEpsUnramTwist
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsTateEpsUnramTwist
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:37.059424+00:00
-- url     : https://prove2.me/theorems/9ae03be4-2b68-5d9e-97bd-c74344df56ef
-- title:
--   Is Tate Eps Unram Twist
-- statement:
--   Definitions and structural lemmas for Is Tate Eps Unram Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/IsTateEpsUnramTwist.lean

import Mathlib
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Definitions.hex_1c.hex_6c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsLevelOne
import Definitions.hex_88.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecTransportFieldIso
import Definitions.hex_48.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerDegreeZero
import Definitions.hex_96.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilDeligneInductionPrincipleStatement
import Definitions.hex_ca.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InducedRepresentationCharacterStatement
import Definitions.hex_76.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilDeligneOfFiniteImageStatement
import Definitions.hex_11.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultiplicativeVirtualCharacterStatement
import Definitions.hex_ca.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocalExtensionOfFiniteIndexWeilSubgroupStatement
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupRestriction
import Definitions.hex_8b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinExistsHolds
import Definitions.hex_19.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilDeligneSumTwistCompat
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Whittaker
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
section Loc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Loc
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
section WDLemmas
end WDLemmas
def TwPow (ε : EpsFamily A) (a : Weil h →* (w.adicCompletion E)ˣ) (ha : IsLocalArtin h a)
    (ψ : AddChar (w.adicCompletion E) Circle) (ϖ : (w.adicCompletion E)ˣ) (x : WD h) : Prop :=
  ∃ j : ℤ, ∀ χ : {μ : (w.adicCompletion E)ˣ →* ℂˣ // IsUnram μ},
    ε E w h ψ (x.lpTwist (χ.1.comp a) (ha.smooth (isSmoothChar_of_isUnram χ.2))) = χ.1 ϖ ^ j * ε E w h ψ x
end PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
end


