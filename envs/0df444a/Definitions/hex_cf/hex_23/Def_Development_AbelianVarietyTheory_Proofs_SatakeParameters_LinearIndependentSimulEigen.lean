-- Prove2me | Definitions.hex_cf.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinearIndependentSimulEigen
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinearIndependentSimulEigen
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:52:24.009283+00:00
-- url     : https://prove2.me/theorems/cf23365f-8633-5d10-b3e0-3e83c92abcc4
-- title:
--   Linear Independent Simul Eigen
-- statement:
--   Definitions and structural lemmas for Linear Independent Simul Eigen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LinearIndependentSimulEigen.lean

import Mathlib
import Definitions.hex_97.hex_fe.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_ClosedAtLConclusionOfMem
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_58.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DefiniteUnitaryRationalHeckeCommuteComplexAutomoStatement
import Definitions.hex_3b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjugatesAutomorphicFormSpanFiniteDimensionalStatement
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAutomorphismOrbitMemFiniteExtensionPadicStatement
import Definitions.hex_1a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsConjIsAutFormU
import Definitions.hex_de.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DefiniteUnitaryRealApproxAndFiniteInfiniteSplit
import Definitions.hex_3a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinearIndependentJointEigenvectors
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong
open scoped Pointwise
noncomputable section
namespace GlobalTheory.Cong
def opLin {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Γ V) (f : Γ →₀ ℂ) :
    V →ₗ[ℂ] V :=
  f.sum fun g c => c • ρ g
end GlobalTheory.Cong


