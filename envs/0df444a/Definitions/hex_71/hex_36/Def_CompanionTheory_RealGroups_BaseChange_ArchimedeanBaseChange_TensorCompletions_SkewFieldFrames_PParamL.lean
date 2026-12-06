-- Prove2me | Definitions.hex_71.hex_36.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PParamL
-- name    : CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PParamL
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:52:23.729489+00:00
-- url     : https://prove2.me/theorems/71363bc3-126d-5b4f-b618-90d2d17d570c
-- title:
--   PParam L
-- statement:
--   Definitions and structural lemmas for PParam L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/BaseChange/ArchimedeanBaseChange/TensorCompletions/SkewFieldFrames/PParamL.lean

import Definitions.hex_24.hex_ca.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_TensorCompl
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_66.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalUnitAlmostAll
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT CompanionTheory.Rg.BcB.G3
open scoped Classical TensorProduct
namespace CompanionTheory.Rg.BcB.G3.FibL
section Generic
variable {G : Type} [Group G]
def twR (θ : G →* G) (x y : G) : Prop := ∃ g, y = g⁻¹ * x * θ g
def cls (θ : G →* G) (x : G) : TwCl θ := Quot.mk (twR θ) x
end Generic
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end CompanionTheory.Rg.BcB.G3.FibL
namespace CompanionTheory.Rg.BcB.G3.ParamLP
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end CompanionTheory.Rg.BcB.G3.ParamLP
namespace CompanionTheory.Rg.BcB.G3
end CompanionTheory.Rg.BcB.G3
end


