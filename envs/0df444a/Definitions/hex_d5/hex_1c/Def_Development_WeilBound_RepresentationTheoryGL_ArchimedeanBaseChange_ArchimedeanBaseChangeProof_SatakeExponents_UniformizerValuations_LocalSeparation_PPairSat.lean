-- Prove2me | Definitions.hex_d5.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_PPairSat
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_PPairSat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:21:36.341806+00:00
-- url     : https://prove2.me/theorems/d51c38f7-6607-5f1b-a010-e11af1214552
-- title:
--   PPair Sat
-- statement:
--   Definitions and structural lemmas for PPair Sat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalSeparation/PPairSat.lean

import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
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
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.BcB.F.RS
section Gen
variable {G₁ G₂ V : Type} [Group G₁] [Group G₂] [AddCommGroup V] [Module ℂ V]
end Gen
section Pair
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
def pairSatEvA (y : GA E b) : (H E a b → ℂ) →ₗ[ℂ] (GA E a → ℂ) := LinearMap.funLeft ℂ ℂ fun x : GA E a => ((x, y) : H E a b)
def pairSatEvB (x : GA E a) : (H E a b → ℂ) →ₗ[ℂ] (GA E b → ℂ) := LinearMap.funLeft ℂ ℂ fun y : GA E b => ((x, y) : H E a b)
end Pair
end PositivityTheory.Rg.BcB.F.RS


