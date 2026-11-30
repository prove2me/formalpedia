-- Prove2me | Definitions.hex_89.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_BetaGenerators_BetaGeneratingOfSumBound
-- name    : Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_BetaGenerators_BetaGeneratingOfSumBound
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T15:34:12.464183+00:00
-- url     : https://prove2.me/theorems/896a2427-b7dd-5771-b58d-f68c4bd116c9
-- title:
--   Beta Generating Of Sum Bound
-- statement:
--   Definitions and structural lemmas for Beta Generating Of Sum Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/BetaGenerators/BetaGeneratingOfSumBound.lean

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_89.hex_fb.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_StaircaseDeterminants_AlternatingJacobiTrudiOfRelation
import Definitions.hex_6d.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_ProductCoefficients_ElementaryRelationOfGenerating
import Definitions.hex_3a.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_CauchyBinet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix Filter Topology GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
namespace PositivityTheory.RgJS
namespace BetaGeneratingBounds
variable {m k : ℕ}
def cE (α : Fin m → ℂ) (X : ℂ) (k : ℕ) (n : ℕ) (c : Fin k) : ℂ :=
  hZ ((n : ℤ) - (stair k c : ℕ)) α * X ^ (n - stair k c)
def ML (α : Fin m → ℂ) (b : Fin k → ℂ) (X : ℂ) (L : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i c => ∑ n ∈ range L, b i ^ n * cE α X k n c
def KL (k L : ℕ) : Finset (Fin k → ℕ) := (Fintype.piFinset fun _ => range L).filter fun l => ∀ t, l t + stair k t < L
def gF (α : Fin m → ℂ) (b : Fin k → ℂ) (X : ℂ) (l : Fin k → ℕ) : ℂ :=
  if Antitone l then jt α l * jt b l * X ^ (∑ j, l j) else 0
end BetaGeneratingBounds
end PositivityTheory.RgJS


