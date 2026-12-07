-- Prove2me | Definitions.hex_43.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_AbsoluteCharacterNorms_UnitExponentHolds
-- name    : Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_AbsoluteCharacterNorms_UnitExponentHolds
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T21:22:56.281817+00:00
-- url     : https://prove2.me/theorems/439745c3-99cf-57da-843b-1dee802b6043
-- title:
--   Unit Exponent Holds
-- statement:
--   Definitions and structural lemmas for Unit Exponent Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/AbsoluteCharacterNorms/UnitExponentHolds.lean

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep Matrix
namespace PositivityTheory.RgJS
namespace UnitExponent
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
def nu (E : Type) [Field E] [NumberField E] (s : ℝ) : HChar E :=
  ⟨(GlobalTheory.Mem.Chr.CharModel.absChar E s).1, (GlobalTheory.Mem.Chr.CharModel.absChar E s).2⟩
def zc (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (t : ℝ) :=
  infId E (expU fun _ : InfinitePlace E => (t : ℂ))
end UnitExponent
end PositivityTheory.RgJS


