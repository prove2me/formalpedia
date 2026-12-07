-- Prove2me | Definitions.hex_74.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiUnipotentTrivialOnLevel
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiUnipotentTrivialOnLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T21:17:59.512485+00:00
-- url     : https://prove2.me/theorems/74f0cccd-f01b-5380-a2dd-7832889d511f
-- title:
--   Psi Unipotent Trivial On Level
-- statement:
--   Definitions and structural lemmas for Psi Unipotent Trivial On Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PsiUnipotentTrivialOnLevel.lean

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_03.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FstACoordOfInfPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.FinPl GlobalTheory.FinPlLoc Filter Topology
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FinPl.PsiUnit
variable {D : D7}
end GlobalTheory.FinPl.PsiUnit
end


