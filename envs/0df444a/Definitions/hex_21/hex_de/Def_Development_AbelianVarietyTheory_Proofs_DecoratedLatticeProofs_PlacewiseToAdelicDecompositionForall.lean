-- Prove2me | Definitions.hex_21.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlacewiseToAdelicDecompositionForall
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlacewiseToAdelicDecompositionForall
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T01:07:00.527825+00:00
-- url     : https://prove2.me/theorems/21de2ed8-1bef-5425-87aa-f882462fdb6d
-- title:
--   Placewise To Adelic Decomposition Forall
-- statement:
--   Definitions and structural lemmas for Placewise To Adelic Decomposition Forall, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PlacewiseToAdelicDecompositionForall.lean

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_e6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacuaStatement
import Definitions.hex_c0.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualImageAdelicPointWittCoreStatement
import Definitions.hex_cb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticesAgreeAlmostEverywhereStatement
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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FinPl.PlacesAdeles
variable {D : D7}
end GlobalTheory.FinPl.PlacesAdeles
namespace GlobalTheory.FinPl
end GlobalTheory.FinPl


