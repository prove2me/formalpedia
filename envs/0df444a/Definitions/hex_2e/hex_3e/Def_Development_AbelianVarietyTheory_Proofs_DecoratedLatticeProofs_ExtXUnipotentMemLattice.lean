-- Prove2me | Definitions.hex_2e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtXUnipotentMemLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtXUnipotentMemLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T21:18:32.2387+00:00
-- url     : https://prove2.me/theorems/2e3edfbc-7682-5707-b9b9-9d057a29dc49
-- title:
--   Ext XUnipotent Mem Lattice
-- statement:
--   Definitions and structural lemmas for Ext XUnipotent Mem Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExtXUnipotentMemLattice.lean

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.FinPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped TensorProduct
open GlobalTheory.FinPlLoc
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace GlobalTheory.FinPl.LeviKeep
variable {D : D7}
def mulAA (S : HSp D) (L : Lat S) : Lat S :=
  (D.host.AA : Submodule (𝓞 D.host.E) D.host.E) • L
end GlobalTheory.FinPl.LeviKeep


