-- Prove2me | Definitions.hex_6f.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_UniqPlugPl
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_UniqPlugPl
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T20:54:26.891231+00:00
-- url     : https://prove2.me/theorems/6f263ffc-f4fa-5629-b0f7-73a7ede3ec3e
-- title:
--   Uniq Plug Pl
-- statement:
--   Definitions and structural lemmas for Uniq Plug Pl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/UniqPlugPl.lean

import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
  IsDedekindDomain NumberField Topology Filter Formalism.IndefR.Fin.U1
namespace Formalism.IndefR.Fin.Refl
variable {F : Type} [Field F] [NumberField F]
def piF (v : HeightOneSpectrum (𝓞 F)) : AF F →+* v.adicCompletion F where
  toFun a := a.2 v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
def piI (w : InfinitePlace F) : AF F →+* w.Completion where
  toFun a := a.1 w
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
def jF (v : HeightOneSpectrum (𝓞 F)) (y : v.adicCompletion F) : AF F := pairA F 0 (single v y)
open Classical in

def jI (w : InfinitePlace F) (y : w.Completion) : AF F :=
  pairA F (Pi.single w y : ∀ w : InfinitePlace F, w.Completion) 0
def etaS (S : Finset (HeightOneSpectrum (𝓞 F))) : AF F := ∑ w : InfinitePlace F, jI w 1 + ∑ v ∈ S, jF v 1
end Formalism.IndefR.Fin.Refl
end


