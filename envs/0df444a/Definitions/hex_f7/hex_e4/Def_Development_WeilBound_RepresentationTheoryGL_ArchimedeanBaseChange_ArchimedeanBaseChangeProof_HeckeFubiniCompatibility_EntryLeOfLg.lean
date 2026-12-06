-- Prove2me | Definitions.hex_f7.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_EntryLeOfLg
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_EntryLeOfLg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:34:16.526574+00:00
-- url     : https://prove2.me/theorems/f7e4c603-0aeb-5a39-9f48-01140f9844a5
-- title:
--   Entry Le Of Lg
-- statement:
--   Definitions and structural lemmas for Entry Le Of Lg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/EntryLeOfLg.lean

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open scoped Classical
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
namespace PositivityTheory.Rg.BcB.CG
namespace PMul
section Loc
variable {n : ℕ}
section Nrm
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Nrm
end Loc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b n : ℕ}
def fA {M : Mods E n} (k k' : Kers M) (i j m : IxA M) (y : GA E n) (v : InfinitePlace E) (x : G n) : ℂ :=
  ent (M v) (k v x.val) (i v) (m v) * ent (M v) (k' v (x⁻¹ * gInf v y).val) (m v) (j v)
end PMul
end PositivityTheory.Rg.BcB.CG


