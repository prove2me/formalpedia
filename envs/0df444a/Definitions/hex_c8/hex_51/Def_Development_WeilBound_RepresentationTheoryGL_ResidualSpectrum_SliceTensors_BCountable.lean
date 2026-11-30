-- Prove2me | Definitions.hex_c8.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_BCountable
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_BCountable
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:10.664828+00:00
-- url     : https://prove2.me/theorems/c8515a82-cf96-5a6f-b3b1-d861c0e3562e
-- title:
--   BCountable
-- statement:
--   Definitions and structural lemmas for BCountable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/BCountable.lean

import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set
open scoped NumberField.AdeleRing
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
namespace PositivityTheory.Rg.Rs.SliceClasses
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
section Box
variable {ι : Type} [Fintype ι]
variable (K ι) in

def B_lat : AddSubgroup (ι → 𝔸[K]) := (AddMonoidHom.compLeft (algebraMap K 𝔸[K]).toAddMonoidHom ι).range
instance B_countable : Countable (B_lat K ι) := by
  have := GroundTheory.Global.countable_numberField K
  have e : (B_lat K ι : Set (ι → 𝔸[K])) =
      Set.range (AddMonoidHom.compLeft (algebraMap K 𝔸[K]).toAddMonoidHom ι) := AddMonoidHom.coe_range _
  have hc : (B_lat K ι : Set (ι → 𝔸[K])).Countable := e ▸ Set.countable_range _
  exact hc.to_subtype
end Box
section Fubini
variable {ι : Type} [Fintype ι]
end Fubini
end PositivityTheory.Rg.Rs.SliceClasses
end


