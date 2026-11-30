-- Prove2me | solution 1 for GlobalTheory.T.length_integral_cocycles_rational_coboundaries_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:10:52.372497+00:00
-- url     : https://prove2.me/submissions/73ea4c53-0b04-4206-b5f0-586bb56f0de6

import Mathlib
import Definitions.hex_f8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthIntegralCocyclesRationalCoboundariesLe
import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_56.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthIntegralCocyclesRationalCoboundariesLeStatement
import Theorems.hex_da.hex_7d.Thm_GlobalTheory_cocycle_bound_length_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G : Type} [Group G] {LL : Type} [Field LL] {O : Type} [CommRing O] [Algebra O LL] {V : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V] {ρ : Representation LL G V} (L : Lattice (O := O) ρ) (Z : Submodule O (G → V)), (∀ c ∈ Z, ∀ g, c g ∈ L.T) → Module.length O (↥(Z ⊓ (B1 ρ).restrictScalars O) ⧸ (latticeCoboundaries L).comap (Z ⊓ (B1 ρ).restrictScalars O).subtype) ≤ Module.length O ↥(Representation.invariants (repD L)) := by
  first | exact @GlobalTheory.cocycle_bound_length_le | exact GlobalTheory.cocycle_bound_length_le | (intros; apply GlobalTheory.cocycle_bound_length_le <;> assumption)
end _root_.GlobalTheory.T
