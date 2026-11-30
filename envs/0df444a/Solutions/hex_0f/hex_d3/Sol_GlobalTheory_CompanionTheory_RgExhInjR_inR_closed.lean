-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhInjR.inR_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:55:06.381238+00:00
-- url     : https://prove2.me/submissions/b367f7b1-7f47-4127-8fa4-36ba9d978749

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_17.hex_e2.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_FilterAll
import Definitions.hex_de.hex_c8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_KoszulDifferentialAnticommutator
import Definitions.hex_98.hex_2b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_WtProj
import Definitions.hex_d5.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InjROfVanKG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhInjR
open CompanionTheory.D.LK CompanionTheory.D.LK.Car CompanionTheory.RgExh.U
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KRel KUnit)
open PI.UpqRep (rhoC)
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.RgExhInjR
theorem _root_.solution {ε : Fin n → Bool} {lev : Fin n → ℕ} (hm : Monotone lev) (i j k : Pos n) (e1 : i.1.2 = j.1.1)
    (e2 : k.1.1 = i.1.1) (e3 : k.1.2 = j.1.2) (hi : inR ε lev i) (hj : inR ε lev j) : inR ε lev k := by
  have m1 : lev i.1.1 ≤ lev i.1.2 := hm i.2.le
  have m2 : lev j.1.1 ≤ lev j.1.2 := hm j.2.le
  have m3 : lev i.1.2 = lev j.1.1 := congrArg lev e1
  rcases hi with hi | hi
  · rcases hj with hj | hj
    · left
      show ε k.1.1 = ε k.1.2
      rw [e2, e3, hi, e1]
      exact hj
    · right
      show lev k.1.1 < lev k.1.2
      rw [e2, e3]
      omega
  · right
    show lev k.1.1 < lev k.1.2
    rw [e2, e3]
    rcases hj with hj | hj <;> omega
end GlobalTheory.CompanionTheory.RgExhInjR
