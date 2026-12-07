-- Prove2me | solution 2 for Formalism.L2.KerInert.Loc.resV_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:12:59.095005+00:00
-- url     : https://prove2.me/submissions/8eaf06a8-10f4-4b01-9cac-4e6b7465042e

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Loc
variable {ι κ R : Type} [CommRing R]
theorem solution {S : Type} [CommRing S] (f : κ → ι) (φ : R →+* S) (a : MvPowerSeries ι R) :
    resV f (MvPowerSeries.map φ a) = MvPowerSeries.map φ (resV f a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
