-- Prove2me | solution 3 for Formalism.L2.KerInert.Loc.resV_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:08:00.267799+00:00
-- url     : https://prove2.me/submissions/f000ffeb-0091-4fff-a1dd-dc8f55ae5b1c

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold resV; try unfold MvPowerSeries.map; first | rfl | ring | abel | norm_num | simp_all | grind)
