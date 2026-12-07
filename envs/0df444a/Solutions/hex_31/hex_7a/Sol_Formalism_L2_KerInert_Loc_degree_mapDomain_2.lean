-- Prove2me | solution 2 for Formalism.L2.KerInert.Loc.degree_mapDomain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:47:25.124078+00:00
-- url     : https://prove2.me/submissions/0d81cd98-6247-4ee8-a704-1cf3addea80b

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
theorem solution (f : κ → ι) (n : κ →₀ ℕ) : (n.mapDomain f).degree = n.degree := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
