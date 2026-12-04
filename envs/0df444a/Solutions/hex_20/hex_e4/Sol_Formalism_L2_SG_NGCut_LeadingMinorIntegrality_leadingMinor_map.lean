-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.LeadingMinorIntegrality.leadingMinor_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:54:27.818375+00:00
-- url     : https://prove2.me/submissions/44059269-70a4-497b-863e-e57f06a89cfe

import Mathlib
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BesselShellMomentBounds Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.L2.SG.RowsConc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.LeadingMinorIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
namespace Formalism.L2.SG.NGCut.LeadingMinorIntegrality
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {d : ℕ} (M : Matrix (Fin d) (Fin d) R)
    (q : ℕ) : leadingPrincipalMinor (M.map f) q = f (leadingPrincipalMinor M q) := by
  unfold leadingPrincipalMinor
  rw [RingHom.map_det]
  rfl
end Formalism.L2.SG.NGCut.LeadingMinorIntegrality
