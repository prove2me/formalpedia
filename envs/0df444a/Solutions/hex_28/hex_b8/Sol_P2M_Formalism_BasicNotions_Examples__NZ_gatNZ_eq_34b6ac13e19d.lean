-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_gatNZ_eq_34b6ac13e19d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:54:12.263428+00:00
-- url     : https://prove2.me/submissions/d46c4879-2f21-481b-8698-b4dc33be0649

import Definitions.hex_3a.hex_f8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevL
import Definitions.hex_e6.hex_22.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColA
import Definitions.hex_b6.hex_61.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField Formalism.MainNotions.Inhab
variable {R : Ranks} {H : Host R} {p : ℕ}
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (S : Served H p) (T : Set ↥(R.Psi)) (r : ℕ) (lam : ↥(R.Psi) → DomWeight (R.N 0))
    (comp : Type) [Fintype comp] [DecidableEq comp] (e : ℕ) :
    haveI : Fact p.Prime := ⟨S.prime⟩
    haveI := charZero_Kn S
    (gatNZ S T r lam comp e).M = (gatC (placesOf S T r lam) (p_ne_Kn S) comp).M := rfl
end Formalism.BasicNotions.Examples₂.NZ
