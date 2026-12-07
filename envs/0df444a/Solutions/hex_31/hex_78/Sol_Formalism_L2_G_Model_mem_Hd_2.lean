-- Prove2me | solution 2 for Formalism.L2.G.Model.mem_Hd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:47:31.651482+00:00
-- url     : https://prove2.me/submissions/db8910cd-2109-4ebf-86f4-52e95b4c6d29

import Definitions.hex_73.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_Letter
import Definitions.hex_95.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
theorem solution {R : Type} [CommRing R] {k d : ℕ} {P : MvPolynomial (Fin k) R} :
    P ∈ Hd R k d ↔ ∀ μ ∈ P.support, ∑ c, μ c = d := by 
  exact Iff.rfl
