-- Prove2me | solution 1 for CompanionTheory.D.gk.Rec.dsigW_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:32:10.569306+00:00
-- url     : https://prove2.me/submissions/85fd11d3-6144-45c8-8b04-e8461bb69131

import Definitions.hex_eb.hex_25.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_HasDerivAtMatrixExpZero
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_52.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_BesselSplit
import Definitions.hex_cc.hex_63.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_SmoothIrreducibility_SmoothVectorsIrreducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.Rec
open CompanionTheory.D.Upq.Sm
namespace CompanionTheory.D.gk.Rec
theorem _root_.solution {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Mat (2 * r + k + 1) → (H →L[ℂ] H)) (W : List (Mat (2 * r + k + 1))) (v : H) :
    Formalism.MainNotions.S.dsigW (k := k) (r := r) σ W v = PI.UpqRep.dsigW (k := k) (r := r) σ W v := by
  induction W with
  | nil => rfl
  | cons X W ih =>
    show Formalism.MainNotions.S.dsig (k := k) (r := r) σ X (Formalism.MainNotions.S.dsigW (k := k) (r := r) σ W v) = _
    rw [ih]
    rfl
end CompanionTheory.D.gk.Rec
