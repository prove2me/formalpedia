-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.Dl_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:41:52.30608+00:00
-- url     : https://prove2.me/submissions/bfbdef13-596e-4ebb-b3e2-848a7524cbfc

import Mathlib
import Definitions.hex_23.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IntegralityIffAwayAtD
import Definitions.hex_0b.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DlAppendSingle
import Theorems.hex_a2.hex_8f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_der_add
import Theorems.hex_24.hex_4b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_Dl_cons
import Theorems.hex_db.hex_95.Thm_Formalism_L2_Th1_A_QuadraticFlow_der_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {D : D7} {N N' : ℕ} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
local notation "Ser" => MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
theorem _root_.solution (l : List (Matrix (Fin N') (Fin N) D.host.E)) (F G : Ser) :
    Dl lam l (F + G) = Dl lam l F + Dl lam l G := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Dl_cons, Dl_cons, Dl_cons, ih, der_add]
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
