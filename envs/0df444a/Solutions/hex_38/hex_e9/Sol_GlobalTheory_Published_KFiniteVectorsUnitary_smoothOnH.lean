-- Prove2me | solution 1 for GlobalTheory.Published.KFiniteVectorsUnitary.smoothOnH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:31:58.906853+00:00
-- url     : https://prove2.me/submissions/0c07b222-c25b-43a2-b7ed-014a25433d42

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsKStableOnKFiniteVectors
import Definitions.hex_d8.hex_14.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsIrrKSubOfIsKTypeOf
import Theorems.hex_e5.hex_55.Thm_GlobalTheory_Published_KFiniteVectorsUnitary_analytic
import Theorems.hex_50.hex_b3.Thm_GlobalTheory_Published_AnalyticOnUJ_smoothOnH
import Theorems.hex_48.hex_c1.Thm_GlobalTheory_Published_HarishChandraModules_analytic
import Theorems.hex_61.hex_26.Thm_GlobalTheory_Published_HarishChandraModules_smoothOnH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.REAL (Jm Kset inG)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsKFin IsKStableOn IsKTypeOf IsDS lowKSub UJset)
open Formalism.L2.Theta (SmoothVec dRep)
open GlobalTheory GlobalTheory.Published
open GlobalTheory.KFinVec
open GlobalTheory.Published.KFiniteVectorsUnitary
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.Published.KFiniteVectorsUnitary
theorem _root_.solution [CompleteSpace H] (h : KFiniteVectorsUnitary) (hU : IsURepOn (UJset ε) σ)
    (hI : IsIrredOn (UJset ε) σ) {v : H} (hv : IsKFin ε σ v) :
    Formalism.QuantumDeterminants.SmoothOnH (Jm ε) fun g => σ g v :=
  (h.analytic hU hI hv).smoothOnH
end GlobalTheory.Published.KFiniteVectorsUnitary
