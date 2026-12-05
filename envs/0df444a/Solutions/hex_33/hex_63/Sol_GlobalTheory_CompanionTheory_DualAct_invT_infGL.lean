-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DualAct.invT_infGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T23:44:16.163981+00:00
-- url     : https://prove2.me/submissions/2a63af10-da66-46cb-bf75-0b4c1ceebbe4

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_2e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartStarInvT
import Theorems.hex_0f.hex_5b.Thm_GlobalTheory_CompanionTheory_DualAct_map_invT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec GlobalTheory.SmGL GlobalTheory.ThetaPull
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualAct
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.DualAct
theorem _root_.solution (y : GL (Fin a) (Cinf E)) :
    invT a (Ad E) (infGL E a y) = infGL E a (invT a (Cinf E) y) :=
  ga_ext (by rw [map_invT, pInf_infGL, pInf_infGL])
    (by rw [map_invT, pFin_infGL, pFin_infGL, map_one])
end GlobalTheory.CompanionTheory.DualAct
