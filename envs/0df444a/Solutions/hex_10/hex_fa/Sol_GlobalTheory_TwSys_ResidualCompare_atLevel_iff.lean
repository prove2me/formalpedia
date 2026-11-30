-- Prove2me | solution 1 for GlobalTheory.TwSys.ResidualCompare.atLevel_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:53:04.768409+00:00
-- url     : https://prove2.me/submissions/1688ccd0-d6e4-4157-931a-55d552010ec7

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualBoundAdmissible
import Definitions.hex_d2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBoundOfBoundOnSets
import Theorems.hex_97.hex_89.Thm_P2M_GlobalTheory_TwSys_ResidualCompare_atLevel__of_atLevel__814b1a81ae09
import Theorems.hex_a4.hex_90.Thm_P2M_GlobalTheory_TwSys_ResidualCompare_atLevel__of_atLevel__89d9968f03de

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open GlobalTheory.IndefiniteRowSideFullHecke.ResidualBoundAdmissible
open GlobalTheory GlobalTheory.TwSys GlobalTheory.TwSys.ResidualCompare
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (bkP : BKPh X)
namespace GlobalTheory.TwSys.ResidualCompare
theorem _root_.solution (i : X.Tw) (T : Set (X.Sig i)) (R n : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    AtLevel₁ bkP i T R n M ↔ AtLevel₂ bkP i T R n M :=
  ⟨atLevel₂_of_atLevel₁ bkP hM, atLevel₁_of_atLevel₂ bkP⟩
end GlobalTheory.TwSys.ResidualCompare
