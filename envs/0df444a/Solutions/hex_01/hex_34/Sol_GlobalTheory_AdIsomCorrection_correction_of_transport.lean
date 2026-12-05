-- Prove2me | solution 1 for GlobalTheory.AdIsomCorrection.correction_of_transport
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:08:29.31209+00:00
-- url     : https://prove2.me/submissions/6dc587e1-4f21-46c5-9c82-91e933df909b

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_27.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CorrectionOfTransport
import Theorems.hex_e3.hex_4f.Thm_GlobalTheory_AdIsomCorrection_exists_finE
import Theorems.hex_d9.hex_d4.Thm_GlobalTheory_AdIsomCorrection_exists_unitary
import Theorems.hex_ee.hex_96.Thm_GlobalTheory_AdIsomCorrection_gram_mA
import Theorems.hex_16.hex_22.Thm_GlobalTheory_AdIsomCorrection_gram_of_form
import Theorems.hex_60.hex_60.Thm_GlobalTheory_AdIsomCorrection_hform_single
import Theorems.hex_00.hex_85.Thm_GlobalTheory_AdIsomCorrection_mA_id
import Theorems.hex_ce.hex_cb.Thm_GlobalTheory_AdIsomCorrection_mA_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl UA)
open Formalism.L2.Theta (GA GfC finHom frameMat)
open Formalism.IndefR.Lev (EAf finE)
open Formalism.IndefR.Datum (IsSelfDualC)
open Formalism.UG (cT hform)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdIsomCorrection
variable {D : D7}
theorem solution : ∀ D : D7, TransportSt D → CorrectionSt D := by
  intro D hT Y Y' io hio Λ Λ' hΛ hΛ' S hS n be be' hbe hbe'
  have hr : Y.rank = Y'.rank := by rw [← Y.rank_eq, ← Y'.rank_eq, io.finrank_eq]
  obtain ⟨⟨x, hx⟩, -⟩ := hT Y Y' hr Λ Λ' hΛ hΛ' S hS n be be' hbe hbe'
  obtain ⟨g, hg, hgx⟩ := exists_unitary (cjA D) (Y'.gram.map (inc D)) (Y.gram.map (inc D)) x
    (mA Y' Y io.toLinearMap) (mA Y Y' io.symm.toLinearMap)
    (by rw [mA_mul, LinearEquiv.comp_symm, mA_id]) (by rw [mA_mul, LinearEquiv.symm_comp, mA_id]) hx.1.1.2
    (gram_of_form _ _ _ _ fun i j => (hx.1.2 _ _).trans (hform_single _ _ i j)) (gram_mA Y Y' _ hio)
  obtain ⟨k, hk, e⟩ := exists_finE Y' g hg
  refine ⟨k, hk, ?_⟩
  rw [e, hgx]
  exact hx
