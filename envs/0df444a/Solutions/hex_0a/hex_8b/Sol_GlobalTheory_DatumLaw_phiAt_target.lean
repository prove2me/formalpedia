-- Prove2me | solution 1 for GlobalTheory.DatumLaw.phiAt_target
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:44:19.230282+00:00
-- url     : https://prove2.me/submissions/d7fddb9d-b0e0-46f7-bda6-1acb3fc9749f

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Theorems.hex_65.hex_02.Thm_GlobalTheory_DatumLaw_levG_of_JG
import Theorems.hex_39.hex_71.Thm_GlobalTheory_DatumLaw_levG_of_JGsym
import Theorems.hex_f9.hex_e5.Thm_GlobalTheory_DatumLaw_phiGS_eq
import Theorems.hex_cd.hex_74.Thm_GlobalTheory_DatumLaw_lamGv_eq
import Theorems.hex_81.hex_59.Thm_GlobalTheory_DatumLaw_phiG_eq
import Theorems.hex_4f.hex_24.Thm_GlobalTheory_DatumLaw_phiM_target
import Theorems.hex_2b.hex_ea.Thm_GlobalTheory_DatumLaw_phiQ_target
import Theorems.hex_f8.hex_c4.Thm_GlobalTheory_DatumLaw_ranks
import Theorems.hex_13.hex_f3.Thm_GlobalTheory_DatumLaw_isUnit_det
import Theorems.hex_de.hex_5f.Thm_GlobalTheory_LastSteps_locChar_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu))
namespace GlobalTheory.DatumLaw
theorem _root_.solution (sharp : Bool) {i : ℕ} (hi : i + 2 ≤ R.m) (P : rowSG Pr sel mu) {g : AutY X R (i + 1)}
    (hg : g ∈ Jat (Pr := Pr) sharp (i + 1) P.1) (x : HomE X.E (R.N i + cOf R i) (R.N (i + 1) + cOf R (i + 1))) :
    PhiAt Ch mu sharp i P.1 (g.toLinearMap ∘ₗ x) * muAt Ch sel mu cst i P ((LinearEquiv.det g : X.Eˣ) : X.E) =
      lamRow Ch mu sharp (i + 1) P.1 g.toLinearMap * PhiAt Ch mu sharp i P.1 x := by
  obtain ⟨a1, a2, a3, a4⟩ := ranks R (j := i) (by omega)
  obtain ⟨b1, b2, b3, -⟩ := ranks R (j := i + 1) (by omega)
  rw [add_mul, one_mul, ← add_assoc] at b1
  unfold muAt
  rw [LastSteps.locChar_unit _ _ (isUnit_det hg)]
  unfold Jat at hg
  unfold PhiAt lamRow
  split_ifs at hg ⊢
  · rw [phiGS_eq]
    exact phiM_target _ _ (by omega) (by omega) b1 _ inf_le_left
      (fun g hg => levG_of_JGsym (by omega) a4 (by omega) hg) hg x
  · rw [phiG_eq, lamGB, lamGv_eq]
    exact phiM_target _ _ (by omega) (by omega) b1 _ inf_le_left
      (fun g hg => levG_of_JG (by omega) (by omega) hg) hg x
  · exact phiQ_target _ (by omega) b2 b3 (by omega) hg x
end GlobalTheory.DatumLaw
