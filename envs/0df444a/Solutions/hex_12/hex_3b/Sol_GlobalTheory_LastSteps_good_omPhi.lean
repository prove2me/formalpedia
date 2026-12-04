-- Prove2me | solution 1 for GlobalTheory.LastSteps.good_omPhi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:37:25.963879+00:00
-- url     : https://prove2.me/submissions/5f994790-23fd-4f19-ba37-3f53a342c62e

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_e5.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainDataGuarded
import Definitions.hex_90.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousOfInvariant
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastTwoStepsGuarded
import Theorems.hex_59.hex_91.Thm_GlobalTheory_LastSteps_good_PhiG
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_LastSteps_good_PhiGS
import Theorems.hex_c4.hex_a3.Thm_GlobalTheory_LastSteps_good_om


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
namespace GlobalTheory.LastSteps
theorem _root_.solution {m2 : ℕ} (hm : R.m = m2 + 2) (P : rowSG Pr sel mu) (hP : P.1 ∈ Pr.vGs) {hal : AutY X R m2}
    (hh : hal ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) m2 P.1)) :
    Good P.1 (homS (LocE.lamY P.1 (qOf P.1) (R.N m2) (cOf R m2) fun i => i + 1)
      (LocE.lamY P.1 (qOf P.1) (R.N (m2 + 1)) (cOf R (m2 + 1)) fun i => i + 1)) (omPhi Ch sel mu cst m2 P hal 1) := by
  have h1 : R.k ≤ R.N m2 := Nat.le_add_right _ _
  have h2 : R.k ≤ R.N (m2 + 1) := Nat.le_add_right _ _
  have h3 : R.r + (m2 + 1 - 1) * R.t = R.N m2 + cOf R m2 := by
    unfold Ranks.r Ranks.N cOf
    rw [hm, Nat.add_sub_cancel, mul_add m2]
    omega
  have h4 : R.N m2 + cOf R m2 ≤ R.N (m2 + 1) + cOf R (m2 + 1) := by
    unfold Ranks.N cOf
    rw [hm, add_mul m2]
    omega
  unfold lamYat at hh
  rw [if_pos hP] at hh
  refine good_om ?_ _ _ _ hh
  unfold PhiAt
  rw [if_pos hP]
  split_ifs
  · exact good_PhiGS _ _ h1 h2 h3 h4
  · exact good_PhiG _ _ h1 h2 h3 h4
end GlobalTheory.LastSteps
