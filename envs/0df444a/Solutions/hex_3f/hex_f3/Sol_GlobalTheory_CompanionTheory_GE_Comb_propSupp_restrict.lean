-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Comb.propSupp_restrict
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:39:51.463134+00:00
-- url     : https://prove2.me/submissions/cdd7521c-e663-42c7-a132-d919549ef45d

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_d7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectPullbackSections
import Definitions.hex_e0.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecsMapArrow
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_ef.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesSubobjectStatement
import Definitions.hex_27.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperInfIdealSheavesStatement
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
import Theorems.hex_bb.hex_70.Thm_GlobalTheory_CompanionTheory_GE_Comb_qc_restrict
import Theorems.hex_bc.hex_4e.Thm_GlobalTheory_CompanionTheory_GE_Comb_secs_eq_univ_of_supportedIn
import Theorems.hex_34.hex_8f.Thm_GlobalTheory_CompanionTheory_GE_Comb_secs_mono
import Theorems.hex_fa.hex_7a.Thm_GlobalTheory_CompanionTheory_GE_Comb_secs_sys_univ
import Theorems.hex_82.hex_76.Thm_GlobalTheory_CompanionTheory_GE_Comb_supportedIn_of_secs_eq_univ
import Theorems.hex_88.hex_22.Thm_GlobalTheory_CompanionTheory_GE_secs_pullback_arrow
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Comb
noncomputable section
variable {X : Scheme.{0}} {E : X.Modules}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [X.Over (Spec (.of A))]
variable {I} {S : ℕ → Subobject E}
variable {D : Subobject E}
theorem solution (hS : ClosedSys I E S) (hE : E.IsQuasicoherent) (hD : QC D)
    (hP : PropSupp A (S 0)) (c : ℕ) : PropSupp A (restrictSys I D S c 0) := by
  obtain ⟨T, hT, hsupp⟩ := hP
  refine ⟨T, hT, supportedIn_of_secs_eq_univ hD (qc_restrict hS hE hD c 0) fun U hU hd => ?_⟩
  have h := secs_sys_univ hS hE hU (secs_eq_univ_of_supportedIn hE (hS.qcoh 0) hsupp hU hd) (0 + c)
  refine Set.eq_univ_of_forall fun x => secs_mono le_sup_left U ?_
  rw [GlobalTheory.CompanionTheory.GE.secs_pullback_arrow]
  change D.arrow.app U x ∈ secs (S (0 + c)) U
  rw [h]
  trivial
