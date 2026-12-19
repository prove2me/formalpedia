-- Prove2me | solution 1 for GlobalTheory.HeightCounting.SerMove.Places.unrAt_xiTw_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T07:36:00.5784+00:00
-- url     : https://prove2.me/submissions/d70e63f0-6b18-40fb-a027-e30036badd10

import Mathlib
import Definitions.hex_32.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealMoveOfParts
import Definitions.hex_3b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EnlargedBaseLb2Transport
import Definitions.hex_57.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwistedDataOffBaseLevel
import Definitions.hex_58.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesTuplePlacesOverFixedCharacterPrime
import Theorems.hex_71.hex_88.Thm_GlobalTheory_HeightCounting_SerMove_Places_unrAt_mul_iff
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e2.hex_d3.Thm_GlobalTheory_BadShare_not_two_primes
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e8.hex_d0.Thm_GlobalTheory_LevelRamif_not_two_primes
import Theorems.hex_9f.hex_bc.Thm_GlobalTheory_RowEx_DatTw_not_two_primes
import Theorems.hex_5e.hex_38.Thm_GlobalTheory_Triple_Reading_Induces_resChar
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_66.hex_67.Thm_PI_UnitaryGroupMassFormula_UJClassMass_resChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
open GlobalTheory.HeightCounting.SerMove
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SerMove GlobalTheory.HeightCounting.SerMove.Places
namespace GlobalTheory.HeightCounting.SerMove.Places
theorem _root_.solution {B : Base} (T : TwDat B) (f : Top.Fr B.toPre) (v : B.places.Pl) {Q : HeightOneSpectrum (𝓞 B.host.E)}
    (hQ : OverDel (P := B.toPre) Q) : (T.xiTw f v).UnrAt Q ↔ (delAt f (B.places.resChar v)).UnrAt Q := by
  refine unrAt_mul_iff ?_
  by_contra h
  obtain ⟨-, hpr, -, hnot⟩ := (T.psi_tw v).2.2.2 Q h
  rcases hQ with hQ | hQ
  · by_cases e : Ideal.absNorm Q.asIdeal = B.host.pde
    · exact hnot (Or.inr (Or.inr (Or.inl e)))
    · exact GlobalTheory.RowEx.DatTw.not_two_primes Q.asIdeal hpr B.host.pde_prime e (Ideal.absNorm_mem _) hQ
  · by_cases e : Ideal.absNorm Q.asIdeal = B.host.pde'
    · exact hnot (Or.inr (Or.inr (Or.inr (Or.inl e))))
    · exact GlobalTheory.RowEx.DatTw.not_two_primes Q.asIdeal hpr B.host.pde'_prime e (Ideal.absNorm_mem _) hQ
end GlobalTheory.HeightCounting.SerMove.Places
