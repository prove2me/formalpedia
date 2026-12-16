-- Prove2me | solution 1 for GlobalTheory.LocM.Check.isEmpty_gIso_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:00:29.782908+00:00
-- url     : https://prove2.me/submissions/6b7713b4-da3a-48b5-bf19-40d34e8b6f96

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperToroidalModelStructureMap
import Definitions.hex_ed.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HomShInvOfGIso
import Theorems.hex_a4.hex_82.Thm_GlobalTheory_LocM_Check_zeroSh_isZero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_49.hex_9d.Thm_GlobalTheory_LocM_SharedLaws_lawSt
import Theorems.hex_14.hex_4d.Thm_GlobalTheory_VB_IsVB_rank_unique
import Theorems.hex_9b.hex_21.Thm_GlobalTheory_VB_isVB_zero_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.BoundaryLocalData GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Check
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}
namespace GlobalTheory.LocM.Check
theorem _root_.solution (ct : At S κ p) (Z : ct.Mdl) (F : ct.Sh Z) : IsEmpty (ct.GIso (zeroSh ct Z) F) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨η⟩ := (SharedLaws.lawSt D A N j S κ p ct).genNe Z
  haveI : Nonempty Z.X := ⟨η.1⟩
  have h0 : GlobalTheory.VB.IsVB (zeroSh ct Z).toMod 0 := GlobalTheory.VB.isVB_zero_iff.2 (zeroSh_isZero ct Z)
  exact absurd (GlobalTheory.VB.IsVB.rank_unique h0 φ.isInv_left) zero_ne_one
end GlobalTheory.LocM.Check
