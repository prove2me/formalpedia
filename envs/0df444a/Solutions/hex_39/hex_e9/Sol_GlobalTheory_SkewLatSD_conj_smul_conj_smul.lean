-- Prove2me | solution 1 for GlobalTheory.SkewLatSD.conj_smul_conj_smul
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T21:09:36.913239+00:00
-- url     : https://prove2.me/submissions/e7001773-d1fc-4add-9294-f869a3156543

import Mathlib
import Definitions.hex_e8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitInert
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Definitions.hex_92.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualSkewIdealLatticeIsSelfDual
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_79.hex_52.Thm_GlobalTheory_FunObj_NormUniq_conj_smul_conj_smul
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_d8.hex_4d.Thm_GlobalTheory_SkewLatSelfDual_conj_smul_conj_smul
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField Polynomial
open scoped Pointwise nonZeroDivisors
open Formalism.L2.Host (HChar embTau)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
noncomputable section
open GlobalTheory GlobalTheory.SkewLatSD
variable (D : D7)
local notation "FI" => FractionalIdeal (𝓞 D.host.E)⁰ D.host.E
theorem solution (I : Ideal (𝓞 D.host.E)) : D.host.conj • D.host.conj • I = I := by
  first
    | exact GlobalTheory.FunObj.NormUniq.conj_smul_conj_smul
    | exact GlobalTheory.FunObj.NormUniq.conj_smul_conj_smul _
    | (apply GlobalTheory.FunObj.NormUniq.conj_smul_conj_smul <;> assumption)
    | simpa using GlobalTheory.FunObj.NormUniq.conj_smul_conj_smul
