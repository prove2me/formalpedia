-- Prove2me | solution 1 for GlobalTheory.IsotPartVec.actM_of_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:18:44.724188+00:00
-- url     : https://prove2.me/submissions/2ae0eba0-573e-4940-ba17-42d414c2e1a1

import Mathlib
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotInDetectByEqvMap
import Definitions.hex_54.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonzeroLiftPartTypeGivesNonzeroTypeVector
import Theorems.hex_1a.hex_f1.Thm_Formalism_IndefR_principalLevelFrame_actM_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.IsotPartVec
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
namespace GlobalTheory.IsotPartVec
theorem _root_.solution {D : D7} {V : HSp D} {n : ℕ} {Sp : D.what₂.Tau → SPar}
    {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} (P : principalLevelFrame.RowPsi V n) (M : Mult.DSModel V Sp)
    {J : Set (GA D V)} {χ : GA D V → ℂ} {T : Mult.MMap M} (hT : T ∈ Mult.Mult θ M J χ)
    (κ : Formalism.AUTREP.GAf D.host.E n) (hκ : P.ψ κ ∈ J) : principalLevelFrame.actM P M κ T = χ (P.ψ κ) • T := by
  apply MultilinearMap.ext
  intro v
  funext g
  rw [principalLevelFrame.actM_apply, principalLevelFrame.mult_lev hT v _ hκ g]
  rfl
end GlobalTheory.IsotPartVec
