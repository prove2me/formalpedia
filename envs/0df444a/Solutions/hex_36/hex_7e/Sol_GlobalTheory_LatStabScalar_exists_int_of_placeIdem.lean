-- Prove2me | solution 1 for GlobalTheory.LatStabScalar.exists_int_of_placeIdem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:35:53.774868+00:00
-- url     : https://prove2.me/submissions/07a0ae09-ddd9-47c1-89ab-dafb9ef9b78b

import Mathlib
import Definitions.hex_83.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsClasses
import Definitions.hex_bd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsEqSum
import Definitions.hex_81.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovFn
import Definitions.hex_aa.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetIdlVal
import Definitions.hex_8f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeStabilizerVacuumEqDetCharSmul
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_37.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsLocalVacuumOfIsLatticeVacuumCoprimeLevel
import Definitions.hex_44.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlaceOfSupportedStabilizer
import Definitions.hex_e5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalVCutIdemOfNotMem
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumEqProdSplitPlaceFactors
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.RowVertexInv GlobalTheory.SplitFlip
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.RowVacScalar
noncomputable section
open GlobalTheory GlobalTheory.LatStabScalar
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter
variable {D : D7}
namespace GlobalTheory.LatStabScalar
theorem _root_.solution {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F} (hε : IsPlaceIdem D v ε) :
    ∃ α ∈ intAf D.host.F, finPart D (algebraMap (AF D.host.F) (AE D) ε) = α ⊗ₜ[D.host.F] (1 : D.host.E) := by
  obtain ⟨α, rfl, h1, h0⟩ := hε
  refine ⟨α, fun w => ?_, rfl⟩
  by_cases hw : w = v
  · subst hw; rw [h1]; exact one_mem _
  · rw [h0 w hw]; exact zero_mem _
end GlobalTheory.LatStabScalar
