-- Prove2me | solution 3 for GlobalTheory.CuspFrechet.incl_derL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T01:43:35.026049+00:00
-- url     : https://prove2.me/submissions/4a2e8a65-5df8-4cab-b5fc-56ce2c7d54b0

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsGrowthSobNeTopOfIsAutFunSm
import Definitions.hex_63.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RWordRTrAdelic
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspFunctionClosedUnderOperations
import Definitions.hex_65.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RderMemAutFormsCuspForms
import Definitions.hex_ec.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCompactKinfAndConj
import Definitions.hex_d7.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModerateGrowthSobolevSizeRightTranslatePolyBoundStatement
import Definitions.hex_2a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GrowthSobolevCauchyTendstoSmoothLimitStatement
import Definitions.hex_06.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCuspFunOfTendstoModerateGrowthSizeStatement
import Definitions.hex_c0.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightRealFrameElementLeHsPowStatement
import Definitions.hex_da.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplexDerivativeRightDerivativeCommutatorStatement
import Definitions.hex_8c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoModerateGrowthSizeTranslateNearOneStatement
import Definitions.hex_75.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoModerateGrowthSizeDifferenceQuotientStatement
import Definitions.hex_d7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSmoothCuspFormFrechetModerateGrowthRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix Filter
open GlobalTheory.Grow GlobalTheory.Size GlobalTheory.Mem.AutSpace GlobalTheory.Mem.RealTranslate GlobalTheory.PointAtPlaceHom
open scoped ENNReal NNReal Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CuspFrechet
variable {D : D7} {θ : InfFam D} {V : HSp D} {U : Subgroup (GA D V)} {N : ℕ}
variable {hU : IsOpen (U : Set (GA D V))}
theorem solution (hθ : IsInfFam θ) (τ : D.what₂.Tau) (Z : Matrix (Fin V.rank) (Fin V.rank) ℂ) (x : Sp θ N hU) :
    incl θ N hU (derL N hU hθ τ Z x) = RderC θ V τ Z (incl θ N hU x) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold incl; try unfold derL; try unfold RderC; first | rfl | omega | ring | norm_num | simp_all | grind)
