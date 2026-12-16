-- Prove2me | Definitions.hex_8d.hex_97.Def_Development_AutomorphicArithmetic_LocalEmbeddings_JetsGrid
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_JetsGrid
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:55:08.191033+00:00
-- url     : https://prove2.me/theorems/8d97782b-1f3a-5949-8233-1516f96b4a3b
-- title:
--   Jets Grid
-- statement:
--   Definitions and structural lemmas for Jets Grid, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/JetsGrid.lean

import Mathlib
import Definitions.hex_d3.hex_72.Def_Development_AutomorphicArithmetic_LocalEmbeddings_JetsGlue
import Definitions.hex_db.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DenseOfPolynomialStdGaussianMemSchwartzStatement
import Definitions.hex_48.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastColumnArrowRealAverageFunctionalStatement
import Definitions.hex_5f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealActionOnVertexWeightContinuousStatement
import Definitions.hex_2c.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaFunOFockMovedVecTop
import Definitions.hex_50.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelGridRationalLeftInvariant
import Definitions.hex_a2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KerFockMovedReal
import Definitions.hex_29.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMeasDefOfIsTermVol
import Definitions.hex_59.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacEqJets
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.DefStep
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsOpenCompactLevel IsDefiniteSpace)
open scoped ComplexOrder Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
namespace GlobalTheory.JetsOne
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
def colComp (S : GridChoice W U) {t : T} (d : PureDat G t) (j : ℕ) (x : FinPt G (.top j)) (y : FinPt G (.top (j + 1))) :
    VV ℂ (wt G (.top j)) →ₗ[ℂ] VV ℂ (wt G (.top (j + 1))) := if h : j < D.R.m then S.Z.kkMap 1 (d.1 ⟨j, h⟩) x y else 0
def rowComp (S : GridChoice W U) {t : T} (d : PureDat G t) (i : ℕ) (x : FinPt G (.grid i D.R.m)) (y : FinPt G (.grid (i + 1) D.R.m)) :
    VV ℂ (wt G (.grid i D.R.m)) →ₗ[ℂ] VV ℂ (wt G (.grid (i + 1) D.R.m)) :=
  if h : i < D.R.m then S.Z.kkMap 1 (d.2 ⟨i, h⟩) x y else 0
def colKer (S : GridChoice W U) (P : PolCol G × PolRow G) {t : T} (d : PureDat G t) (j : ℕ) (g : GA D (G.V (.top j)))
    (h : GA D (G.V (.top (j + 1)))) : ℂ :=
  if hj : j < D.R.m then W.ker (.top t j) (W.fock (.top t j) (movedVec t S (d.1 ⟨j, hj⟩)) (P.1 ⟨j, hj⟩)) g h else 0
def rowKer (S : GridChoice W U) (P : PolCol G × PolRow G) {t : T} (d : PureDat G t) (i : ℕ) (g : GA D (G.V (.grid i D.R.m)))
    (h : GA D (G.V (.grid (i + 1) D.R.m))) : ℂ :=
  if hi : i < D.R.m then W.ker (.chi i D.R.m) (W.fock (.chi i D.R.m) (movedVec t S (d.2 ⟨i, hi⟩)) (P.2 ⟨i, hi⟩)) g h else 0
end GlobalTheory.JetsOne
end


