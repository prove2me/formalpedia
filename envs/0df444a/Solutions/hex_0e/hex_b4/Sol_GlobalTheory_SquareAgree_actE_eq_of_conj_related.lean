-- Prove2me | solution 1 for GlobalTheory.SquareAgree.actE_eq_of_conj_related
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T12:23:36.991097+00:00
-- url     : https://prove2.me/submissions/e5e3d3a7-4394-4787-8022-8d0c26f03ef5

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramHspOf
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_1d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSelfDualLatticeSpaceFormHermitianNondegStatement
import Definitions.hex_04.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianNegTraceZeroInvHermitianUnimodularStatement
import Definitions.hex_42.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTransportAdelicSchwartzThetaTransStatement
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryPartnerDiagStatement
import Definitions.hex_a9.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumKeepsAdmissibleFormsStatement
import Definitions.hex_f2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumIsUnitaryAdelicSchwartzStatement
import Definitions.hex_d4.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousTransportedWeilDatumAdelicSchwartzStatement
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSchroedingerModelSiegelRuleStatement
import Definitions.hex_be.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDoubledSchrodingerModelTransposedSiegelRulStatement
import Definitions.hex_05.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsWeilDatumCompGroupSwappingSymplecticEquivStatement
import Definitions.hex_79.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryEquivConjOfGramTransposeEqNegStatement
import Definitions.hex_d6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryEquivInvTransposeOfGramInvStatement
import Definitions.hex_4b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTransposeGramCoordinateHomeomorphSymplectiStatement
import Definitions.hex_d3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticHomTransposeGramDarbouxStatement
import Definitions.hex_eb.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeilRepOrientedPairRationalSchrodinger
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
noncomputable section
open GlobalTheory GlobalTheory.SquareAgree
theorem _root_.solution {R : Type} [CommRing R] {n m k : ℕ} (e : Fin k ≃ Fin m) (P : Matrix (Fin n) (Fin n) R)
    (x : Matrix (Fin n) (Fin m) R) (Q : Matrix (Fin m) (Fin m) R) (G H : Matrix (Fin n) (Fin n) R)
    (M₁ : Matrix (Fin k) (Fin k) R) (Lx : Matrix (Fin k) (Fin n) R) (M₂ : Matrix (Fin n) (Fin n) R)
    (hLx : Lx = xᵀ.submatrix e id * G) (h₁ : M₁ = Qᵀ.submatrix e e) (h₂ : M₂ = H) (hu : Pᵀ * G = G * H) :
    ((P * x * Q)ᵀ.submatrix e id) * G = M₁ * Lx * M₂ := by
  subst hLx h₁
  rw [h₂]
  have hR : Qᵀ.submatrix e e * (xᵀ.submatrix e id * G) * H = (Qᵀ * xᵀ).submatrix e id * (Pᵀ * G) := by
    rw [← Matrix.mul_assoc, Matrix.submatrix_mul_equiv (e₃ := id), Matrix.mul_assoc, hu]
  rw [hR, Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mul_assoc Qᵀ, ← Matrix.mul_assoc]
  congr 1
