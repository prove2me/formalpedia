-- Prove2me | Definitions.hex_65.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeResiduePairEqScalarOfSameStabilizer
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeResiduePairEqScalarOfSameStabilizer
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-11T05:13:13.49847+00:00
-- url     : https://prove2.me/theorems/65c2aadc-ae95-539e-a1f9-dff6dbbdf344
-- title:
--   Lattice Residue Pair Eq Scalar Of Same Stabilizer
-- statement:
--   Definitions and structural lemmas for Lattice Residue Pair Eq Scalar Of Same Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LatticeResiduePairEqScalarOfSameStabilizer.lean

import Mathlib
import Definitions.hex_6f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneAtOne
import Definitions.hex_30.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalLatticeExistsScalarBoundAttainedStatement
import Definitions.hex_d8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransvectionStableLocalLatticeShapeStatement
import Definitions.hex_4f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransvectionInvariantPairFunctionalResidueStatement
import Definitions.hex_6d.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NoTransvectionInvariantPairOnScaledKernelStatement
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a4.hex_57.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_scal
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_10.hex_e6.Thm_PI_QnCovHatW_scal
import Theorems.hex_3e.hex_11.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_scal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (latV Moves MonoAt OrthAt PrimAt idAt intAt grpAt colMul Lat SplitPt GoodBF GluedCore IsSumFrame)
open GlobalTheory.SeeSaw (idV dI FI)
open ValuativeRel
open GlobalTheory.Core.Mi.LatMatch
open IsLocalRing
noncomputable section
namespace GlobalTheory.LatPair.StabScal
section SlopeTestRemainingChoices
variable {k : Type} [Field k] {n : Type} [Fintype n] [DecidableEq n]
def scal (s : k) (hs : s ≠ 0) : GL n k :=
  ⟨s • 1, s⁻¹ • 1, by rw [smul_mul_smul_comm, one_mul, mul_inv_cancel₀ hs, one_smul],
    by rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hs, one_smul]⟩
def trv (b d : n) (t : k) (hbd : b ≠ d) : GL n k :=
  ⟨Matrix.transvection b d t, Matrix.transvection b d (-t),
   by rw [Matrix.transvection_mul_transvection_same b d hbd, add_neg_cancel, Matrix.transvection_zero],
   by rw [Matrix.transvection_mul_transvection_same b d hbd, neg_add_cancel, Matrix.transvection_zero]⟩
end SlopeTestRemainingChoices
end GlobalTheory.LatPair.StabScal
end


