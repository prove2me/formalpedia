-- Prove2me | Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:42:33.330536+00:00
-- url     : https://prove2.me/theorems/6cca1483-acc9-564d-b1dd-a9f6f4d5c05d
-- title:
--   Is Admissible Splitting Char Pair Mul Twist
-- statement:
--   Definitions and structural lemmas for Is Admissible Splitting Char Pair Mul Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsAdmissibleSplittingCharPairMulTwist.lean

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Theorems.hex_a8.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_lt
import Theorems.hex_f8.hex_03.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_sc_mul
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_56.hex_66.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_sc_mul
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_9d.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx1_hgi
import Theorems.hex_d0.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx1_mulOp_add
import Theorems.hex_47.hex_d9.Thm_Formalism_FourierDecayAlt_P_MAx1_mulOp_mul
import Theorems.hex_73.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_mul
import Theorems.hex_e0.hex_da.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_one
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_8f.hex_3a.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_diag_mem
import Theorems.hex_2d.hex_a3.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_evQ_sum
import Theorems.hex_72.hex_ca.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_matrix_two_mem_sub
import Theorems.hex_67.hex_df.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_mem_matSub
import Theorems.hex_27.hex_00.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_scalar_mem
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_f0.hex_ba.Thm_Formalism_FourierDecayAlt_P_Mx2_mulOp_add
import Theorems.hex_c1.hex_a7.Thm_Formalism_FourierDecayAlt_P_Mx2_mulOp_mul
import Theorems.hex_3c.hex_f0.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_mul
import Theorems.hex_c5.hex_4d.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_one
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_53.hex_27.Thm_Formalism_FourierDecayAlt_P_Mx4_mulOp_add
import Theorems.hex_1b.hex_99.Thm_Formalism_FourierDecayAlt_P_Mx4_mulOp_mul
import Theorems.hex_2b.hex_0c.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_mul
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_61.hex_01.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_lt
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_c5.hex_4b.Thm_Formalism_FourierDecayAlt_P_Mx5_sc_mul
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_eb.hex_66.Thm_Formalism_FourierDecayAlt_P_Mx6_sc_mul
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_8a.hex_9f.Thm_Formalism_FourierDecayAlt_P_RuleGD_fc
import Theorems.hex_6f.hex_88.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_GGi
import Theorems.hex_d5.hex_4e.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_c
import Theorems.hex_77.hex_e7.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_cb
import Theorems.hex_b2.hex_07.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_cbi
import Theorems.hex_cc.hex_ac.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_ci
import Theorems.hex_af.hex_6b.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m___020c678e767a
import Theorems.hex_98.hex_ca.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__b_202003117e66
import Theorems.hex_a4.hex_0a.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__bi_812628c5ee53
import Theorems.hex_bd.hex_db.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__i_0b1ea39e3534

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section S_T1
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MeasureTheory
end Formalism.FourierDecayAlt.P.MAx3
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MeasureTheory
end Formalism.FourierDecayAlt.P
end S_T1
section S_T2
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MeasureTheory Formalism.FourierDecayAlt.P.MAx1.An
section
variable (P : M.Par)
end
end Formalism.FourierDecayAlt.P.MAx3
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MeasureTheory
end Formalism.FourierDecayAlt.P
end S_T2
section S_T3
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MeasureTheory Formalism.FourierDecayAlt.Fr
end Formalism.FourierDecayAlt.P.MAx3
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MeasureTheory
end Formalism.FourierDecayAlt.P
end S_T3
section S_G_G1
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.G
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable (P : M.Par)
theorem ixOf_iotaOf : ∀ (N : ℕ) (e : Ix (Fin N)) (π : M.Ty P), ixOf P N (iotaOf P N e π) = (e, π)
  | 0, e, π => by
    simp only [ixOf, iotaOf]
    congr 1
    funext i; exact i.elim0
  | N + 1, e, π => by
    simp only [iotaOf, ixOf, ixOf_iotaOf N]
    have h : (if decide (e (Fin.last N) = 1) = true then (1 : Fin 2) else 0) = e (Fin.last N) := by
      generalize e (Fin.last N) = x
      fin_cases x <;> rfl
    simp only [h, Fin.snoc_init_self]
theorem iotaOf_ixOf : ∀ (N : ℕ) (i : Iota P N), iotaOf P N (ixOf P N i).1 (ixOf P N i).2 = i
  | 0, π => rfl
  | N + 1, (b, i) => by
    simp only [ixOf, iotaOf, Fin.snoc_last, Fin.init_snoc, iotaOf_ixOf N i]
    cases b <;> rfl
def iotaEquiv (N : ℕ) : Iota P N ≃ Ix (Fin N) × M.Ty P where
  toFun := ixOf P N
  invFun p := iotaOf P N p.1 p.2
  left_inv := iotaOf_ixOf P N
  right_inv p := ixOf_iotaOf P N p.1 p.2
def fstP : (DQ P).Pr →+* (DQ P).Op := RingHom.fst (DQ P).Op (DQ P).Opᵐᵒᵖ
theorem pfst_add (x y : (DQ P).Pr) : (x + y).1 = x.1 + y.1 := rfl
theorem pfst_alg (z : ℂ) : (algebraMap ℂ (DQ P).Pr z).1 = algebraMap ℂ (DQ P).Op z := rfl
theorem pfst_sum {ι : Type} (s : Finset ι) (x : ι → (DQ P).Pr) : (∑ t ∈ s, x t).1 = ∑ t ∈ s, (x t).1 :=
  map_sum (fstP P) x s
theorem evQ_smul (z : ℂ) (f : SmQ P.r P.TT) (q : Qp P.r P.TT) : evQ P (z • f) q = z * evQ P f q := rfl
def actS {N : ℕ} (b : SlopeTestRemainingChoices (Fin N) (A P (DQ P))) (F : Ix (Fin N) × M.Ty P → SmQ P.r P.TT) :
    Ix (Fin N) × M.Ty P → SmQ P.r P.TT :=
  fun p => ∑ e', ∑ π', ((b p.1 e') p.2 π').1 (F (e', π'))
end
end Formalism.FourierDecayAlt.P.MAx3.G
end S_G_G1
section S_G_G2
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.G
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable (P : M.Par)
def mulSub : Subalgebra ℂ (DQ P).Op where
  carrier := {T | ∃ f, T = (DQ P).mulOp f}
  mul_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f * g, MAx1.mulOp_mul _ f g⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f + g, MAx1.mulOp_add _ f g⟩
  algebraMap_mem' z := ⟨algebraMap ℂ _ z, LinearMap.ext fun h => by
    simp [DAlg.mulOp, Algebra.smul_def]⟩
def pr0 : Subalgebra ℂ (DQ P).Pr where
  carrier := {a | a.1 ∈ mulSub P}
  mul_mem' {a b} ha hb := by show a.1 * b.1 ∈ mulSub P; exact mul_mem ha hb
  add_mem' {a b} ha hb := by show a.1 + b.1 ∈ mulSub P; exact add_mem ha hb
  algebraMap_mem' z := Subalgebra.algebraMap_mem (mulSub P) z
abbrev BaseMatrixAlgebra : Subalgebra ℂ (A P (DQ P)) := MAx2.Jet.matSub (pr0 P) (M.Ty P)
abbrev BlockMatrixAlgebra (S : Type) [Fintype S] [DecidableEq S] : Subalgebra ℂ (SlopeTestRemainingChoices S (A P (DQ P))) :=
  MAx2.Jet.matSub (BaseMatrixAlgebra P) (Ix S)
section FrobeniusSplitPrimeDatum
variable {S : Type} [Fintype S] [DecidableEq S]
end FrobeniusSplitPrimeDatum
end
end Formalism.FourierDecayAlt.P.MAx3.G
end S_G_G2
section S_G_G3
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.G
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable (P : M.Par)
def Gpow (s : ℝ) : SmQ P.r P.TT := MAx2.Jet.Phi P (fun x : ℝ => x ^ s) 0
def GpD (s : ℝ) : (DQ P).R := Gpow P s
def cc (m : Fin P.r) : SmQ P.r P.TT := coordQ (M.vc m) * coordQ (M.vcb m)
section Laws
variable {P} (hL : (DQ P).Laws P.TT)
include hL
end Laws
end
end Formalism.FourierDecayAlt.P.MAx3.G
end S_G_G3
section S_G_G4
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.G
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable (P : M.Par)
def Gs (s : ℝ) : A P (DQ P) := sc P (DQ P) ((DQ P).fnP (GpD P s) (GpD P s))
theorem sc_mul (a b : (DQ P).Pr) : sc P (DQ P) a * sc P (DQ P) b = sc P (DQ P) (a * b) := by
  unfold sc; rw [map_mul]
section Lev
variable {P} {L : LevelData (A P (DQ P)) P.r} (hTT : 0 ≤ P.TT) (hL : IsModelLevel P (DQ P) L)
include hTT hL
end Lev
end
end Formalism.FourierDecayAlt.P.MAx3.G
end S_G_G4
section S_G_G5
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.G
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
section Poly
variable {R : Type} [Ring R] [Algebra ℂ R]
def PolyIn (f : ℂ → R) (d : ℕ) : Prop := ∃ a : ℕ → R, ∀ s, f s = ∑ k ∈ Finset.range (d + 1), s ^ k • a k
end Poly
variable (P : M.Par)
section Hat
variable (L : LevelData (A P (DQ P)) P.r) (Y0 : ℂ)
end Hat
end
end Formalism.FourierDecayAlt.P.MAx3.G
end S_G_G5
section S_G_G6
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.G
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable (P : M.Par)
end
end Formalism.FourierDecayAlt.P.MAx3.G
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd MAx3.G
end Formalism.FourierDecayAlt.P
end S_G_G6
section S_F_F1
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Wd MeasureTheory
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F1
section S_F_F2
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Wd MeasureTheory
end Formalism.FourierDecayAlt.P.MAx3.F
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Wd
end Formalism.FourierDecayAlt.P
end S_F_F2
section S_F_F3
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd
section Emb
variable {A : Type} [Ring A] {N : ℕ}
def snocE (N : ℕ) : (Ix (Fin N)) × Fin 2 ≃ Ix (Fin (N + 1)) where
  toFun p := Fin.snoc (α := fun _ => Fin 2) p.1 p.2
  invFun E := (Fin.init E, E (Fin.last N))
  left_inv p := by
    obtain ⟨e, b⟩ := p
    simp only [Fin.init_snoc, Fin.snoc_last]
  right_inv E := Fin.snoc_init_self (α := fun _ => Fin 2) E
theorem sum_snoc {M : Type*} [AddCommMonoid M] (f : Ix (Fin (N + 1)) → M) :
    ∑ E, f E = ∑ e : Ix (Fin N), ∑ b : Fin 2, f (Fin.snoc (α := fun _ => Fin 2) e b) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (snocE N) _ _ fun p => rfl).symm
def embM (M : SlopeTestRemainingChoices (Fin N) A) : SlopeTestRemainingChoices (Fin (N + 1)) A :=
  Matrix.of fun E E' => if E (Fin.last N) = E' (Fin.last N) then M (Fin.init E) (Fin.init E') else 0
theorem embM_apply (M : SlopeTestRemainingChoices (Fin N) A) (E E' : Ix (Fin (N + 1))) :
    embM M E E' = if E (Fin.last N) = E' (Fin.last N) then M (Fin.init E) (Fin.init E') else 0 := rfl
theorem embM_zero : embM (0 : SlopeTestRemainingChoices (Fin N) A) = 0 := by
  ext E E'; simp [embM_apply]
theorem embM_add (M M' : SlopeTestRemainingChoices (Fin N) A) : embM (M + M') = embM M + embM M' := by
  ext E E'; simp only [embM_apply, Matrix.add_apply]; split_ifs <;> simp
theorem init_eq_iff (E E' : Ix (Fin (N + 1))) :
    E = E' ↔ Fin.init E = Fin.init E' ∧ E (Fin.last N) = E' (Fin.last N) := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [← Fin.snoc_init_self (α := fun _ => Fin 2) E, ← Fin.snoc_init_self (α := fun _ => Fin 2) E', h1, h2]
theorem embM_one : embM (1 : SlopeTestRemainingChoices (Fin N) A) = 1 := by
  ext E E'
  simp only [embM_apply, Matrix.one_apply, init_eq_iff E E']
  by_cases h1 : Fin.init E = Fin.init E' <;> by_cases h2 : E (Fin.last N) = E' (Fin.last N) <;> simp [h1, h2]
theorem embM_mul (M M' : SlopeTestRemainingChoices (Fin N) A) : embM (M * M') = embM M * embM M' := by
  ext E E''
  rw [Matrix.mul_apply, sum_snoc]
  simp only [embM_apply, Fin.init_snoc, Fin.snoc_last, Matrix.mul_apply]
  by_cases h : E (Fin.last N) = E'' (Fin.last N)
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single (E (Fin.last N))]
    · rw [if_pos rfl, if_pos h]
    · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
    · simp
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : E (Fin.last N) = b
    · subst h1; rw [if_neg h, mul_zero]
    · rw [if_neg h1, zero_mul]
def embR (A : Type) [Ring A] (N : ℕ) : SlopeTestRemainingChoices (Fin N) A →+* SlopeTestRemainingChoices (Fin (N + 1)) A where
  toFun := embM
  map_one' := embM_one
  map_mul' := embM_mul
  map_zero' := embM_zero
  map_add' := embM_add
end Emb
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F3
section S_F_F4
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA
section Rel
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r N : ℕ} (L : LevelData A r)
def liftL (l : Letter ℂ (Fin N)) : Letter ℂ (Fin (N + 1)) := ⟨l.plus, l.intersection_update_fsHerm_neg_one.castSucc, l.pt⟩
structure Rel (f : FrameData (Fin N) A) (f' : FrameData (Fin (N + 1)) A) : Prop where
  F : f'.F = embM f.F
  Fi : f'.Fi = embM f.Fi
  x : ∀ Y, f'.x Y = embM (f.x Y)
  xi : ∀ Y, f'.xi Y = embM (f.xi Y)
  c : f'.c = embM f.c
  ci : f'.ci = embM f.ci
  ee : ∀ Y, f'.ee Y = embM (f.ee Y)
  q : f'.q = f.q
  N : f'.N = f.N
  inv : f'.inv = f.inv
  reg : f'.reg = f.reg
end Rel
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F4
section S_F_F5
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T
open Formalism.FourierDecayAlt.P.MAx2.Jet (matSub mem_matSub diag_mem scalar_mem matrix_two_mem_sub)
section V
variable (P : M.Par) (D : DAlg P.r)
end V
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F5
section S_F_F6
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T
open Formalism.FourierDecayAlt.P.MAx2.Jet (matSub mem_matSub diag_mem scalar_mem matrix_two_mem_sub)
noncomputable section
section Comm
variable (P : M.Par) (D : DAlg P.r) (L : LevelData (A P D) P.r)
def sgen : Set (A P D) :=
  Set.range L.p ∪ Set.range L.c ∪ Set.range L.ci ∪ Set.range L.pb ∪ Set.range L.cb ∪ Set.range L.cbi
def Cz : Subalgebra ℂ (A P D) := Subalgebra.centralizer ℂ (sgen P D L)
variable {P D L}
end Comm
section GrothendieckCommutativity
variable {P : M.Par} {D : DAlg P.r} {L : LevelData (A P D) P.r} {S : Type} [Fintype S] [DecidableEq S]
abbrev CA (P : M.Par) (D : DAlg P.r) (L : LevelData (A P D) P.r) (S : Type) [Fintype S] [DecidableEq S] :
    Subalgebra ℂ (SlopeTestRemainingChoices S (A P D)) := matSub (Cz P D L) (Ix S)
structure FOK (f : FrameData S (A P D)) : Prop where
  F : f.F ∈ CA P D L S
  Fi : f.Fi ∈ CA P D L S
  x : ∀ Y, f.x Y ∈ CA P D L S
  xi : ∀ Y, f.xi Y ∈ CA P D L S
  c : f.c ∈ CA P D L S
  ci : f.ci ∈ CA P D L S
  ee : ∀ Y, f.ee Y ∈ CA P D L S
end GrothendieckCommutativity
end
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F6
section S_F_F7
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T
open Formalism.FourierDecayAlt.P.MAx2.Jet (matSub mem_matSub diag_mem scalar_mem matrix_two_mem_sub)
noncomputable section
section Gen
variable {P : M.Par} {D : DAlg P.r} {L : LevelData (A P D) P.r} {S : Type} [Fintype S] [DecidableEq S]
end Gen
section Idx
variable (P : M.Par)
end Idx
section Act
variable (P : M.Par)
def fstH : (DQ P).Pr →+ (DQ P).Op where
  toFun x := x.1
  map_zero' := rfl
  map_add' _ _ := rfl
end Act
end
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F7
section S_F_F8
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T
open Formalism.FourierDecayAlt.P.MAx2.Jet (matSub mem_matSub diag_mem scalar_mem matrix_two_mem_sub)
noncomputable section
section InsLast
variable {A : Type} [Ring A] {N : ℕ}
end InsLast
end
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F8
section S_F_F9
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
section abelian₂
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
def abelian₂ {S : Type} [Fintype S] [DecidableEq S] (f : FrameData S A) (Y : ℂ) : M2 (SlopeTestRemainingChoices S A) :=
  !![io L.ζi, 0; 0, io L.ζbi] * !![1, 0; io L.GG * f.l L Y, io L.GG]
end abelian₂
section Gw
variable (P : M.Par) (D : DAlg P.r) (L : LevelData (A P D) P.r) (l : ℕ)
def gRw (w : List ℝ) (e : Ix (Fin w.length)) : A P D :=
  ∑ e'', (ofWord L (startM P D l) (wordP w)).F e e'' * uw (sites P D) (wordP w) e''
variable {P D L l}
end Gw
end
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F9
section S_F_F10
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
section Act2
variable (P : M.Par)
end Act2
section Cut
end Cut
section XwEq
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r}
end XwEq
end
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F10
section S_F_F11
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd
section Free
variable {A : Type} [Ring A] {N : ℕ}
local notation "sn" => Fin.snoc (α := fun _ => Fin 2)
def resM (X : SlopeTestRemainingChoices (Fin (N + 1)) A) : SlopeTestRemainingChoices (Fin N) A := fun e e' => X (sn e 0) (sn e' 0)
end Free
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F11
section S_F_F12
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
local notation "sn" => Fin.snoc (α := fun _ => Fin 2)
section Lift
variable {A : Type} [Ring A] {N : ℕ}
end Lift
end
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F12
section S_F_F13
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
local notation "sn" => Fin.snoc (α := fun _ => Fin 2)
section Words
variable {P : M.Par} {l : ℕ}
end Words
end
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F13
section S_F_F14
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
local notation "sn" => Fin.snoc (α := fun _ => Fin 2)
section Defs
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r) {S : Type} [Fintype S] [DecidableEq S]
def Dg (f : FrameData S A) (Y : ℂ) : M2 (SlopeTestRemainingChoices S A) := !![f.q Y • f.xi (Y + 1), 0; 0, f.x Y]
def DnM (f : FrameData S A) (n : ℕ) (Y : ℂ) : M2 (SlopeTestRemainingChoices S A) := d0 (wt L ^ (n + 1) * f.c) * Dg f Y
def gv (f : FrameData S A) (Y : ℂ) : Fin 2 → SlopeTestRemainingChoices S A := abelian₂ L f Y *ᵥ ![io (L.Ar Y), io (L.Br Y)]
def Kop (f : FrameData S A) (n : ℕ) (Y : ℂ) : SlopeTestRemainingChoices S A := ∑ b, star (gv L f Y b) * DnM L f n Y b b * gv L f Y b
end Defs
section DescentVanishingReductions
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r}
end DescentVanishingReductions
end
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F14
section S_F_F15
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
section Core2
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r}
end Core2
end
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F15
section S_F_F16
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
local notation "sn" => Fin.snoc (α := fun _ => Fin 2)
section Star
variable {A : Type} [Ring A] [StarRing A] {S : Type} [Fintype S] [DecidableEq S]
end Star
section StarModel
variable (P : M.Par) (D : DAlg P.r)
variable {P D}
end StarModel
end
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F16
section S_F_F17
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
local notation "sn" => Fin.snoc (α := fun _ => Fin 2)
section Contract
variable {A : Type} [Ring A] [StarRing A] {S : Type} [Fintype S] [DecidableEq S]
end Contract
section Kop
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r) {S : Type} [Fintype S] [DecidableEq S]
end Kop
section Core3
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r}
def CwR (L : LevelData (A P (DQ P)) P.r) (l : ℕ) (Y : ℝ) (w : List ℝ) : SlopeTestRemainingChoices (Fin w.length) (A P (DQ P)) :=
  ∑ k, ∑ k', io (star ((![L.Ar ((Y : ℝ) : ℂ), L.Br ((Y : ℝ) : ℂ)] : Fin 2 → A P (DQ P)) k)) *
    ((TTw (startM P (DQ P) l).QQ ((wordP w).map liftL) ((Y : ℝ) : ℂ)).map resM) k k' *
    io ((![L.Ar ((Y : ℝ) : ℂ), L.Br ((Y : ℝ) : ℂ)] : Fin 2 → A P (DQ P)) k')
end Core3
end
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F17
section S_F_F18
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
local notation "sn" => Fin.snoc (α := fun _ => Fin 2)
section Core4
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r}
end Core4
end
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F18
section S_F_F19
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
local notation "sn" => Fin.snoc (α := fun _ => Fin 2)
section CoreI3
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r}
end CoreI3
section Relabel
variable {N : ℕ}
end Relabel
end
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F19
section S_F_F20
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
noncomputable section
local notation "sn" => Fin.snoc (α := fun _ => Fin 2)
section Eval
variable (P : M.Par)
def zw : (DQ P).Pr := (DQ P).zP * (DQ P).zbP * (DQ P).ggiP P.TT
end Eval
end
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F20
section S_F_F21
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
local notation "sn" => Fin.snoc (α := fun _ => Fin 2)
section Model
variable (P : M.Par)
variable {P}
end Model
end
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F21
section S_F_F22
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
local notation "sn" => Fin.snoc (α := fun _ => Fin 2)
section Diag
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r}
end Diag
end
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F22
section S_F_F23
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
local notation "sn" => Fin.snoc (α := fun _ => Fin 2)
section Eval2
variable {P : M.Par}
end Eval2
end
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F23
section S_F_F24
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
section Parts
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r} {N : ℕ}
end Parts
end
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F24
section S_F_F25
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
section Parts2
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r}
end Parts2
end
end Formalism.FourierDecayAlt.P.MAx3.F
end S_F_F25
section S_F_F26
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
section Main
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r}
end Main
end
end Formalism.FourierDecayAlt.P.MAx3.F
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA
end Formalism.FourierDecayAlt.P
end S_F_F26
section S_F_F27
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P
end S_F_F27
section S_R_W0
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
def tl (w : List ℝ) : List (Letter ℂ (Fin (w.length + 1))) :=
  ((wordS (LE.plus w)).map fun lt => (⟨lt.plus, lt.intersection_update_fsHerm_neg_one.castSucc, lt.pt⟩ : Letter ℂ (Fin ((LE.plus w).length + 1)))).map
    fun lt => ⟨lt.plus, Fin.cast (by simp [LE.plus]) lt.intersection_update_fsHerm_neg_one, lt.pt⟩
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_W0
section S_R_W1
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
section Lists
variable {S : Type} [Fintype S] [DecidableEq S]
def phR (v : List (Letter ℂ S)) (e : Ix S) (Y : ℝ) : ℝ :=
  (v.map fun a => if e a.intersection_update_fsHerm_neg_one = 0 then (Y - a.pt.re) / (Y - a.pt.re - 1) else 1).prod
def psR (v : List (Letter ℂ S)) (Y : ℝ) : ℝ :=
  (v.map fun a => (Y - a.pt.re + 1) / (Y - a.pt.re)).prod
end Lists
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_W1
section S_R_W2
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
def sx (P : M.Par) (l : ℕ) (π : M.Ty P) (Y : ℝ) : ℝ := (-1 : ℝ) ^ (P.k - l) * I.xpoly P.k (M.rho P π) Y
def qp (P : M.Par) (Y : ℝ) : ℝ := I.qpoly P.k P.T P.T' P.u P.u' Y
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_W2
section S_R_W3
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_W3
section S_R_W4
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_W4
section S_R_C1
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Finset
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_C1
section S_R_C2
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Finset Polynomial
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_C2
section S_R_C3
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Finset
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_C3
section S_R_C4
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Finset
noncomputable def resA (s t : Finset ℕ) (a b : ℕ → ℝ) (j : ℕ) : ℝ :=
  -(∏ i ∈ s, (b j - a i)) / (∏ m ∈ t.erase j, (b j - b m))
noncomputable def ratF (s t : Finset ℕ) (a b : ℕ → ℝ) (T : ℝ) : ℝ := (∏ i ∈ s, (T - a i)) / ∏ j ∈ t, (T - b j)
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_C4
section S_R_C5
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Finset
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_C5
section S_R_C6
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Finset
structure Side (k l : ℕ) (a b : ℕ → ℝ) (α β : ℝ) : Prop where
  inter : ∀ j ∈ Icc 1 (k - 1), a j ≤ b j ∧ b j ≤ a (j + 1)
  inc : ∀ i ∈ Icc 1 (k - 1), ∀ j ∈ Icc 1 (k - 1), i < j → b i < b j
  aL : ∀ i, 1 ≤ i → i < l → a i ≤ α
  aR : ∀ i, l < i → i ≤ k → β ≤ a i
  al : a l ≤ α ∨ β ≤ a l
  bL : ∀ j, 1 ≤ j → j < l → b j ≤ α
  bR : ∀ j, l ≤ j → j ≤ k - 1 → β ≤ b j
section
variable {k l : ℕ} {a b : ℕ → ℝ} {α β : ℝ}
theorem Side.card (hk : 1 ≤ k) : (Icc 1 k).card = (Icc 1 (k - 1)).card + 1 := by
  simp only [Nat.card_Icc]; omega
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_C6
section S_R_C7
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Finset
section
variable {k l : ℕ} {af bf ag bg : ℕ → ℝ} {α β : ℝ}
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_C7
section S_R_C8
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Finset
section
variable {k l : ℕ} {af bf ag bg : ℕ → ℝ} {α β : ℝ}
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_C8
section S_R_C9
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Finset
section
variable {k l : ℕ} {a b : ℕ → ℝ} {α β : ℝ}
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_C9
section S_R_X1
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
section Real
variable {S : Type} [Fintype S] [DecidableEq S]
def xsR (x0R : ℝ → ℝ) (v : List (Letter ℂ S)) (e : Ix S) (Z : ℝ) : ℝ := x0R Z * phR v e Z
def qwR (q0R : ℝ → ℝ) (v : List (Letter ℂ S)) (Z : ℝ) : ℝ := q0R Z * psR v Z
def csR (x0R q0R : ℝ → ℝ) : List (Letter ℂ S) → Ix S → ℝ
  | [], _ => 1
  | b :: v, e => csR x0R q0R v e *
      (if e b.intersection_update_fsHerm_neg_one = 0 then qwR q0R v b.pt.re / xsR x0R v e (b.pt.re + 1) else xsR x0R v e b.pt.re)
end Real
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_X1
section S_R_X2
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
section Real
variable {S : Type} [Fintype S] [DecidableEq S]
end Real
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_X2
section S_R_X3
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
section Real
variable {S : Type} [Fintype S] [DecidableEq S]
end Real
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_X3
section S_R_X4
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
section Real
variable {S : Type} [Fintype S] [DecidableEq S]
end Real
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_X4
section S_R_X5
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
section Ev
variable (P : M.Par)
def ev1 (x : (DQ P).Pr) (q : Qp P.r P.TT) : ℂ := evQ P (x.1 1) q
end Ev
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_X5
section S_R_X6
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
section Ent
variable (P : M.Par)
end Ent
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_X6
section S_R_X7
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
section AuxEnt
variable (P : M.Par) {S : Type} [Fintype S] [DecidableEq S]
def multS (v : List (Letter ℂ S)) (γ : ℂ) (e : Ix S) : ℂ := (v.map fun l => 1 + sg (e l.intersection_update_fsHerm_neg_one) / (l.pt - γ)).prod
def eUS (a : S) (e e' : Ix S) : ℂ := if e a = 0 ∧ e' a = 1 ∧ ∀ b, b ≠ a → e b = e' b then 1 else 0
def lsS : List (Letter ℂ S) → List (Letter ℂ S) → ℂ → Ix S → Ix S → ℂ
  | _, [], _, _, _ => 0
  | v, l :: w, Y, e, e' => (Y - l.pt)⁻¹ * (eUS l.intersection_update_fsHerm_neg_one e e' * multS v l.pt e') + lsS (v ++ [l]) w Y e e'
end AuxEnt
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_X7
section S_R_X8
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_X8
section S_R_X9
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_X9
section S_R_X10
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
def gJ (P : M.Par) (j : Fin (P.k - 1) × M.Ty P) : ℂ := -((M.rho P j.2 ((j.1 : ℕ) + 1) : ℝ) : ℂ)
def ZJ (P : M.Par) (j : Fin (P.k - 1) × M.Ty P) : A P (DQ P) :=
  kap P (DQ P) (fun π => if π = j.2 then 1 else 0) * SS P (DQ P) ((j.1 : ℕ) + 1)
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_X10
section S_R_Y1
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y1
section S_R_Y2
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y2
section S_R_Y3
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y3
section S_R_Y4
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y4
section S_R_Y5
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
def sgR (i : Fin 2) : ℝ := if i = 0 then 1 else -1
section
variable {S : Type} [Fintype S] [DecidableEq S]
def multR (v : List (Letter ℂ S)) (ρm : ℝ) (e : Ix S) : ℝ := (v.map fun b => 1 + sgR (e b.intersection_update_fsHerm_neg_one) / (b.pt.re + ρm + 1)).prod
end
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y5
section S_R_Y6
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
section
variable {S : Type} [Fintype S] [DecidableEq S]
end
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y6
section S_R_Y7
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Finset
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y7
section S_R_Y8
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
def phase (P : M.Par) (q : Qp P.r P.TT) : ℂ := evQ P ((DQ P).x M.vz) q * evQ P ((DQ P).inv ((DQ P).x M.vzb)) q
def dSS (P : M.Par) (w : List ℝ) (Y₁ Y₂ : ℝ) (q : Qp P.r P.TT) (e e' : Ix (Fin w.length)) (π π' : M.Ty P) : ℂ :=
  if e = e' then ∑ j : Fin (P.k - 1) × M.Ty P, (((Y₁ : ℂ) - gJ P j)⁻¹ - ((Y₂ : ℂ) - gJ P j)⁻¹) *
      multS (wordP w) (gJ P j) e * (phase P q * (if π = j.2 then 1 else 0) *
        (if M.Up P ((j.1 : ℕ) + 1) π' π then ((Real.sqrt (M.Nrm P ((j.1 : ℕ) + 1) π') : ℝ) : ℂ) else 0)) else 0
def dL (P : M.Par) (w : List ℝ) (Y₁ Y₂ : ℝ) (e e' : Ix (Fin w.length)) (π π' : M.Ty P) : ℂ :=
  if π = π' then lsS [] (wordP w) (Y₁ : ℂ) e e' - lsS [] (wordP w) (Y₂ : ℂ) e e' else 0
def eeF (P : M.Par) (w : List ℝ) (L : R.LevelData (A P (DQ P)) P.r) (Y : ℂ) : SlopeTestRemainingChoices (Fin w.length) (A P (DQ P)) :=
  Kw L (wordP w) + (∑ j, (Y - gJ P j)⁻¹ • (io (L.ζ * L.ζbi * ZJ P j) * mult (wordP w) (gJ P j))) -
    letterSum [] (wordP w) Y
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y8
section S_R_Y9
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y9
section S_R_Y10
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y10
section S_R_Y11
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
structure Ctx (P : M.Par) (l : ℕ) (α β Lb : ℝ) (Ntot : ℕ) (w : List ℝ) (Y s : ℝ) : Prop where
  hOK : P.OK
  hl1 : 1 ≤ l
  hlk : l ≤ P.k
  hcut : ∀ Z ∈ Set.Icc α β, I.OnCut P.u P.u' l Z
  hαβ : α < β
  hL2 : 2 < Lb
  hNL : (Ntot : ℝ) ≤ Lb
  hNpos : 1 ≤ Ntot
  hn : ((P.k + 2 * P.r + 1 : ℕ) : ℝ) * Lb ≤ β - α
  h6 : 6 * (Ntot : ℝ) * Lb ≤ β - α
  hlen : w.length < Ntot
  hYm : α + (β - α) / 3 ≤ Y ∧ Y ≤ β - (β - α) / 3
  hYsm : α + (β - α) / 3 ≤ Y + s ∧ Y + s ≤ β - (β - α) / 3
  hsL : |s| ≤ Lb
  hwm : ∀ p ∈ w, α + (β - α) / 3 ≤ p ∧ p ≤ β - (β - α) / 3
  hfar : ∀ p ∈ w, Lb ≤ Y - p ∧ Lb ≤ Y + s - p
  hord : w.Pairwise fun p p' => Lb ≤ p - p'
section
variable {P : M.Par} {l : ℕ} {α β Lb : ℝ} {Ntot : ℕ} {w : List ℝ} {Y s : ℝ}
end
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y11
section S_R_Y12
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y12
section S_R_Y13
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
def summand (P : M.Par) (π : M.Ty P) (Y : ℝ) (m : ℕ) : ℝ :=
  resA (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u i) (fun j => -M.rho P π j - 1) m *
    |ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u' i) (fun j => -M.rho P π j) (-M.rho P π m - 1)| /
    (|ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u i) (fun j => -M.rho P π j - 1) Y| *
      |ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u' i) (fun j => -M.rho P π j) Y| *
      |Y - (-M.rho P π m - 1)| ^ 3 * |Y - -M.rho P π m|)
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y13
section S_R_Y14
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
section
variable {P : M.Par} {l : ℕ} {α β Lb : ℝ} {Ntot : ℕ} {w : List ℝ} {Y s : ℝ}
end
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y14
section S_R_Y15
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
section
variable {P : M.Par} {l : ℕ} {α β Lb : ℝ} {Ntot : ℕ} {w : List ℝ} {Y s : ℝ}
end
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y15
section S_R_Y16
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
section
variable {P : M.Par} {l : ℕ} {α β Lb : ℝ} {Ntot : ℕ} {w : List ℝ} {Y s : ℝ}
end
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y16
section S_R_Y17
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y17
section S_R_Y18
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
section
variable {P : M.Par} {l : ℕ} {α β Lb : ℝ} {Ntot : ℕ} {w : List ℝ} {Y s : ℝ}
end
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y18
section S_R_Y19
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
section
variable {P : M.Par} {l : ℕ} {α β Lb : ℝ} {Ntot : ℕ} {w : List ℝ} {Y s : ℝ}
end
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y19
section S_R_Y20
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
section
variable {P : M.Par} {l : ℕ} {α β Lb : ℝ} {Ntot : ℕ} {w : List ℝ} {Y s : ℝ}
end
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y20
section S_R_Y21
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
section
variable {P : M.Par} {l : ℕ} {α β Lb : ℝ} {Ntot : ℕ} {w : List ℝ} {Y s : ℝ}
end
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y21
section S_R_Y22
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
end
end Formalism.FourierDecayAlt.P.MAx3.R
end S_R_Y22
section S_NF_NF1
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
def matC {A : Type} [Ring A] [Algebra ℂ A] (Z : Subalgebra ℂ A) : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) A) where
  carrier := {M | ∀ i j, M i j ∈ Z}
  mul_mem' {a b} ha hb i j := by
    rw [Matrix.mul_apply]; exact Subalgebra.sum_mem _ fun k _ => mul_mem (ha i k) (hb k j)
  add_mem' {a b} ha hb i j := add_mem (ha i j) (hb i j)
  algebraMap_mem' z i j := by
    rw [Matrix.algebraMap_matrix_apply]
    split_ifs
    · exact Z.algebraMap_mem z
    · exact Z.zero_mem
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
def FS : Set A := L.fns ∪ Set.range (algebraMap ℂ A)
theorem FS_comm : ∀ x ∈ FS L, ∀ y ∈ FS L, x * y = y * x := by
  rintro x (hx | ⟨a, rfl⟩) y (hy | ⟨b, rfl⟩)
  · exact fc L hx hy
  · exact (Algebra.commutes b x).symm
  · exact Algebra.commutes a y
  · rw [← map_mul, ← map_mul, mul_comm]
def la (y : ℂ) : A := L.Di * L.Ahat y
def lb (y : ℂ) : A := L.Dbi * L.R0 y
end
end Formalism.FourierDecayAlt.P.MAx3.NF
end S_NF_NF1
section S_NF_NF2
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
open scoped IsMulCommutative in
instance instCF : CommRing (Subring.closure (FS L)) :=
  have := Subring.isMulCommutative_closure (FS_comm L); inferInstance
def sn (SS : A) : A := L.Drb * L.Dri * SS
section S
variable (SS : A) (hf : ∀ x ∈ L.fns, x * SS = SS * x) (hp : ∀ l, L.p l * SS = SS * L.p l)
  (hpb : ∀ l, L.pb l * SS = SS * L.pb l) (hn : L.nab * SS = SS * L.nab - L.ζb * L.GGi * SS)
  (hns : L.nabs * SS = SS * L.nabs - L.ζ * L.GGi * SS)
include hf hp hpb hn hns
end S
end
end Formalism.FourierDecayAlt.P.MAx3.NF
end S_NF_NF2
section S_NF_NF3
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable (P : M.Par) (L : LevelData (A P (DQ P)) P.r)
def gensB : Set (A P (DQ P)) :=
  {L.ζbi} ∪ Set.range (kap P (DQ P)) ∪ (fun i => L.ζ * L.ζbi * SS P (DQ P) i) '' Set.Icc 1 (P.k - 1)
def BB : Subalgebra ℂ (A P (DQ P)) := Algebra.adjoin ℂ (gensB P L)
section Model
variable {P L} (hTT : 0 ≤ P.TT) (hL : IsModelLevel P (DQ P) L)
include hL
end Model
end
end Formalism.FourierDecayAlt.P.MAx3.NF
end S_NF_NF3
section S_NF_NF4
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable (P : M.Par) (l : ℕ) (L : LevelData (A P (DQ P)) P.r)
section Frame
variable {S : Type} [Fintype S] [DecidableEq S]
abbrev UB (S : Type) [Fintype S] [DecidableEq S] : Subalgebra ℂ (SlopeTestRemainingChoices S (A P (DQ P))) :=
  MAx2.Jet.matSub (BB P L) (Ix S)
variable {P L} (hL : IsModelLevel P (DQ P) L)
include hL
end Frame
open Classical in

def deB (β : A P (DQ P)) : A P (DQ P) :=
  if h : ∃ β' ∈ BB P L, ∀ y : ℂ, lb L y * β = β * lb L y + β' * la L y then Classical.choose h else 0
def deM {S : Type} [Fintype S] [DecidableEq S] (B : SlopeTestRemainingChoices S (A P (DQ P))) : SlopeTestRemainingChoices S (A P (DQ P)) :=
  Matrix.of fun e e' => deB P L (B e e')
section Rec
variable {P L} (hTT : 0 ≤ P.TT) (hL : IsModelLevel P (DQ P) L)
include hTT hL
end Rec
def ext2 {N : ℕ} (c00 c01 c10 c11 : SlopeTestRemainingChoices (Fin N) (A P (DQ P))) : SlopeTestRemainingChoices (Fin (N + 1)) (A P (DQ P)) :=
  Matrix.of fun x y => (if x (Fin.last N) = 0 then (if y (Fin.last N) = 0 then c00 else c01)
    else (if y (Fin.last N) = 0 then c10 else c11)) (Fin.init x) (Fin.init y)
end
end Formalism.FourierDecayAlt.P.MAx3.NF
end S_NF_NF4
section S_NF_NF5
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable (P : M.Par) (l : ℕ) (L : LevelData (A P (DQ P)) P.r)
def Bm : (w : List ℝ) → SlopeTestRemainingChoices (Fin w.length) (A P (DQ P))
  | [] => 1
  | y :: w => ext2 P (Bm w) 0 (deM P L (Bm w) + (frW P l L w).ee (y : ℂ) * Bm w) (Bm w)
def monL (u : Qp P.r P.TT → M.Ty P → ℂ) (t : ℝ) : (w : List ℝ) → Qp P.r P.TT → Iota P w.length → ℂ
  | [] => u
  | y :: w => fun q bi =>
      wordModuleApply P (io (if bi.1 then lb L ((y : ℂ) + t) else la L ((y : ℂ) + t))) (monL u t w) q bi.2
section Model
variable {P l L} (hTT : 0 ≤ P.TT) (hL : IsModelLevel P (DQ P) L)
include hTT hL
end Model
end
end Formalism.FourierDecayAlt.P.MAx3.NF
end S_NF_NF5
section S_NF_NF6
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable (P : M.Par) (l : ℕ) (L : LevelData (A P (DQ P)) P.r)
theorem scalar_projection_apply {x : (DQ P).Pr} (hx : x ∈ G.pr0 P) (g : (DQ P).R) : x.1 g = x.1 1 * g := by
  obtain ⟨f, hf⟩ := hx
  rw [hf]
  simp [DAlg.mulOp]
theorem ent_mul {a : A P (DQ P)} (ha : a ∈ G.BaseMatrixAlgebra P) (b : A P (DQ P)) (π π'' : M.Ty P) (q : Qp P.r P.TT) :
    evQ P (((a * b) π π'').1 1) q = ∑ π', evQ P ((a π π').1 1) q * evQ P ((b π' π'').1 1) q := by
  rw [Matrix.mul_apply, G.pfst_sum, LinearMap.sum_apply]
  refine (MAx2.Jet.evQ_sum P _ _ q).trans (Finset.sum_congr rfl fun π' _ => ?_)
  show evQ P ((a π π').1 ((b π' π'').1 1)) q = _
  rw [scalar_projection_apply P (ha π π')]
  rfl
theorem ent_add (a b : A P (DQ P)) (π π' : M.Ty P) (q : Qp P.r P.TT) :
    evQ P (((a + b) π π').1 1) q = evQ P ((a π π').1 1) q + evQ P ((b π π').1 1) q := by
  rw [Matrix.add_apply, G.pfst_add, LinearMap.add_apply]
  rfl
def bddA : Subalgebra ℂ (A P (DQ P)) where
  carrier := {β | β ∈ G.BaseMatrixAlgebra P ∧ ∃ C : ℝ, ∀ π π' q, ‖evQ P ((β π π').1 1) q‖ ≤ C}
  mul_mem' {a b} ha hb := by
    refine ⟨mul_mem ha.1 hb.1, ?_⟩
    obtain ⟨Ca, hCa⟩ := ha.2
    obtain ⟨Cb, hCb⟩ := hb.2
    refine ⟨Fintype.card (M.Ty P) * (Ca * Cb), fun π π'' q => ?_⟩
    rw [ent_mul P ha.1]
    refine (norm_sum_le _ _).trans ?_
    have h : ∀ π' ∈ (Finset.univ : Finset (M.Ty P)),
        ‖evQ P ((a π π').1 1) q * evQ P ((b π' π'').1 1) q‖ ≤ Ca * Cb := by
      intro π' _
      rw [norm_mul]
      exact mul_le_mul (hCa _ _ _) (hCb _ _ _) (norm_nonneg _) ((norm_nonneg _).trans (hCa π π' q))
    refine (Finset.sum_le_sum h).trans ?_
    simp
  add_mem' {a b} ha hb := by
    refine ⟨add_mem ha.1 hb.1, ?_⟩
    obtain ⟨Ca, hCa⟩ := ha.2
    obtain ⟨Cb, hCb⟩ := hb.2
    refine ⟨Ca + Cb, fun π π' q => ?_⟩
    rw [ent_add]
    exact (norm_add_le _ _).trans (add_le_add (hCa _ _ _) (hCb _ _ _))
  algebraMap_mem' z := by
    refine ⟨Subalgebra.algebraMap_mem _ z, ‖z‖, fun π π' q => ?_⟩
    rw [Matrix.algebraMap_matrix_apply]
    split_ifs
    · rw [G.pfst_alg]
      show ‖evQ P (z • (1 : SmQ P.r P.TT)) q‖ ≤ ‖z‖
      rw [G.evQ_smul, show evQ P (1 : SmQ P.r P.TT) q = 1 from rfl, norm_mul, norm_one, mul_one]
    · show ‖(0 : ℂ)‖ ≤ ‖z‖
      simp
end
end Formalism.FourierDecayAlt.P.MAx3.NF
end S_NF_NF6
section S_NF_NF7
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable (P : M.Par) (l : ℕ) (L : LevelData (A P (DQ P)) P.r)
def Bi : (w : List ℝ) → SlopeTestRemainingChoices (Fin w.length) (A P (DQ P))
  | [] => 1
  | y :: w => ext2 P (Bi w) 0
      (-(Bi w * (deM P L (Bm P l L w) + (frW P l L w).ee (y : ℂ) * Bm P l L w) * Bi w)) (Bi w)
end
end Formalism.FourierDecayAlt.P.MAx3.NF
end S_NF_NF7
section S_NF_NF8
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable (P : M.Par) (l : ℕ) (L : LevelData (A P (DQ P)) P.r)
end
end Formalism.FourierDecayAlt.P.MAx3.NF
end S_NF_NF8
section S_NF_NF9
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
section Fac
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r} (hTT : 0 < P.TT) (hL : IsModelLevel P (DQ P) L)
include hTT hL
end Fac
end
end Formalism.FourierDecayAlt.P.MAx3.NF
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx3.NF
end Formalism.FourierDecayAlt.P
end S_NF_NF9
section S_H_H1
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.H
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
def FS : Set A := L.fns ∪ Set.range (algebraMap ℂ A)
theorem FS_comm : ∀ x ∈ FS L, ∀ y ∈ FS L, x * y = y * x := by
  rintro x (hx | ⟨a, rfl⟩) y (hy | ⟨b, rfl⟩)
  · exact fc L hx hy
  · exact (Algebra.commutes b x).symm
  · exact Algebra.commutes a y
  · rw [← map_mul, ← map_mul, mul_comm]
abbrev CF : Type := Subring.closure (FS L)
instance : CommRing (CF L) := Subring.closureCommRingOfComm (FS_comm L)
end Formalism.FourierDecayAlt.P.MAx3.H
end S_H_H1
section S_H_H2
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.H
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
end Formalism.FourierDecayAlt.P.MAx3.H
end S_H_H2
section S_H_H3
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.H
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
def plusHats : Set A := Set.range L.Ahat ∪ Set.range L.R0
def tm (b : A) (i i' : ℕ) (H : List A) : A := b * (L.Di ^ i * L.Dbi ^ i') * H.prod
variable (S : Submonoid A)
def Term (n : ℕ) : Set A :=
  {x | ∃ b ∈ S, ∃ (i i' : ℕ) (H : List A), i + i' = n ∧ H.length = n ∧ (∀ h ∈ H, h ∈ plusHats L) ∧
    x = tm L b i i' H}
def NF (n : ℕ) : Submodule ℂ A := Submodule.span ℂ (Term L S n)
structure Hyp : Prop where
  comm_Di : ∀ b ∈ S, b * L.Di = L.Di * b
  comm_Dbi : ∀ b ∈ S, b * L.Dbi = L.Dbi * b
  ahat : ∀ b ∈ S, ∃ t : ℂ, ∀ Y, L.Ahat Y * b = b * L.Ahat (Y + t)
  r0 : ∀ b ∈ S, ∀ Y, ∃ (t : ℂ) (ts : List (ℂ × A × ℂ)), (∀ x ∈ ts, x.2.1 ∈ S) ∧
    L.R0 Y * b = b * L.R0 (Y + t) + (ts.map fun x => x.1 • (x.2.1 * L.Ahat x.2.2)).sum
  drb : L.Drb * L.Di ∈ S
variable {L S}
end Formalism.FourierDecayAlt.P.MAx3.H
end S_H_H3
section S_H_H4
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.H
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} {L : LevelData A r} {S : Submonoid A}
def Term2 (L : LevelData A r) (S : Submonoid A) (d ℓ : ℕ) : Set A :=
  {x | ∃ b ∈ S, ∃ (i i' : ℕ) (H : List A), i + i' = d ∧ H.length = ℓ ∧ (∀ h ∈ H, h ∈ plusHats L) ∧
    x = tm L b i i' H}
def NormalFormTwo (L : LevelData A r) (S : Submonoid A) (d ℓ : ℕ) : Submodule ℂ A := Submodule.span ℂ (Term2 L S d ℓ)
end Formalism.FourierDecayAlt.P.MAx3.H
end S_H_H4
section S_H_H5
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.H
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} {L : LevelData A r} {S : Submonoid A}
end Formalism.FourierDecayAlt.P.MAx3.H
end S_H_H5
section S_H_H6
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.H
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} {L : LevelData A r} {S : Submonoid A}
end Formalism.FourierDecayAlt.P.MAx3.H
end S_H_H6
section S_H_H7
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.H
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} {L : LevelData A r}
def RaisingCommutesModulo (L : LevelData A r) (M : Set A) (b : A) : Prop :=
  ∀ Y, ∃ (t : ℂ) (ts : List (ℂ × A × ℂ)), (∀ x ∈ ts, x.2.1 ∈ M) ∧
    L.R0 Y * b = b * L.R0 (Y + t) + (ts.map fun x => x.1 • (x.2.1 * L.Ahat x.2.2)).sum
end Formalism.FourierDecayAlt.P.MAx3.H
end S_H_H7
section S_H_H8
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.H
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx2.Jet
noncomputable section
variable (P : M.Par)
def DG : Subalgebra ℂ (A P (DQ P)) := (Matrix.diagonalAlgHom ℂ : (M.Ty P → (DQ P).Pr) →ₐ[ℂ] A P (DQ P)).range
def SC : Subring (A P (DQ P)) := (Matrix.scalar (M.Ty P) : (DQ P).Pr →+* A P (DQ P)).range
section Lev
variable {P} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
include hL
end Lev
end
end Formalism.FourierDecayAlt.P.MAx3.H
end S_H_H8
section S_H_H9
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.H
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
def e (x : A) (hx : x ∈ Subring.closure (FS L)) : CF L := ⟨x, hx⟩
end Formalism.FourierDecayAlt.P.MAx3.H
end S_H_H9
section S_H_H10
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.H
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
end Formalism.FourierDecayAlt.P.MAx3.H
end S_H_H10
section S_H_H11
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.H
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r}
variable (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL
include hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.H
end S_H_H11
section S_H_H12
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.H
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.H
end S_H_H12
section S_H_H13
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.H
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.H
end S_H_H13
section S_I4_I1
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H
noncomputable section
variable {P : M.Par}
abbrev BA (L : LevelData (A P (DQ P)) P.r) : Subalgebra ℂ (A P (DQ P)) := Algebra.adjoin ℂ (bddSet P L)
abbrev UB (L : LevelData (A P (DQ P)) P.r) (S : Type) [Fintype S] [DecidableEq S] : Subalgebra ℂ (SlopeTestRemainingChoices S (A P (DQ P))) :=
  MAx2.Jet.matSub (BA L) (Ix S)
abbrev SB (L : LevelData (A P (DQ P)) P.r) : Submonoid (A P (DQ P)) := Submonoid.closure (bddSet P L)
section frame
variable {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
end frame
end
end Formalism.FourierDecayAlt.P.MAx3.I4
end S_I4_I1
section S_I4_I2
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H
noncomputable section
variable (P : M.Par)
section letters
variable {P} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
end letters
end
end Formalism.FourierDecayAlt.P.MAx3.I4
end S_I4_I2
section S_I4_I3
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
def lvec {N : ℕ} (L : LevelData (A P (DQ P)) P.r) (y₁ y₂ : ℂ) (E : SlopeTestRemainingChoices (Fin N) (A P (DQ P))) (𝒳 : Ix (Fin N) → A P (DQ P))
    (e : Ix (Fin (N + 1))) : A P (DQ P) :=
  ∑ e', (if (e (Fin.last N) = 1 : Bool) then io (L.Dbi * L.R0 y₂) + E * io (L.Di * L.Ahat y₁)
    else io (L.Di * L.Ahat y₁) : SlopeTestRemainingChoices (Fin N) (A P (DQ P))) (Fin.init e) e' * 𝒳 e'
end
end Formalism.FourierDecayAlt.P.MAx3.I4
end S_I4_I3
section S_I4_I4
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
noncomputable section
variable {P : M.Par}
def IsFn (x : A P (DQ P)) (g : Qp P.r P.TT → ℂ) : Prop :=
  ∃ F Fb : SmQ P.r P.TT, x = sc P (DQ P) ((DQ P).fnP F Fb) ∧ ∀ q, evQ P F q = g q
variable (hTT : 0 ≤ P.TT)
include hTT
variable {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
include hL
end
end Formalism.FourierDecayAlt.P.MAx3.I4
end S_I4_I4
section S_I4_I5
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
noncomputable section
variable {P : M.Par}
def PW (x : A P (DQ P)) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∃ Mx : Qp P.r P.TT → Matrix (M.Ty P) (M.Ty P) ℂ, (∀ q π π', ‖Mx q π π'‖ ≤ C) ∧
    ∀ (f : M.Ty P → SmQ P.r P.TT) q π, evQ P (actA P x f π) q = ∑ π', Mx q π π' * evQ P (f π') q
end
end Formalism.FourierDecayAlt.P.MAx3.I4
end S_I4_I5
section S_I4_I6
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
noncomputable section
variable {P : M.Par}
def Dabs (q : Qp P.r P.TT) : ℝ := (∏ l, ‖q.1.1 l‖) * ‖q.1.2‖
variable (hTTp : 0 < P.TT) {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
  (hLaw : (DQ P).Laws P.TT)
include hTTp hL
include hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.I4
end S_I4_I6
section S_I4_I7
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
noncomputable section
variable {P : M.Par}
def NFB (L : LevelData (A P (DQ P)) P.r) (j : M.Ty P → SmQ P.r P.TT) (d ℓ : ℕ) (x : A P (DQ P)) : Prop :=
  ∃ (C : ℝ) (T : List (List (A P (DQ P)) × M.Ty P)), 0 ≤ C ∧
    (∀ t ∈ T, t.1.length = ℓ ∧ ∀ h ∈ t.1, h ∈ plusHats L) ∧
    ∀ π q, ‖evQ P (actA P x j π) q‖ * Dabs q ^ d ≤ C * (T.map fun t => ‖evQ P (actA P t.1.prod j t.2) q‖).sum
variable (hTTp : 0 < P.TT) {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
  (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.I4
end S_I4_I7
section S_I4_I8
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {P : M.Par}
end
end Formalism.FourierDecayAlt.P.MAx3.I4
end S_I4_I8
section S_I4_I9
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {P : M.Par}
variable {l : ℕ} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
  {lam : Fin (P.k + 2 * P.r + 1) → ℝ} {α β Lb : ℝ} {Ntot : ℕ}
end
end Formalism.FourierDecayAlt.P.MAx3.I4
end S_I4_I9
section S_I4_I10
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} {S : Type} [Fintype S] [DecidableEq S]
def Rep (L : LevelData (A P (DQ P)) P.r) (G : Set ℂ) (E : ℂ → SlopeTestRemainingChoices S (A P (DQ P))) : Prop :=
  ∃ ts : List ((ℂ → ℂ) × SlopeTestRemainingChoices S (A P (DQ P))), (∀ t ∈ ts, t.2 ∈ UB L S ∧ ∀ Y ∈ G, ContinuousAt t.1 Y) ∧
    ∀ Y, E Y = (ts.map fun t => t.1 Y • t.2).sum
end
end Formalism.FourierDecayAlt.P.MAx3.I4
end S_I4_I10
section S_I4_I11
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} {S : Type} [Fintype S] [DecidableEq S]
def Gbase (P : M.Par) : Set ℂ := {Y | ∀ j ∈ Finset.Icc 1 (P.k - 1), ∀ π : M.Ty P, Y + (M.rho P π j : ℂ) ≠ 0}
def Gw (P : M.Par) (v : List (Letter ℂ S)) : Set ℂ := {Y | Y ∈ Gbase P ∧ ∀ a ∈ v, Y ≠ a.pt}
variable (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.I4
end S_I4_I11
section S_I4_I12
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} {S : Type} [Fintype S] [DecidableEq S]
variable (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.I4
end S_I4_I12
section S_I4_I13
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An Polynomial
noncomputable section
variable {P : M.Par}
section PWBA
variable {L : LevelData (A P (DQ P)) P.r} (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L)
  (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end PWBA
end
end Formalism.FourierDecayAlt.P.MAx3.I4
end S_I4_I13
section S_I4_I14
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable {P : M.Par}
end
end Formalism.FourierDecayAlt.P.MAx3.I4
end S_I4_I14
section S_I4_I15
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
section lists
variable {S : Type} [Fintype S] [DecidableEq S]
end lists
variable {P : M.Par}
end
end Formalism.FourierDecayAlt.P.MAx3.I4
end S_I4_I15
section S_I4_I16
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
noncomputable section
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
  {lam : Fin (P.k + 2 * P.r + 1) → ℝ} {α β Lb : ℝ} {Ntot : ℕ}
end
end Formalism.FourierDecayAlt.P.MAx3.I4
end S_I4_I16
section S_I4_I17
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
noncomputable section
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
  {lam : Fin (P.k + 2 * P.r + 1) → ℝ} {α β Lb : ℝ} {Ntot : ℕ}
def Jbox (α β Lb : ℝ) (n : ℕ) : Set ℝ :=
  Set.Icc (α + (β - α) / 3 + 2 * (n : ℝ) * Lb) (α + (β - α) / 3 + 2 * (n : ℝ) * Lb + Lb)
end
end Formalism.FourierDecayAlt.P.MAx3.I4
end S_I4_I17
section S_I4_I18
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
noncomputable section
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
  {lam : Fin (P.k + 2 * P.r + 1) → ℝ} {α β Lb : ℝ} {Ntot : ℕ}
end
end Formalism.FourierDecayAlt.P.MAx3.I4
end S_I4_I18
section S_I4_I19
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
noncomputable section
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
  {lam : Fin (P.k + 2 * P.r + 1) → ℝ} {α β Lb : ℝ} {Ntot : ℕ}
def kap' (P : M.Par) (l : ℕ) (w : List ℝ) (b : Bool) (i : Iota P w.length) (Y : ℝ) : ℝ :=
  if b then (cs (M.x0 P l (ixOf P w.length i).2) (M.qC P) (MAx3.R.tl w) (ixOf P (w.length + 1) (true, i)).1 *
      xs (M.x0 P l (ixOf P w.length i).2) (MAx3.R.tl w) (ixOf P (w.length + 1) (true, i)).1 (Y : ℂ)).re
  else (cs (M.x0 P l (ixOf P w.length i).2) (M.qC P) (MAx3.R.tl w) (ixOf P (w.length + 1) (false, i)).1 *
      (qw (M.qC P) (MAx3.R.tl w) (Y : ℂ) /
        xs (M.x0 P l (ixOf P w.length i).2) (MAx3.R.tl w) (ixOf P (w.length + 1) (false, i)).1 ((Y : ℂ) + 1))).re
end
end Formalism.FourierDecayAlt.P.MAx3.I4
end S_I4_I19
section S_I4_I21
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
noncomputable section
variable {P : M.Par}
def BdF {N : ℕ} (BA BR : Iota P N → Qp P.r P.TT → ℝ) (E : ℝ) : Bool × Iota P N → Qp P.r P.TT → ℝ :=
  fun a q => if a.1 then BR a.2 q + |E| * ∑ i', BA i' q else BA a.2 q
end
end Formalism.FourierDecayAlt.P.MAx3.I4
end S_I4_I21
section S_I4_I22
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
noncomputable section
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r}
end
end Formalism.FourierDecayAlt.P.MAx3.I4
end S_I4_I22
section S_I4_I20
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
end Formalism.FourierDecayAlt.P
end S_I4_I20
section S_L_L1
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet
noncomputable section
variable (P : M.Par)
end
end Formalism.FourierDecayAlt.P.MAx3.L
end S_L_L1
section S_PG_PG1
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.PG
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable (P : M.Par)
end
end Formalism.FourierDecayAlt.P.MAx3.PG
end S_PG_PG1
section S_PG_PG2
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.PG
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.G
noncomputable section
section Poly
variable {R : Type} [Ring R] [Algebra ℂ R]
end Poly
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hTT : 0 ≤ P.TT) (hL : IsModelLevel P (DQ P) L)
  (hLaw : (DQ P).Laws P.TT)
include hTT hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.PG
end S_PG_PG2
section S_PG_PG3
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.PG
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.G
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r}
def CP (L : LevelData (A P (DQ P)) P.r) (d ℓ : ℕ) (x : A P (DQ P)) : Prop :=
  ∃ (K : ℕ) (c : ℕ → A P (DQ P)), (∀ k, c k ∈ NormalFormTwo L (I4.SB L) d ℓ) ∧
    ∀ s : ℝ, Gs P (-s) * x * Gs P s = ∑ k ∈ Finset.range (K + 1), ((s : ℂ) ^ k) • c k
variable (hTT : 0 ≤ P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTT hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.PG
end S_PG_PG3
section S_PG_PG4
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.PG
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.G
noncomputable section
variable {P : M.Par}
def chi (c : LE.Cut) (ε : ℝ) : ℝ → ℝ := fun x => c.sc ε 1 x
variable {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL
include hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.PG
end S_PG_PG4
section S_PG_PG5
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.PG
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.G
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L)
  (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.PG
end S_PG_PG5
section S_PG_PG6
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.PG
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.G Formalism.FourierDecayAlt.Wd
  Formalism.FourierDecayAlt.Fr MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.PG
end S_PG_PG6
section S_PG_PG7
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.PG
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.G MeasureTheory
noncomputable section
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.PG
end S_PG_PG7
section S_PG_PG8
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.PG
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.G Formalism.FourierDecayAlt.Wd
  Formalism.FourierDecayAlt.Fr MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.PG
end S_PG_PG8
section S_PG_PG9
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory Formalism.FourierDecayAlt.P.MAx3.PG
end Formalism.FourierDecayAlt.P
end S_PG_PG9
section S_Z_Z1
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.I4 Matrix
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} {l : ℕ} (hL : IsModelLevel P (DQ P) L)
  (hLaw : (DQ P).Laws P.TT) (hS : SitesOK (K := ℂ) (startM P (DQ P) l).QQ (sites P (DQ P)))
  (hFr : ∀ w : List ℝ, M.CutWord P l (wordP w) → IsFrame L (ofWord L (startM P (DQ P) l) (wordP w)))
include hL hLaw hS hFr
end
end Formalism.FourierDecayAlt.P.MAx3.Z
end S_Z_Z1
section S_Z_Z2
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.I4 Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
noncomputable section
variable {P : M.Par}
def IsFn2 (x : A P (DQ P)) (g gb : Qp P.r P.TT → ℂ) : Prop :=
  ∃ F Fb : SmQ P.r P.TT, x = sc P (DQ P) ((DQ P).fnP F Fb) ∧ (∀ q, evQ P F q = g q) ∧ ∀ q, evQ P Fb q = gb q
variable (hTT : 0 < P.TT) {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTT hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.Z
end S_Z_Z2
section S_Z_Z3
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.I4 Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
section Abs
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
end Abs
variable {P : M.Par}
def NFD (L : LevelData (A P (DQ P)) P.r) (N : ℕ) : Submodule ℂ (A P (DQ P)) :=
  Submodule.span ℂ {x | ∃ (b : A P (DQ P)) (H : List (A P (DQ P))), b ∈ SB L ∧ (∀ h ∈ H, h ∈ plusHats L) ∧
    H.length = N ∧ x = b * L.Dbi ^ N * H.prod}
variable {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.Z
end S_Z_Z3
section S_L_L2
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet
noncomputable section
variable (P : M.Par)
def Fq (φ : ℝ → ℝ) (q : ℕ) : (DQ P).Pr := (DQ P).fnP (Phi P φ q) (Phi P φ q)
def asS (f : (DQ P).R) : SmQ P.r P.TT := f
end
end Formalism.FourierDecayAlt.P.MAx3.L
end S_L_L2
section S_L_L3
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet
noncomputable section
variable (P : M.Par)
end
end Formalism.FourierDecayAlt.P.MAx3.L
end S_L_L3
section S_L_L4
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.G
noncomputable section
variable (P : M.Par)
def prSub2 : Subalgebra ℂ (DQ P).Pr where
  carrier := {a | a.2.unop ∈ okSub P}
  mul_mem' {a b} ha hb := by show b.2.unop * a.2.unop ∈ okSub P; exact mul_mem hb ha
  add_mem' {a b} ha hb := by show a.2.unop + b.2.unop ∈ okSub P; exact add_mem ha hb
  algebraMap_mem' z := Subalgebra.algebraMap_mem (okSub P) (starRingEnd ℂ z)
abbrev JetMatrixAlgebra : Subalgebra ℂ (A P (DQ P)) := matSub (prSub P ⊓ prSub2 P) (M.Ty P)
section Lev
variable {P} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
include hL
end Lev
end
end Formalism.FourierDecayAlt.P.MAx3.L
end S_L_L4
section S_L_L5
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.G
noncomputable section
section Conj
variable {P : M.Par} (hTT : 0 ≤ P.TT) {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
include hTT hL
end Conj
section Poly
variable (P : M.Par) (L : LevelData (A P (DQ P)) P.r) (Y0 : ℂ)
end Poly
end
end Formalism.FourierDecayAlt.P.MAx3.L
end S_L_L5
section S_AD_AD1
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L
noncomputable section
def admitted (φ : ℝ → ℝ) : Prop :=
  LE.SmoothLog φ ∧ (∃ ε > 0, ∀ x, x ≤ ε → φ x = 0) ∧ ∀ p, ∃ C, ∀ x, 0 < x → |LE.ld p φ x| ≤ C
def tr (ε : ℝ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ ε then 0 else ψ x
end
end Formalism.FourierDecayAlt.P.MAx3.AD
end S_AD_AD1
section S_AD_AD2
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L
noncomputable section
variable (P : M.Par)
def Ph (φ : ℝ → ℝ) : A P (DQ P) := sc P (DQ P) (Fq P φ 0)
end
end Formalism.FourierDecayAlt.P.MAx3.AD
end S_AD_AD2
section S_K_K1
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} {L : LevelData A r} {S : Submonoid A}
def Term3 (L : LevelData A r) (S : Submonoid A) (Hs : Set A) (d ℓ : ℕ) : Set A :=
  {x | ∃ b ∈ S, ∃ (i i' : ℕ) (H : List A), i + i' = d ∧ H.length = ℓ ∧ (∀ h ∈ H, h ∈ Hs) ∧ x = tm L b i i' H}
def NormalFormThree (L : LevelData A r) (S : Submonoid A) (Hs : Set A) (d ℓ : ℕ) : Submodule ℂ A :=
  Submodule.span ℂ (Term3 L S Hs d ℓ)
variable {Hs : Set A}
end Formalism.FourierDecayAlt.P.MAx3.K
end S_K_K1
section S_K_K2
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
end Formalism.FourierDecayAlt.P.MAx3.K
end S_K_K2
section S_K_K3
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} {L : LevelData A r} {S : Submonoid A} {Hs : Set A}
def minusHats (L : LevelData A r) : Set A := Set.range L.Ahatv ∪ Set.range L.R0v
structure HypV (L : LevelData A r) (S : Submonoid A) : Prop where
  ahatv : ∀ b ∈ S, ∃ t : ℂ, ∀ Y, L.Ahatv Y * b = b * L.Ahatv (Y + t)
  r0v : ∀ b ∈ S, ∀ Y, ∃ (t : ℂ) (ts : List (ℂ × A × ℂ)), (∀ x ∈ ts, x.2.1 ∈ S) ∧
    L.R0v Y * b = b * L.R0v (Y + t) + (ts.map fun x => x.1 • (x.2.1 * L.Ahatv x.2.2)).sum
  drv : L.Dr * L.Dbi ∈ S
def RaisingVariantCommutesModulo (L : LevelData A r) (M : Set A) (b : A) : Prop :=
  ∀ Y, ∃ (t : ℂ) (ts : List (ℂ × A × ℂ)), (∀ x ∈ ts, x.2.1 ∈ M) ∧
    L.R0v Y * b = b * L.R0v (Y + t) + (ts.map fun x => x.1 • (x.2.1 * L.Ahatv x.2.2)).sum
end Formalism.FourierDecayAlt.P.MAx3.K
end S_K_K3
section S_K_K4
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H
section Abs
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
end Abs
end Formalism.FourierDecayAlt.P.MAx3.K
end S_K_K4
section S_K_K5
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL
include hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.K
end S_K_K5
section S_Q_Q1
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.Q
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Matrix
noncomputable section
section Abs
variable {A : Type} [Ring A]
end Abs
end
end Formalism.FourierDecayAlt.P.MAx3.Q
end S_Q_Q1
section S_Q_Q2
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.Q
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Matrix Formalism.FourierDecayAlt.P.MAx3.H
noncomputable section
section Abs
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
end Abs
end
end Formalism.FourierDecayAlt.P.MAx3.Q
end S_Q_Q2
section S_Q_Q3
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.Q
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Matrix Formalism.FourierDecayAlt.P.MAx3.H
open Formalism.FourierDecayAlt.P.MAx2.Jet (matSub matrix_two_mem_sub)
noncomputable section
section Abs
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
def siteC (l : Fin r) : Subalgebra ℂ A := Subalgebra.centralizer ℂ {L.pb l, L.cb l, L.cbi l}
end Abs
end
end Formalism.FourierDecayAlt.P.MAx3.Q
end S_Q_Q3
section S_Q_Q4
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.Q
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Matrix Formalism.FourierDecayAlt.P.MAx3.H
open Formalism.FourierDecayAlt.P.MAx2.Jet (matSub matrix_two_mem_sub)
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.Q
end S_Q_Q4
section S_Q_Q5
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.Q
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Matrix Formalism.FourierDecayAlt.P.MAx3.H
noncomputable section
section Abs
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
end Abs
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.Q
end S_Q_Q5
section S_AD_AD3
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L
noncomputable section
variable (P : M.Par) (L : LevelData (A P (DQ P)) P.r)
def Gen (k : ℕ) : Set (A P (DQ P)) :=
  {x | ∃ (φ : ℝ → ℝ) (b : A P (DQ P)) (v : List (A P (DQ P))), admitted φ ∧ b ∈ Submonoid.closure (bddSet P L) ∧
    (∀ h ∈ v, h ∈ hatSet P L) ∧ v.length ≤ k ∧ x = Ph P φ * b * v.prod}
def Z (k : ℕ) : Submodule ℂ (A P (DQ P)) := Submodule.span ℂ (Gen P L k)
def HB : Submodule ℂ (A P (DQ P)) :=
  Submodule.span ℂ {x | ∃ b h, b ∈ Submonoid.closure (bddSet P L) ∧ h ∈ hatSet P L ∧ x = b * h}
variable {P L}
variable (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.AD
end S_AD_AD3
section S_AD_AD4
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r}
variable (hTT : 0 ≤ P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTT hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.AD
end S_AD_AD4
section S_AD_AD5
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L MeasureTheory
open ComplexConjugate
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
end
end Formalism.FourierDecayAlt.P.MAx3.AD
end S_AD_AD5
section S_Z_Z4
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.I4 Formalism.FourierDecayAlt.P.MAx3.AD Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par}
def IsFnP (x : A P (DQ P)) : Prop := ∃ F Fb : SmQ P.r P.TT, x = sc P (DQ P) ((DQ P).fnP F Fb)
theorem isFnP_mul {x y : A P (DQ P)} (hx : IsFnP x) (hy : IsFnP y) : IsFnP (x * y) := by
  obtain ⟨F, Fb, rfl⟩ := hx; obtain ⟨H, Hb, rfl⟩ := hy
  exact ⟨F * H, Fb * Hb, by rw [Formalism.FourierDecayAlt.P.MAx3.G.sc_mul P]; exact congrArg (sc P (DQ P)) (MAx1.multiplierPair_mul (DQ P) F Fb H Hb)⟩
theorem isFnP_comm {x y : A P (DQ P)} (hx : IsFnP x) (hy : IsFnP y) : x * y = y * x := by
  obtain ⟨F, Fb, rfl⟩ := hx; obtain ⟨H, Hb, rfl⟩ := hy
  rw [Formalism.FourierDecayAlt.P.MAx3.G.sc_mul P, Formalism.FourierDecayAlt.P.MAx3.G.sc_mul P]
  congr 1
  refine (MAx1.multiplierPair_mul (DQ P) F Fb H Hb).trans ((congrArg₂ (DQ P).fnP (mul_comm F H) (mul_comm Fb Hb)).trans
    (MAx1.multiplierPair_mul (DQ P) H Hb F Fb).symm)
theorem isFnP_Gs (t : ℝ) : IsFnP (G.Gs P t) := ⟨_, _, rfl⟩
variable {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
include hL
theorem fns_fnP {x : A P (DQ P)} (hx : x ∈ L.fns) : IsFnP x := by
  obtain ⟨-, -, hc, hci, hcb, hcbi, hz, hzi, hzb, hzbi, hg, hgi, -⟩ := hL
  simp only [LevelData.fns, Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with ((((⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl))
  · rw [hc]; exact ⟨_, _, rfl⟩
  · rw [hci]; exact ⟨_, _, rfl⟩
  · rw [hcb]; exact ⟨_, _, rfl⟩
  · rw [hcbi]; exact ⟨_, _, rfl⟩
  · rw [hz]; exact ⟨_, _, rfl⟩
  · rw [hzi]; exact ⟨_, _, rfl⟩
  · rw [hzb]; exact ⟨_, _, rfl⟩
  · rw [hzbi]; exact ⟨_, _, rfl⟩
  · rw [hg]; exact ⟨_, _, rfl⟩
  · rw [hgi]; exact ⟨_, _, rfl⟩
theorem isMultiplierPair_list_prod {l : List (A P (DQ P))} (h : ∀ x ∈ l, x ∈ L.fns) : IsFnP l.prod := by
  induction l with
  | nil =>
    refine ⟨(1 : (DQ P).R), (1 : (DQ P).R), ?_⟩
    rw [List.prod_nil, MAx1.multiplierPair_one]
    show (1 : A P (DQ P)) = Matrix.scalar (M.Ty P) 1
    rw [map_one]
  | cons a l ih => rw [List.prod_cons]; exact isFnP_mul (fns_fnP hL (h a (by simp))) (ih fun x hx => h x (by simp [hx]))
theorem fnP_D : IsFnP L.D ∧ IsFnP L.Di ∧ IsFnP L.Db ∧ IsFnP L.Dbi ∧ IsFnP L.Dr ∧ IsFnP L.Dri ∧ IsFnP L.Drb ∧
    IsFnP L.Drbi := by
  have hDr : IsFnP L.Dr := isMultiplierPair_list_prod hL fun x hx => by obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hx; exact m_c L l
  have hDri : IsFnP L.Dri := isMultiplierPair_list_prod hL fun x hx => by obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hx; exact m_ci L l
  have hDrb : IsFnP L.Drb := isMultiplierPair_list_prod hL fun x hx => by obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hx; exact m_cb L l
  have hDrbi : IsFnP L.Drbi := isMultiplierPair_list_prod hL fun x hx => by obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hx; exact m_cbi L l
  exact ⟨isFnP_mul hDr (fns_fnP hL (m_ζ L)), isFnP_mul (fns_fnP hL (m_ζi L)) hDri,
    isFnP_mul hDrb (fns_fnP hL (m_ζb L)), isFnP_mul (fns_fnP hL (m_ζbi L)) hDrbi, hDr, hDri, hDrb, hDrbi⟩
variable (hLaw : (DQ P).Laws P.TT)
include hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.Z
end S_Z_Z4
section S_Z_Z5
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.I4 Formalism.FourierDecayAlt.P.MAx3.AD Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r}
variable (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.Z
end S_Z_Z5
section S_Z_Z6
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.I4 Formalism.FourierDecayAlt.P.MAx3.AD Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.Z
end S_Z_Z6
section S_Z_Z7
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.I4 Formalism.FourierDecayAlt.P.MAx3.AD Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L)
  (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.Z
end S_Z_Z7
section S_I1_P1
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I1
open Finset
noncomputable section
section Gen
variable {R : Type} [Ring R] [Algebra ℂ R]
def PR (f : ℝ → R) (d : ℕ) : Prop := ∃ a : ℕ → R, ∀ s : ℝ, f s = ∑ k ∈ range (d + 1), ((s : ℂ) ^ k) • a k
end Gen
section Scalar
end Scalar
end
end Formalism.FourierDecayAlt.P.MAx3.I1
end S_I1_P1
section S_I1_P2
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I1
open Finset Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Polynomial
noncomputable section
variable (P : M.Par) (D : DAlg P.r)
end
end Formalism.FourierDecayAlt.P.MAx3.I1
end S_I1_P2
section S_I1_P3
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I1
open Finset Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Wd Matrix
noncomputable section
section Gen
variable {R : Type} [Ring R] [Algebra ℂ R]
end Gen
variable (P : M.Par) (D : DAlg P.r)
end
end Formalism.FourierDecayAlt.P.MAx3.I1
end S_I1_P3
section S_I1_P4
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I1
open Finset
noncomputable section
section Gen
variable {R : Type} [Ring R] [Algebra ℂ R]
def Kp (n : ℕ) (K : ℕ → R) {N : ℕ} (κ : Fin N → Fin (n + 1)) : R :=
  ((List.ofFn fun a => K (κ a)).reverse).prod
def mono {N n : ℕ} (κ : Fin N → Fin (n + 1)) (Y : Fin N → ℝ) : ℂ := ∏ a, ((Y a : ℂ) ^ (κ a : ℕ))
end Gen
end
end Formalism.FourierDecayAlt.P.MAx3.I1
end S_I1_P4
section S_I1_P5
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I1
open Finset Matrix
noncomputable section
variable {n N : ℕ} (t : Fin N → Fin (n + 1) → ℝ)
def Vd (a : Fin N) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.vandermonde fun i => (t a i : ℂ)
def Wt (κ m : Fin N → Fin (n + 1)) : ℂ := ∏ a, (Vd t a)⁻¹ (κ a) (m a)
def gp (m : Fin N → Fin (n + 1)) : Fin N → ℝ := fun a => t a (m a)
end
end Formalism.FourierDecayAlt.P.MAx3.I1
end S_I1_P5
section S_I1_P6
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I1
open Finset Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd MeasureTheory ComplexConjugate
noncomputable section
def prodC (P : M.Par) (l : ℕ) {N : ℕ} (Y : Fin N → ℝ) : A P (DQ P) :=
  ((List.ofFn fun a => C0 (startM P (DQ P) l).QQ (sites P (DQ P)) ((Y a : ℝ) : ℂ)).reverse).prod
def IntHyp : Prop :=
  ∀ (P : M.Par) (l : ℕ) (L : LevelData (A P (DQ P)) P.r) (j : M.Ty P → SmQ P.r P.TT)
    (lam : Fin (P.k + 2 * P.r + 1) → ℝ) (α β Lb : ℝ) (c : LE.Cut) (Ntot : ℕ), Hyps P l L j lam α β Lb Ntot →
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, N ≤ Ntot → ∀ Y : Fin N → ℝ,
      (∀ a : Fin N, Y a ∈ (sysQ P l L j lam α β Lb c Ntot).box (N - 1 - (a : ℕ))) →
      ∀ π : M.Ty P, Integrable (fun q => evQ P (actA P (prodC P l Y) (chiJ P j c ε) π) q *
        conj (evQ P (chiJ P j c ε π) q)) (mu0 P.r P.TT)
section Lin
variable (P : M.Par)
end Lin
end
end Formalism.FourierDecayAlt.P.MAx3.I1
end S_I1_P6
section S_I1_P7
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I1
open Finset Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd MeasureTheory ComplexConjugate
noncomputable section
def ex {N n : ℕ} (κ : Fin N → Fin (n + 1)) : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a => (κ a : ℕ)
end
end Formalism.FourierDecayAlt.P.MAx3.I1
end S_I1_P7
section S_I1_P8
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.I1
open Finset Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd MeasureTheory ComplexConjugate
noncomputable section
def IntForm : Prop :=
  ForWords fun P l L j _ _ _ _ c _ N Y ε => ∀ π : M.Ty P,
    Integrable (fun q => evQ P (actA P (∑ e, ∑ e', star (gRing P l L Y e) * dRing P l L Y e e' * gRing P l L Y e')
      (chiJ P j c ε) π) q * conj (evQ P (chiJ P j c ε π) q)) (mu0 P.r P.TT)
end
end Formalism.FourierDecayAlt.P.MAx3.I1
end S_I1_P8
section S_AD_AD6
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L MeasureTheory
open ComplexConjugate
noncomputable section
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
variable (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.AD
end S_AD_AD6
section S_Z_Z8
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt.P.MAx3.L
open ComplexConjugate
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L)
  (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.Z
end S_Z_Z8
section S_Z_Z9
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt.P.MAx3.L
open ComplexConjugate
noncomputable section
end
end Formalism.FourierDecayAlt.P.MAx3.Z
end S_Z_Z9
section S_Z_Z10
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt.P.MAx3.L
open ComplexConjugate
noncomputable section
end
end Formalism.FourierDecayAlt.P.MAx3.Z
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P
end S_Z_Z10
section S_AD_AD7
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L MeasureTheory
open ComplexConjugate
noncomputable section
variable {P : M.Par}
def SqB (B : Qp P.r P.TT → ℝ) : Prop :=
  Continuous B ∧ (∀ q, 0 ≤ B q) ∧ Integrable (fun q => B q ^ 2) (mu0 P.r P.TT)
variable {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
variable (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.AD
end S_AD_AD7
section S_AD_AD8
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L MeasureTheory
open ComplexConjugate
noncomputable section
variable {P : M.Par}
def SA (x : A P (DQ P)) (Mx : Qp P.r P.TT → Matrix (M.Ty P) (M.Ty P) ℂ) : Prop :=
  (∀ (f : M.Ty P → SmQ P.r P.TT) q π, evQ P (actA P x f π) q = ∑ π', Mx q π π' * evQ P (f π') q) ∧
  (∀ (f : M.Ty P → SmQ P.r P.TT) q π, evQ P (actA P (star x) f π) q = ∑ π', conj (Mx q π' π) * evQ P (f π') q)
def CF (x : A P (DQ P)) (g : Qp P.r P.TT → ℂ) : Prop :=
  ∃ F Fb : (DQ P).R, x = sc P (DQ P) ((DQ P).fnP F Fb) ∧ (∀ q, evQ P (asS P F) q = g q) ∧
    ∀ q, evQ P (asS P Fb) q = conj (g q)
end
end Formalism.FourierDecayAlt.P.MAx3.AD
end S_AD_AD8
section S_AD_AD9
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L MeasureTheory
open ComplexConjugate
noncomputable section
variable {P : M.Par}
def SAB (x : A P (DQ P)) (C : ℝ) : Prop :=
  ∃ Mx : Qp P.r P.TT → Matrix (M.Ty P) (M.Ty P) ℂ, SA x Mx ∧ 0 ≤ C ∧ ∀ q π π', ‖Mx q π π'‖ ≤ C
variable (hTT : 0 ≤ P.TT) {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
include hTT hL
end
end Formalism.FourierDecayAlt.P.MAx3.AD
end S_AD_AD9
section S_AD_AD10
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L MeasureTheory
open ComplexConjugate
noncomputable section
variable {P : M.Par}
def EC (w : (DQ P).Pr) : Submonoid (A P (DQ P)) where
  carrier := {x | ∀ π π', w * x π π' = x π π' * w}
  mul_mem' {x y} hx hy π π' := by
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  one_mem' π π' := by simp only [Matrix.one_apply]; split_ifs <;> simp
variable (hTTp : 0 < P.TT) {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.AD
end S_AD_AD10
section S_AD_AD11
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L
open MeasureTheory ComplexConjugate
noncomputable section
variable {P : M.Par}
def Good (ψ : ℝ → ℝ) : Prop := LE.SmoothLog ψ ∧ ∀ p, ∃ C, ∀ x, 0 < x → |LE.ld p ψ x| ≤ C
variable {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.AD
end S_AD_AD11
section S_AD_AD12
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L
open MeasureTheory ComplexConjugate
noncomputable section
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.AD
end S_AD_AD12
section S_AD_AD13
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L
open MeasureTheory ComplexConjugate
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.AD
end S_AD_AD13
section S_AD_AD14
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L
open MeasureTheory ComplexConjugate
noncomputable section
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
variable (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.AD
end S_AD_AD14
section S_Z_Z11
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R MeasureTheory Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.AD Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt.P.RuleGD
open ComplexConjugate
noncomputable section
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
def QA (L : LevelData (A P (DQ P)) P.r) (j : M.Ty P → SmQ P.r P.TT) (a w : A P (DQ P)) : Prop :=
  (∀ π, Integrable (fun q => evQ P (actA P a j π) q * conj (evQ P (actA P w j π) q)) (mu0 P.r P.TT)) ∧
  (∀ π, Integrable (fun q => evQ P (actA P (star w * a) j π) q * conj (evQ P (j π) q)) (mu0 P.r P.TT)) ∧
  ipA P (actA P a j) (actA P w j) = ipA P (actA P (star w * a) j) j
end
end Formalism.FourierDecayAlt.P.MAx3.Z
end S_Z_Z11
section S_Z_Z12
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R MeasureTheory Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.AD Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt.P.RuleGD
open ComplexConjugate
open Formalism.FourierDecayAlt.P.MAx2.Jet (Phi)
open Formalism.FourierDecayAlt.P.MAx3.I4 (SB)
noncomputable section
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
variable (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.Z
end S_Z_Z12
section S_Z_Z13
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt.P.MAx3.L
open ComplexConjugate
noncomputable section
end
end Formalism.FourierDecayAlt.P.MAx3.Z
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt.P.MAx3.Z
end Formalism.FourierDecayAlt.P
end S_Z_Z13
section S_AB_AB1
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.K
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r) (S : Submonoid A)
def MS (n k : ℕ) : Submodule ℂ A :=
  Submodule.span ℂ {x | ∃ β X, β ∈ S ∧ X ∈ minusHats L ∧ x = β * (L.D ^ n * L.Dbi ^ k) * X}
variable {L S}
end Formalism.FourierDecayAlt.P.MAx3.AB
end S_AB_AB1
section S_AD_AD15
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L
open MeasureTheory ComplexConjugate
noncomputable section
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
variable (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
def CanonTerm (L : LevelData (A P (DQ P)) P.r) (m : ℕ) (a : A P (DQ P)) (t : ℂ × A P (DQ P) × A P (DQ P) × List (A P (DQ P))) :
    Prop :=
  t.2.1 ∈ Submonoid.closure (bddSet P L) ∧ (∃ g, CF t.2.2.1 g) ∧ (∀ x ∈ t.2.2.2, x ∈ hatSet P L) ∧
    ∃ k, k + t.2.2.2.length ≤ m ∧ star t.2.2.1 * a ∈ Z P L k
def canonSum (ts : List (ℂ × A P (DQ P) × A P (DQ P) × List (A P (DQ P)))) : A P (DQ P) :=
  (ts.map fun t => t.1 • (t.2.1 * t.2.2.1 * t.2.2.2.prod)).sum
end
end Formalism.FourierDecayAlt.P.MAx3.AD
end S_AD_AD15
section S_AB_AB2
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L)
  (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
def MSG (L : LevelData (A P (DQ P)) P.r) (n k m : ℕ) : Submodule ℂ (A P (DQ P)) :=
  Submodule.span ℂ {x | ∃ β X, β ∈ Formalism.FourierDecayAlt.P.MAx3.I4.SB L ∧ X ∈ minusHats L ∧
    x = β * (L.D ^ n * L.Dbi ^ k) * G.Gs P (-1) ^ m * X}
end
end Formalism.FourierDecayAlt.P.MAx3.AB
end S_AB_AB2
section S_AB_AB3
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L)
  (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.AB
end S_AB_AB3
section S_AB_AB4
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
noncomputable section
variable {P : M.Par}
abbrev FnS (P : M.Par) : Subring (A P (DQ P)) := Subring.closure {x | IsFnP x}
instance : CommRing (FnS P) := Subring.closureCommRingOfComm fun x hx y hy => isFnP_comm hx hy
def f (x : A P (DQ P)) (hx : IsFnP x) : FnS P := ⟨x, Subring.subset_closure hx⟩
variable {L : LevelData (A P (DQ P)) P.r} (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L)
  (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
theorem fnPs : IsFnP L.D ∧ IsFnP L.Di ∧ IsFnP L.Db ∧ IsFnP L.Dbi ∧ IsFnP (G.Gs P (-1)) ∧
    IsFnP (L.ζ * L.ζb * L.GGi) := by
  obtain ⟨hD, hDi, hDb, hDbi, -⟩ := fnP_D hL
  exact ⟨hD, hDi, hDb, hDbi, isFnP_Gs (-1),
    isFnP_mul (isFnP_mul (fns_fnP hL (m_ζ L)) (fns_fnP hL (m_ζb L))) (fns_fnP hL (m_GGi L))⟩
end
end Formalism.FourierDecayAlt.P.MAx3.AB
end S_AB_AB4
section S_AD_AD16
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L
open MeasureTheory ComplexConjugate
noncomputable section
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
variable (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.AD
end S_AD_AD16
section S_AB_AB5
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
  (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.AB
end S_AB_AB5
section S_AB_AB6
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
  (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.AB
end S_AB_AB6
section S_AB_AB7
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
  (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.AB
end S_AB_AB7
section S_AB_AB8
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
  (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.AB
end S_AB_AB8
section S_AB_AB9
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
  (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.AB
end S_AB_AB9
section S_AB_AB10
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
  (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.AB
end S_AB_AB10
section S_AB_AB11
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
  (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
end
end Formalism.FourierDecayAlt.P.MAx3.AB
end S_AB_AB11
section S_AB_AB12
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
open ComplexConjugate
noncomputable section
variable {P : M.Par}
end
end Formalism.FourierDecayAlt.P.MAx3.AB
end S_AB_AB12
section S_AB_AB13
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
open ComplexConjugate
noncomputable section
variable (P : M.Par) (l : ℕ) (L : LevelData (A P (DQ P)) P.r) (w : List ℝ) (Y : ℝ) (ψ : ℝ → ℝ)
def xv (e : Ix (Fin w.length)) : A P (DQ P) := F.gRw P (DQ P) L l w e
def gb (b : Bool) : SlopeTestRemainingChoices (Fin w.length) (A P (DQ P)) := if b then g2 P l L w Y else g1 P L w Y
def yv (b : Bool) (e : Ix (Fin w.length)) : A P (DQ P) := ∑ e', gb P l L w Y b e e' * xv P l L w e'
def vv (e : Ix (Fin w.length)) : A P (DQ P) := Ph P ψ * xv P l L w e
def yv' (b : Bool) (e : Ix (Fin w.length)) : A P (DQ P) := ∑ e', gb P l L w Y b e e' * vv P l L w ψ e'
def κv (b : Bool) (e : Ix (Fin w.length)) : M.Ty P → ℂ := fun π =>
  ((cs (M.x0 P l π) (M.qC P) (wordP (Y :: w)) (Fin.snoc (α := fun _ => Fin 2) e (if b then 1 else 0))).re : ℂ)
def uv (b : Bool) (e : Ix (Fin w.length)) : A P (DQ P) :=
  (L.ζ * L.ζb * L.GGi) ^ (w.length + 1) * kap P (DQ P) (κv P l w Y b e) * yv P l L w Y b e
def zv (e : Ix (Fin w.length)) : A P (DQ P) :=
  ∑ e', (star (g1 P L w Y)) e e' * uv P l L w Y false e' + ∑ e', (star (g2 P l L w Y)) e e' * uv P l L w Y true e'
variable {P l L w Y ψ} {j : M.Ty P → SmQ P.r P.TT}
variable (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
  (hS : SitesOK (K := ℂ) (startM P (DQ P) l).QQ (sites P (DQ P)))
  (hFr : ∀ w : List ℝ, M.CutWord P l (wordP w) → IsFrame L (ofWord L (startM P (DQ P) l) (wordP w)))
  (hcw : M.CutWord P l (wordP w))
include hTTp hL hLaw hS hFr hcw
end
end Formalism.FourierDecayAlt.P.MAx3.AB
end S_AB_AB13
section S_AB_AB14
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
open ComplexConjugate
noncomputable section
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r} {w : List ℝ} {Y : ℝ} {j : M.Ty P → SmQ P.r P.TT}
variable (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
  (hS : SitesOK (K := ℂ) (startM P (DQ P) l).QQ (sites P (DQ P)))
  (hFr : ∀ w : List ℝ, M.CutWord P l (wordP w) → IsFrame L (ofWord L (startM P (DQ P) l) (wordP w)))
  (hcw : M.CutWord P l (wordP w))
include hTTp hL hLaw hS hFr hcw
end
end Formalism.FourierDecayAlt.P.MAx3.AB
end S_AB_AB14
section S_AB_AB15
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
open ComplexConjugate
noncomputable section
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r} {w : List ℝ} {Y : ℝ} {ψ : ℝ → ℝ}
end
end Formalism.FourierDecayAlt.P.MAx3.AB
end S_AB_AB15
section S_AB_AB16
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
open ComplexConjugate
noncomputable section
end
end Formalism.FourierDecayAlt.P.MAx3.AB
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD Formalism.FourierDecayAlt.P.MAx3.AB
open ComplexConjugate
end Formalism.FourierDecayAlt.P
end S_AB_AB16
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P


