-- Prove2me | Definitions.hex_46.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParamCommF
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_ParamCommF
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:06:47.405486+00:00
-- url     : https://prove2.me/theorems/46e3f46e-e3b5-5d01-8741-d5a32c0c08ab
-- title:
--   Param Comm F
-- statement:
--   Definitions and structural lemmas for Param Comm F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParamCommF.lean

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Theorems.hex_2c.hex_26.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_add
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_6d.hex_12.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_smul
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_a8.hex_67.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_add
import Theorems.hex_8a.hex_08.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_add
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_b2.hex_ac.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_add
import Theorems.hex_b6.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_smul
import Theorems.hex_9d.hex_96.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_add
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_81.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_add
import Theorems.hex_6d.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_smul
import Theorems.hex_60.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_add
import Theorems.hex_43.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_add
import Theorems.hex_5f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_smul
import Theorems.hex_ff.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_add
import Theorems.hex_37.hex_a1.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_add
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_b9.hex_8d.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.WirtingerOperators
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
abbrev MJ (j : ℕ) : Type := Matrix (Fin j) (Fin j) ℂ
def levi (k r j : ℕ) (x : MJ j) : Q.Mx k r := Matrix.of fun p q =>
  if hp : p.val < j then (if hq : q.val < j then x ⟨p.val, hp⟩ ⟨q.val, hq⟩ else 0)
  else if hp' : 2 * r + k < p.val + j then
    (if hq' : 2 * r + k < q.val + j then
      -conj (x ⟨2 * r + k - q.val, by omega⟩ ⟨2 * r + k - p.val, by omega⟩) else 0)
  else 0
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
def EZ {j : ℕ} (a b : Fin j) (h : MJ j → E) : MJ j → E := fun Z =>
  RdV ((1 / 2 : ℂ) • Matrix.single a b (1 : ℂ)) h Z +
    Complex.I • RdV ((1 / (2 * Complex.I)) • Matrix.single a b (1 : ℂ)) h Z
def EZs {j : ℕ} (a b : Fin j) (h : MJ j → E) : MJ j → E := fun Z =>
  RdV (-(1 / 2 : ℂ) • Matrix.single b a (1 : ℂ)) h Z +
    Complex.I • RdV ((1 / (2 * Complex.I)) • Matrix.single b a (1 : ℂ)) h Z
def ParamCommF {j : ℕ} (T : (MJ j → E) → (MJ j → E)) : Prop :=
  ∀ (U : Set (ℂ × (Fin j → Fin j → ℂ))) (κ : ℂ → MJ j → E), IsOpen U →
    U ⊆ {q | (Matrix.of q.2).det ≠ 0} →
    ContDiffOn ℝ ∞ (fun q : ℂ × (Fin j → Fin j → ℂ) => κ q.1 (Matrix.of q.2)) U →
    ContDiffOn ℝ ∞ (fun q : ℂ × (Fin j → Fin j → ℂ) => T (κ q.1) (Matrix.of q.2)) U ∧
    ∀ q ∈ U, PBP.dz (fun τ => T (κ τ) (Matrix.of q.2)) q.1 = T (fun Z => PBP.dz (fun τ => κ τ Z) q.1) (Matrix.of q.2) ∧
      PBP.dzb (fun τ => T (κ τ) (Matrix.of q.2)) q.1 = T (fun Z => PBP.dzb (fun τ => κ τ Z) q.1) (Matrix.of q.2)
structure ZOp {j : ℕ} (T : (MJ j → E) → MJ j → E) : Prop where
  loc : ∀ (h₁ h₂ : MJ j → E) (Z : MJ j), h₁ =ᶠ[𝓝 Z] h₂ → T h₁ Z = T h₂ Z
  add : ∀ (V : Set (MJ j)) (h₁ h₂ : MJ j → E), IsOpen V → V ⊆ {Z | Z.det ≠ 0} → ContDiffOn ℝ ∞ h₁ V →
    ContDiffOn ℝ ∞ h₂ V → ∀ Z ∈ V, T (h₁ + h₂) Z = T h₁ Z + T h₂ Z
  smul : ∀ (V : Set (MJ j)) (c : ℂ) (h : MJ j → E), IsOpen V → V ⊆ {Z | Z.det ≠ 0} → ContDiffOn ℝ ∞ h V →
    ∀ Z ∈ V, T (c • h) Z = c • T h Z
  par : ParamCommF T
end Formalism.FourierDecayAlt.P.WirtingerOperators
namespace Formalism.FourierDecayAlt.P.WirtingerOperators
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
def CurveLevi : Prop :=
  ∀ (k r j : ℕ) (hj : j + 1 ≤ r) (Z : MJ j) (τ : ℂ) (γ : B.Mat k (r - (j + 1))) (x : MJ j) (t : ℝ),
    x0 k r j hj Z τ γ * NormedSpace.exp ((t : ℂ) • levi k r j x) =
      x0 k r j hj (Z * NormedSpace.exp ((t : ℂ) • x)) τ γ
def HpartLevi : Prop :=
  ∀ (k r j : ℕ) (hj : j ≤ r) (a b : Fin j),
    hpart1 (Hpk k r) (Matrix.single (eI k r (Fin.castLE hj a)) (eI k r (Fin.castLE hj b)) (1 : ℂ)) =
        levi k r j ((1 / 2 : ℂ) • Matrix.single a b (1 : ℂ)) ∧
      hpart2 (Hpk k r) (Matrix.single (eI k r (Fin.castLE hj a)) (eI k r (Fin.castLE hj b)) (1 : ℂ)) =
        levi k r j ((1 / (2 * Complex.I)) • Matrix.single a b (1 : ℂ)) ∧
      hpart1 (Hpk k r) (Matrix.single (esI k r (Fin.castLE hj a)) (esI k r (Fin.castLE hj b)) (1 : ℂ)) =
        levi k r j (-(1 / 2 : ℂ) • Matrix.single b a (1 : ℂ)) ∧
      hpart2 (Hpk k r) (Matrix.single (esI k r (Fin.castLE hj a)) (esI k r (Fin.castLE hj b)) (1 : ℂ)) =
        levi k r j ((1 / (2 * Complex.I)) • Matrix.single b a (1 : ℂ))
def XiCoef : Prop :=
  ∀ (k r j : ℕ) (hj : j + 1 ≤ r) (Z : MJ j) (τ : ℂ) (γ : B.Mat k (r - (j + 1))) (a : Fin j)
    (p : Fin (2 * r + k + 1)),
    herm (Hpk k r) (x0 k r j hj Z τ γ *ᵥ bvec p) (bvec (eI k r (Fin.castLE (by omega) a))) =
      if hp : p.val < j then Z a ⟨p.val, hp⟩ else 0
def XiCoefV : Prop :=
  ∀ (k r j : ℕ) (hj : j + 1 ≤ r) (Z : MJ j) (τ : ℂ) (γ : B.Mat k (r - (j + 1))), Z.det ≠ 0 → τ ≠ 0 →
    γ ∈ B.GV k (r - (j + 1)) → ∀ (a : Fin j) (p : Fin (2 * r + k + 1)),
    ((x0 k r j hj Z τ γ)⁻¹ *ᵥ bvec (eI k r (Fin.castLE (by omega) a))) p =
      if hp : 2 * r + k < p.val + j then conj (Z a ⟨2 * r + k - p.val, by omega⟩) else 0
def XiMem : Prop :=
  ∀ (k r j : ℕ) (hj : j + 1 ≤ r) (Z : MJ j) (τ : ℂ) (γ : B.Mat k (r - (j + 1))), Z.det ≠ 0 → τ ≠ 0 →
    γ ∈ B.GV k (r - (j + 1)) → x0 k r j hj Z τ γ ∈ Q.Glev k r 0
def XiSmooth : Prop :=
  ∀ (k r j : ℕ) (hj : j + 1 ≤ r) (τ : ℂ) (γ : B.Mat k (r - (j + 1))),
    ContDiffOn ℝ ∞ (fun Z : MJ j => x0 k r j hj Z τ γ) {Z | Z.det ≠ 0}
def ZOpRd : Prop :=
  ∀ (j : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (x : MJ j), ZOp (E := E) (fun h => RdV x h)
def DzSlice : Prop :=
  ∀ (j : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (U : Set (ℂ × (Fin j → Fin j → ℂ)))
    (κ : ℂ → MJ j → E), IsOpen U →
    ContDiffOn ℝ ∞ (fun q : ℂ × (Fin j → Fin j → ℂ) => κ q.1 (Matrix.of q.2)) U → ∀ τ₀ : ℂ,
    ContDiffOn ℝ ∞ (fun Z : MJ j => PBP.dz (fun τ => κ τ Z) τ₀) {Z : MJ j | (τ₀, (Z : Fin j → Fin j → ℂ)) ∈ U} ∧
    ContDiffOn ℝ ∞ (fun Z : MJ j => PBP.dzb (fun τ => κ τ Z) τ₀) {Z : MJ j | (τ₀, (Z : Fin j → Fin j → ℂ)) ∈ U}
end Formalism.FourierDecayAlt.P.WirtingerOperators


