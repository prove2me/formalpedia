-- Prove2me | Definitions.hex_59.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFHatProdKBStmt
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFHatProdKBStmt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T15:48:01.286405+00:00
-- url     : https://prove2.me/theorems/590e9b7c-cda5-5be7-9157-9eb7e10238f2
-- title:
--   Cut NFHat Prod KBStmt
-- statement:
--   Definitions and structural lemmas for Cut NFHat Prod KBStmt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFHatProdKBStmt.lean

import Definitions.hex_50.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomCore
import Definitions.hex_45.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatOpA
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_sum
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
noncomputable section
section kb
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
def OmKB (p : KB.Pl P Wp Wq) : Set (B.Mat P.k P.r) :=
  {g | 0 < Formalism.QuantumDeterminants.Gf P.k P.r p.T.base.z p.T.base.z' g ∧
    ∀ a : Fin P.r, Formalism.QuantumDeterminants.Dmin P.k P.r p.T.base.z p.T.base.z' g ⟨(a : ℕ) + 1, by omega⟩ ≠ 0}
def FFKB (p : KB.Pl P Wp Wq) : Set (B.Mat P.k P.r → (Wq →L[ℂ] Wp)) :=
  Q.FFl P.k P.r p.T.base.z p.T.base.z' p.T.base.π p.T.base.π' 0 (OmKB p)
def IsGaugeQQKB (p : KB.Pl P Wp Wq) (e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)) : Prop :=
  ∀ (Dc : (Fin P.r → ℂ) → Set (Q.Mx P.k P.r)) (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)),
    CutMP.Gauge.FamR P p.T.base Dc Φ →
    ∀ (Y : ℝ) (a b : Fin 2) (ρ : M.Ty P),
      MA.toSm P (CutMP.Gauge.rawR P p.T.base.μsec e
          (Q.QL P.k P.r p.T.base.z p.T.base.z' (Fin.last P.r) (Y : ℂ) a b Φ) ρ) =
        MA.actA P (MA.QQr P (MA.DQ P) (Y : ℂ) a b)
          (fun ρ' => MA.toSm P (CutMP.Gauge.rawR P p.T.base.μsec e Φ ρ')) ρ
end kb
def NFHatProdKBS : Prop :=
  ∃ C₁ Cc : ℝ, ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq)
    (e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)) (L : R.LevelData (MA.A P (MA.DQ P)) P.r),
    IsFrameKB p e → IsGaugeQQKB p e → MA.IsModelLevel P (MA.DQ P) L → ∀ (N : ℕ) (u : List (MA.A P (MA.DQ P))),
      u.length ≤ N → (∀ a ∈ u, a ∈ MA.hatSet P L) →
      ∃ (m : ℕ) (b : Fin m → MA.A P (MA.DQ P)) (Th : Fin m → B.DiffOp P.k P.r Wp Wq),
        (∀ k, b k ∈ Submonoid.closure (MA.bddSet P L)) ∧ (∀ k, NFOpOK C₁ p N (Th k)) ∧
        ∀ (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (A : ℝ), B.CkOn ⊤ (B.GV P.k P.r) F → (∀ m : ℕ, B.InCC A m F) →
          Cc * ((P.r : ℝ) + 1) ^ 4 * ((N : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3) ≤ A →
          B.JF p.T.base F ∈ FFKB p →
          MA.actA P u.prod (trJKB p e (B.JF p.T.base F)) =
            ∑ k, MA.actA P (b k) (trJKB p e (B.JF p.T.base (B.opApply (Th k) F)))
def NFHat1KB : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq)
    (e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)) (L : R.LevelData (MA.A P (MA.DQ P)) P.r),
    IsFrameKB p e → IsGaugeQQKB p e → MA.IsModelLevel P (MA.DQ P) L →
    ∀ X ∈ MA.hatSet P L,
      ∃ ts : List (MA.A P (MA.DQ P) × B.DiffOp P.k P.r Wp Wq),
        (∀ t ∈ ts, t.1 ∈ Submonoid.closure (MA.bddSet P L) ∧
          CutMP.PolyOp (2 * P.r + P.k + 1) ((P.r + 1) * (2 * P.r + P.k + 1)) t.2 ∧
          B.Commutes p.T.base (B.GPos p.T.base) t.2) ∧
        ∀ J ∈ FFKB p, MA.actA P X (trJKB p e J) = (ts.map fun t => MA.actA P t.1 (trJKB p e (B.opApply t.2 J))).sum
def NFJCommKB : Prop :=
  ∃ Cc : ℝ, ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq)
    (Θ : B.DiffOp P.k P.r Wp Wq) (d A : ℝ), 0 ≤ d →
    B.SmoothCoef (B.GPos p.T.base) Θ → B.Commutes p.T.base (B.GPos p.T.base) Θ → CutMP.GlobCoef Θ d →
    Cc * ((P.r : ℝ) + 1) * CutMP.nDim P.k P.r ^ 2 + 6 * (P.r : ℝ) * (B.opOrder Θ : ℝ) + d ≤ A →
    ∀ F : B.Mat P.k P.r → (Wq →L[ℂ] Wp), B.CkOn ⊤ (B.GV P.k P.r) F → (∀ m : ℕ, B.InCC A m F) →
      B.JF p.T.base F ∈ FFKB p →
      B.JF p.T.base (B.opApply Θ F) ∈ FFKB p ∧
        ∀ x ∈ MA.Qset P.r P.TT,
          B.opApply Θ (B.JF p.T.base F) (B.gq p.T.base x) = B.JF p.T.base (B.opApply Θ F) (B.gq p.T.base x)
def NFPolyComp : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (o₁ κ₁ o₂ κ₂ : ℕ)
    (Θ₁ Θ₂ : B.DiffOp k r Wp Wq), CutMP.PolyOp o₁ κ₁ Θ₁ → CutMP.PolyOp o₂ κ₂ Θ₂ →
    ∃ Θ : B.DiffOp k r Wp Wq, CutMP.PolyOp (o₁ + o₂) (κ₁ + κ₂) Θ ∧
      (∀ Bs : B.RealPlaceData k r Wp Wq, B.Commutes Bs (B.GPos Bs) Θ₁ → B.Commutes Bs (B.GPos Bs) Θ₂ →
        B.Commutes Bs (B.GPos Bs) Θ) ∧
      ∀ F : B.Mat k r → (Wq →L[ℂ] Wp), B.CkOn ((o₁ + o₂ : ℕ) : ℕ∞) (B.GV k r) F → ∀ g ∈ B.GV k r,
        B.opApply Θ F g = B.opApply Θ₁ (B.opApply Θ₂ F) g
def NFPolyId : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq],
    ∃ Θ : B.DiffOp k r Wp Wq, CutMP.PolyOp 0 0 Θ ∧ (∀ Bs : B.RealPlaceData k r Wp Wq, B.Commutes Bs (B.GPos Bs) Θ) ∧
      ∀ (F : B.Mat k r → (Wq →L[ℂ] Wp)) (g : B.Mat k r), B.opApply Θ F g = F g
def NFPolySmul : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (o κ : ℕ) (Θ : B.DiffOp k r Wp Wq)
    (c : ℂ), CutMP.PolyOp o κ Θ →
    ∃ Θ' : B.DiffOp k r Wp Wq, CutMP.PolyOp o κ Θ' ∧
      (∀ Bs : B.RealPlaceData k r Wp Wq, B.Commutes Bs (B.GPos Bs) Θ → B.Commutes Bs (B.GPos Bs) Θ') ∧
      ∀ (F : B.Mat k r → (Wq →L[ℂ] Wp)) (g : B.Mat k r), B.opApply Θ' F g = c • B.opApply Θ F g
end
end Formalism.FourierDecayAlt.P.CutBP


