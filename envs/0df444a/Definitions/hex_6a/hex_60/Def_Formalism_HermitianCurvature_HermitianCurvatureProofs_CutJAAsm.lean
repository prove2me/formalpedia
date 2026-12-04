-- Prove2me | Definitions.hex_6a.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAAsm
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAAsm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:59:32.88658+00:00
-- url     : https://prove2.me/theorems/6a60128c-e09b-5819-9d6d-a42cb253821f
-- title:
--   Cut JAAsm
-- statement:
--   Definitions and structural lemmas for Cut JAAsm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAAsm.lean

import Definitions.hex_a0.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAQQ
import Definitions.hex_58.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDAsm
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_e4.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SeminormCompletion
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_sum
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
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
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
open scoped ComplexConjugate
namespace Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP Classical
noncomputable section
section van
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
end van
section pair
variable (P : M.Par)
def PI (U V : M.Ty P → MA.SmQ P.r P.TT) : Prop :=
  ∀ π, Integrable (fun q => MA.evQ P (U π) q * conj (MA.evQ P (V π) q)) (MA.mu0 P.r P.TT)
variable {P}
end pair
section place
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wq x)]
abbrev OpT (S : C.HidaSetting E Wp Wq) (v : Fin S.f) : Type := B.DiffOp S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v))
variable {S : C.HidaSetting E Wp Wq} {T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v))} {v : Fin S.f}
def Van (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (v : Fin S.f) (ε : ℝ) (J : GFn S v) : Prop :=
  ∀ g, GfP S T v g < ε → J g = 0
def Lt (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (v : Fin S.f) (Bg : ℝ) (Θ : OpT S v) : Prop :=
  B.opOrder Θ = 0 ∧ CutCoef S T v Θ 0 Bg
def Good (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (v : Fin S.f) (Bg Dh Oh : ℝ) (Θ : OpT S v) : Prop :=
  IsAAOp S T v Θ ∧ (Lt S T v Bg Θ ∨ (CutCoef S T v Θ Dh Bg ∧ (B.opOrder Θ : ℝ) ≤ Oh))
def heavy (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (v : Fin S.f) (Bg : ℝ) (l : List (OpT S v)) : ℕ :=
  l.countP fun Θ => decide (¬ Lt S T v Bg Θ)
def Rz (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (v : Fin S.f) (e : M.Ty (D.parOf S v) → ℂ → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) (Bg Dh Oh : ℝ) (k : ℕ)
    (y : MA.A (D.parOf S v) (MA.DQ (D.parOf S v))) : Prop :=
  ∃ ts : List (ℂ × List (OpT S v)), (∀ t ∈ ts, (∀ Θ ∈ t.2, Good S T v Bg Dh Oh Θ) ∧ heavy S T v Bg t.2 ≤ k) ∧
    ∀ J ∈ smoothFormsPositiveCone S T v, MA.actA (D.parOf S v) y (trJ S T v e J) =
      (ts.map fun t => t.1 • trJ S T v e (applyL S v t.2 J)).sum
variable {e : M.Ty (D.parOf S v) → ℂ → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {Bg Dh Oh : ℝ}
variable {L : R.LevelData (MA.A (D.parOf S v) (MA.DQ (D.parOf S v))) (D.parOf S v).r}
structure Ctx (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (v : Fin S.f) (e : M.Ty (D.parOf S v) → ℂ → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) where
  Bg : ℝ
  Dh : ℝ
  Oh : ℝ
  Cl : ℝ
  Cgr : ℝ
  hBg : 0 ≤ Bg
  hDh : 0 ≤ Dh
  hOh : 0 ≤ Oh
  hFF : ∀ Θ : OpT S v, IsAAOp S T v Θ → ∀ J ∈ smoothFormsPositiveCone S T v, B.opApply Θ J ∈ smoothFormsPositiveCone S T v ∧ B.opAdj Θ J ∈ smoothFormsPositiveCone S T v
  hOp : ∀ (Θ : OpT S v) (d A : ℝ) (J : GFn S v), 0 ≤ d → IsAAOp S T v Θ → CutCoef S T v Θ d Bg →
    Cl * ((S.G.r : ℝ) + 1) * nDim S.G.k S.G.r ^ 2 + 6 * (S.G.r : ℝ) * (B.opOrder Θ : ℝ) + d +
      2 * Bg * ((B.opOrder Θ : ℝ) + 1) ≤ A →
    LocCC S T v A Bg J → B.opApply Θ J ∈ smoothFormsPositiveCone S T v → LocCC S T v (A - d - 2 * Bg * (B.opOrder Θ : ℝ)) Bg (B.opApply Θ J)
  hAdj : ∀ (Θ : OpT S v) (d A : ℝ) (J : GFn S v), 0 ≤ d → IsAAOp S T v Θ → CutCoef S T v Θ d Bg →
    Cl * ((S.G.r : ℝ) + 1) * nDim S.G.k S.G.r ^ 2 + 6 * (S.G.r : ℝ) * (B.opOrder Θ : ℝ) + d +
      2 * Bg * ((B.opOrder Θ : ℝ) + 1) ≤ A →
    LocCC S T v A Bg J → B.opAdj Θ J ∈ smoothFormsPositiveCone S T v → LocCC S T v (A - d - 2 * Bg * (B.opOrder Θ : ℝ)) Bg (B.opAdj Θ J)
  hMono : ∀ (A A' : ℝ) (J : GFn S v), A' ≤ A → LocCC S T v A Bg J → LocCC S T v A' Bg J
  hGA : ∀ (Θ : OpT S v) (d : ℝ), 0 ≤ d → IsAAOp S T v Θ → CutCoef S T v Θ d Bg →
    ∀ ε : ℝ, 0 < ε → ∀ J₁ J₂ : GFn S v,
      LocCC S T v (B.AB S.G.k S.G.r + Cgr * ((S.G.r : ℝ) + 1) * nDim S.G.k S.G.r ^ 2 +
        6 * (S.G.r : ℝ) * ((B.opOrder Θ : ℝ) + 5) + d + 2 * Bg * ((B.opOrder Θ : ℝ) + 5)) Bg J₁ →
      LocCC S T v (B.AB S.G.k S.G.r + Cgr * ((S.G.r : ℝ) + 1) * nDim S.G.k S.G.r ^ 2 +
        6 * (S.G.r : ℝ) * ((B.opOrder Θ : ℝ) + 5) + d + 2 * Bg * ((B.opOrder Θ : ℝ) + 5)) Bg J₂ →
      (∀ x ∈ MA.Qset (D.parOf S v).r (D.parOf S v).TT, GfP S T v (B.gq (T v).base x) < ε → J₁ (B.gq (T v).base x) = 0) →
      B.opApply Θ J₁ ∈ smoothFormsPositiveCone S T v → B.opAdj Θ J₂ ∈ smoothFormsPositiveCone S T v →
      MA.ipA (D.parOf S v) (trJ S T v e (B.opApply Θ J₁)) (trJ S T v e J₂) =
        MA.ipA (D.parOf S v) (trJ S T v e J₁) (trJ S T v e (B.opAdj Θ J₂))
namespace Ctx
variable (c : Ctx S T v e)
def Ch : ℝ := c.Dh + 2 * c.Bg * c.Oh
def Top : ℝ := c.Cl * ((S.G.r : ℝ) + 1) * nDim S.G.k S.G.r ^ 2 + 6 * (S.G.r : ℝ) * c.Oh + c.Dh + 2 * c.Bg * (c.Oh + 1)
def Tga : ℝ := B.AB S.G.k S.G.r + c.Cgr * ((S.G.r : ℝ) + 1) * nDim S.G.k S.G.r ^ 2 +
  6 * (S.G.r : ℝ) * (c.Oh + 5) + c.Dh + 2 * c.Bg * (c.Oh + 5)
end Ctx
end place
end
end Formalism.FourierDecayAlt.P.CutMP.JA


