-- Prove2me | Definitions.hex_f8.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellExpansionOfSubadditive
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellExpansionOfSubadditive
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T09:58:06.345914+00:00
-- url     : https://prove2.me/theorems/f86ed227-601e-5679-a123-59be199d9904
-- title:
--   Big Cell Expansion Of Subadditive
-- statement:
--   Definitions and structural lemmas for Big Cell Expansion Of Subadditive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BigCellExpansionOfSubadditive.lean

import Definitions.hex_eb.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBP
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
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants MeasureTheory
open scoped ENNReal
noncomputable section
section place
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
def FamilyDerivativeExpansion (p : KB.Pl P Wp Wq) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (b C₃ : ℝ) (a₁ : ℕ) : Prop :=
  ∃ (Par : Type) (_ : AddCommGroup Par) (fam : Par → B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (lam : Par)
    (N1 Ninf : Par → ℕ) (c0 q0 : ℕ) (Gam : ℝ),
    fam lam = f ∧ 0 ≤ Gam ∧
    (∀ x y, N1 (x + y) ≤ N1 x + N1 y) ∧ (∀ x y, Ninf (x + y) ≤ Ninf x + Ninf y) ∧ N1 0 = 0 ∧ Ninf 0 = 0 ∧
    (∀ μ, N1 (μ - lam) + c0 ≤ q0 → ∃ a : Par →₀ ℂ,
      (fun c => (D.ptMatN (TBB.bigPt P.r c) (P.r + 1)).det • p.V (fam μ) (TBB.bigPt P.r c)) =
          a.sum (fun ν z => z • fun c => p.V (fam (μ + ν)) (TBB.bigPt P.r c)) ∧
        (a.sum fun _ z => ‖z‖) ≤ Gam ^ (P.r + 1) ∧ ∀ ν ∈ a.support, N1 ν ≤ P.r + 1 ∧ Ninf ν ≤ 1) ∧
    (P.r + 1) * a₁ + c0 ≤ q0 ∧
    Gam ^ (P.r + 1) ≤ b ^ (C₃ * ((2 * P.r + 2 : ℕ) : ℝ) ^ 2) ∧
    (∀ μ, TBB.jN2 p (fam μ) ≤ TBB.jN2 p f) ∧
    (∀ μ, AEMeasurable fun c : Fin (P.r + 1) → ℂ =>
      ENNReal.ofReal (TBB.Ew p (fun _ => 1) (fam μ) (P.r + 1) [] (TBB.bigPt P.r c)))
end place
end
end Formalism.FourierDecayAlt.P.CutBP


