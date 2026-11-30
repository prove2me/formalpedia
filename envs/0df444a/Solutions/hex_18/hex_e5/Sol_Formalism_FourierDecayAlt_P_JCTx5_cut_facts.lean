-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCTx5.cut_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:46:37.081901+00:00
-- url     : https://prove2.me/submissions/474d9311-c4cd-488f-bcc7-46772ca97383

import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_83.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_SecondCapelliMinorLevel
import Definitions.hex_d0.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_LevelGroupUnitaryHermitian
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Theorems.hex_3a.hex_54.Thm_Formalism_FourierDecayAlt_P_JCTx5_anti_of
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCTx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.JCTx5
theorem _root_.solution (U U' : ℕ → ℝ) (k l : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ k)
    (hgap : ∀ i, 1 ≤ i → i ≤ k - 1 →
      U (i + 1) ≤ U i - 1 ∧ U' (i + 1) ≤ U' i - 1 ∧ U (i + 1) ≤ U' i - 1 ∧ U' (i + 1) ≤ U i - 1)
    (y : ℝ) (hy : U l + 2 ≤ -y ∧ -y ≤ U' l - 2) :
    (∀ i, 1 ≤ i → i ≤ k - 1 → ∀ ρi : ℝ, U (i + 1) + 1 / 2 ≤ ρi → U' (i + 1) + 1 / 2 ≤ ρi →
      ρi ≤ U i - 1 / 2 → ρi ≤ U' i - 1 / 2 → ∀ e : ℝ, -1 ≤ e → e ≤ 1 → y + e + ρi ≠ 0) ∧
    (∀ i, 1 ≤ i → i ≤ k → ∀ e : ℝ, -1 ≤ e → e ≤ 0 → y + e + 1 / 2 + U i ≠ 0 ∧ y + e + 1 / 2 + U' i ≠ 0) := by
  have hA : ∀ a b, 1 ≤ a → a ≤ b → b ≤ k → U b ≤ U a :=
    anti_of U k (fun i h1 h2 => by linarith [(hgap i h1 h2).1])
  have hA' : ∀ a b, 1 ≤ a → a ≤ b → b ≤ k → U' b ≤ U' a :=
    anti_of U' k (fun i h1 h2 => by linarith [(hgap i h1 h2).2.1])
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨?_, ?_⟩
  · intro i hi1 hik ρi h1 h2 h3 h4 e he1 he2 h
    rcases Nat.lt_or_ge i l with hli | hli
    · have h5 := hA' (i + 1) l (by omega) (by omega) hlk
      linarith
    · have h5 := hA l i hl1 hli (by omega)
      linarith
  · intro i hi1 hik e he1 he2
    constructor
    · intro h
      rcases Nat.lt_or_ge i l with hli | hli
      · have h5 := hA' (i + 1) l (by omega) (by omega) hlk
        have h6 := (hgap i hi1 (by omega)).2.2.2
        linarith
      · have h5 := hA l i hl1 hli hik
        linarith
    · intro h
      rcases Nat.lt_or_ge l i with hli | hli
      · have h5 := hA l (i - 1) hl1 (by omega) (by omega)
        have h6 := (hgap (i - 1) (by omega) (by omega)).2.2.2
        rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h6
        linarith
      · have h5 := hA' i l hi1 hli hlk
        linarith
end Formalism.FourierDecayAlt.P.JCTx5
