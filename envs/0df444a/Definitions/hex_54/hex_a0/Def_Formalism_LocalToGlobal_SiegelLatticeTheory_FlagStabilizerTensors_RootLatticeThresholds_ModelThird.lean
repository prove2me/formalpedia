-- Prove2me | Definitions.hex_54.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ModelThird
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ModelThird
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:52:59.977204+00:00
-- url     : https://prove2.me/theorems/54a0a470-ca56-531c-9508-a125549976b6
-- title:
--   Model Third
-- statement:
--   Definitions and structural lemmas for Model Third, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ModelThird.lean

import Definitions.hex_8c.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_HermitianMatrixIdentities
import Definitions.hex_51.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ModelSecond
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants
open scoped ENNReal
namespace Formalism.L2.SG.monomialWeightModel
open Formalism.MainNotions.BigCellDensity Formalism.FourierDecayAlt.P.Dx2.Rad
variable {r : ℕ} (pN : Formalism.MainNotions.S.Point ℂ (r + 1))
local notation "W" => wPt pN
theorem w_symm (x : Fin (r + 1)) : (W).symm x = W x := (Equiv.symm_apply_eq _).2 (wPt_invol pN x).symm
def sw (q : Formalism.FourierDecayAlt.C2.Lstidx W) : Formalism.FourierDecayAlt.C2.Lstidx W :=
  ⟨(W q.1.2, W q.1.1), by
    have h := q.2
    refine ⟨?_, ?_⟩
    · rw [← w_symm, ← w_symm]; exact h.2
    · rw [w_symm, w_symm, wPt_invol, wPt_invol]; exact h.1⟩
theorem sw_sw (q : Formalism.FourierDecayAlt.C2.Lstidx W) : sw pN (sw pN q) = q := by
  apply Subtype.ext
  exact Prod.ext (wPt_invol pN _) (wPt_invol pN _)
def swE : Formalism.FourierDecayAlt.C2.Lstidx W ≃ Formalism.FourierDecayAlt.C2.Lstidx W where
  toFun := sw pN
  invFun := sw pN
  left_inv := sw_sw pN
  right_inv := sw_sw pN
variable (d : Fin (r + 1) → ℂ)
def Rm (x' : Formalism.FourierDecayAlt.C2.Lstidx W → ℂ) : Formalism.FourierDecayAlt.C2.Lstidx W → ℂ :=
  fun q => d (W q.1.1) / d (W q.1.2) * star (x' (sw pN q))
end Formalism.L2.SG.monomialWeightModel
end


