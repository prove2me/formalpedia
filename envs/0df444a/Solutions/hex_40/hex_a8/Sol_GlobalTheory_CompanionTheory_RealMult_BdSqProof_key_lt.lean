-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealMult.BdSqProof.key_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:09:13.110588+00:00
-- url     : https://prove2.me/submissions/b61239a3-aaa0-48a2-b26b-451e810060a9

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_de.hex_c8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_KoszulDifferentialAnticommutator
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.BdSqProof
open GlobalTheory.CompanionTheory.RealMult
open CompanionTheory.D.LK (Pos key tc)
open Formalism.REAL (GlRel)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RealMult.BdSqProof
theorem _root_.solution (p : Pos n) : key p < n * n := by
  have ha := p.1.1.2
  have hb := p.1.2.2
  calc key p = (p.1.1 : ℕ) * n + (p.1.2 : ℕ) := rfl
    _ < (p.1.1 : ℕ) * n + n := by omega
    _ = ((p.1.1 : ℕ) + 1) * n := by ring
    _ ≤ n * n := Nat.mul_le_mul_right n ha
end GlobalTheory.CompanionTheory.RealMult.BdSqProof
