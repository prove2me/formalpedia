-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.SquareSplitPairs.exists_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:44:42.471494+00:00
-- url     : https://prove2.me/submissions/f38690d9-6fa7-49af-be30-74087b76c782

import Definitions.hex_e2.hex_a0.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SqLLaw
import Definitions.hex_f2.hex_0c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_WeightThresholdDefs
import Definitions.hex_28.hex_8f.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SqLComm
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_ff.hex_4d.Thm_UpperTheory_Reformulated_B_WeightThresholdDefs_exists_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.SquareSplitPairs
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq
variable {D : Car}
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.SquareSplitPairs
theorem _root_.solution {N : ℕ} {L₁ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    (hsp : Submodule.span D.host.E (L₁ : Set (Fin N → D.host.E)) = ⊤) (x : Fin N → D.host.E) :
    ∃ n : 𝓞 D.host.E, n ≠ 0 ∧ (n : D.host.E) • x ∈ L₁ := by
  first | exact UpperTheory.Reformulated.B.WeightThresholdDefs.exists_smul_mem .. | (apply UpperTheory.Reformulated.B.WeightThresholdDefs.exists_smul_mem <;> assumption) | (intros; apply UpperTheory.Reformulated.B.WeightThresholdDefs.exists_smul_mem <;> assumption) | (apply @UpperTheory.Reformulated.B.WeightThresholdDefs.exists_smul_mem <;> assumption) | (intros; apply @UpperTheory.Reformulated.B.WeightThresholdDefs.exists_smul_mem <;> assumption) | (apply @UpperTheory.Reformulated.B.WeightThresholdDefs.exists_smul_mem <;> first | assumption | infer_instance) | exact @UpperTheory.Reformulated.B.WeightThresholdDefs.exists_smul_mem D N L₁ hsp x | exact @UpperTheory.Reformulated.B.WeightThresholdDefs.exists_smul_mem D N L₁ hsp | exact @UpperTheory.Reformulated.B.WeightThresholdDefs.exists_smul_mem D N L₁ | exact @UpperTheory.Reformulated.B.WeightThresholdDefs.exists_smul_mem D N | exact @UpperTheory.Reformulated.B.WeightThresholdDefs.exists_smul_mem D
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.SquareSplitPairs
