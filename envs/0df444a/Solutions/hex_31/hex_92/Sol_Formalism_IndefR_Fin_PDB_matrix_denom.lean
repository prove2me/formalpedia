-- Prove2me | solution 1 for Formalism.IndefR.Fin.PDB.matrix_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:14:30.664181+00:00
-- url     : https://prove2.me/submissions/ba924b05-2e84-497d-9af9-6be218f902fb

import Definitions.hex_b4.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualBSt
import Definitions.hex_d5.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherLast
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Theorems.hex_2c.hex_0e.Thm_Formalism_IndefR_Fin_PDB_exists_nat_mul_mem
import Theorems.hex_90.hex_6d.Thm_Formalism_IndefR_Fin_PDB_uniform_nat
import Theorems.hex_ac.hex_9e.Thm_Formalism_IndefR_Fin_PDB_natCast_mul_range
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.PDB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace Formalism.IndefR.Fin.PDB
theorem _root_.solution {m n : ℕ} (G : Matrix (Fin m) (Fin n) D.host.E) :
    ∃ d : ℕ, 0 < d ∧ ∀ i j, (d : D.host.E) * G i j ∈ (algebraMap (𝓞 D.host.E) D.host.E).range :=
  have h := uniform_nat (fun (ij : Fin m × Fin n) d =>
      (d : D.host.E) * G ij.1 ij.2 ∈ (algebraMap (𝓞 D.host.E) D.host.E).range)
    (fun ij k d h => by push_cast; rw [mul_assoc]; exact natCast_mul_range h d)
    (fun ij => by obtain ⟨d, hd, h⟩ := exists_nat_mul_mem (G ij.1 ij.2); exact ⟨d, hd, h⟩)
  let ⟨d, hd, hP⟩ := h
  ⟨d, hd, fun i j => hP (i, j)⟩
end Formalism.IndefR.Fin.PDB
