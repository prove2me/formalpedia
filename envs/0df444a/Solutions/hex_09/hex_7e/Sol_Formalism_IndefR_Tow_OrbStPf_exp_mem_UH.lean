-- Prove2me | solution 1 for Formalism.IndefR.Tow.OrbStPf.exp_mem_UH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:04:52.304724+00:00
-- url     : https://prove2.me/submissions/49c8413e-de4f-444e-8fa8-53e34ee9995f

import Definitions.hex_b6.hex_88.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_OrbitDerMult
import Definitions.hex_32.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_MemSpanSmoothVec
import Definitions.hex_44.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_OrbStPf
import Theorems.hex_9d.hex_37.Thm_Formalism_IndefR_Tow_OrbStPf_exp_form
import Theorems.hex_a0.hex_1e.Thm_Formalism_IndefR_Tow_OrbStPf_gram_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult MeasureTheory
open scoped ContDiff Matrix Topology
open Asymptotics
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.OrbStPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace Formalism.IndefR.Tow.OrbStPf
theorem _root_.solution (M : DSModel V S) (τ : D.what₂.Tau) (X : Matrix (Fin V.rank) (Fin V.rank) ℂ)
    (hX : X ∈ lieAt V τ) (t : ℝ) : NormedSpace.exp (t • X) ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ) := by

  have hG := gram_unit M τ
  have h1 : Xᴴ * gramAt D V τ + gramAt D V τ * X = 0 := hX
  show (NormedSpace.exp (t • X))ᴴ * gramAt D V τ * NormedSpace.exp (t • X) = gramAt D V τ
  refine exp_form _ _ hG ?_
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, h1,
    smul_zero]
end Formalism.IndefR.Tow.OrbStPf
