-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.fr_Hk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:37:11.101586+00:00
-- url     : https://prove2.me/submissions/2287a8a0-b2ce-4931-a6b0-b9ddd75abe27

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_ca.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_NormSqLeSum
import Definitions.hex_ba.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn
import Theorems.hex_a8.hex_54.Thm_PositivityTheory_KB_JoinReconstruction_mn_map
import Theorems.hex_9d.hex_f2.Thm_PositivityTheory_KB_JoinReconstruction_fr_pb
import Theorems.hex_cf.hex_45.Thm_PositivityTheory_KB_JoinReconstruction_hecke_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.JoinReconstruction
theorem _root_.solution {k : ℕ} (q : GK L N) (ω : Form (HS L N) k) (x : Gp L N) :
    fr (Hk q ω) x = hecke (toK L N) (toP L N) q (fr ω) x := by
  rw [hecke_eq]
  simp only [smul_eq_mul, ← fr_pb]
  exact mn_map (Sg q)
    ({ toFun := fun a : HS L N [⋀^Fin k]→L[ℝ] ℝ => a.compContinuousLinearMap (actL x)
       map_add' := fun a b => by ext; simp
       map_smul' := fun c a => by ext; simp } : (HS L N [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] (HS L N [⋀^Fin k]→L[ℝ] ℝ))
    (fun c => pb (toP L N (q * toK L N (Quotient.out c))) ω (actL x (one L N)))
end PositivityTheory.KB.JoinReconstruction
