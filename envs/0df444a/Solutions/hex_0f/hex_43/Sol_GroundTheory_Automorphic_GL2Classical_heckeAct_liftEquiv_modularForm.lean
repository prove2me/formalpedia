-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.heckeAct_liftEquiv_modularForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:52:47.04358+00:00
-- url     : https://prove2.me/submissions/89a70012-81df-4549-9f43-d1cfa0d8e656

import Mathlib
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets
import Definitions.hex_71.hex_3f.Def_GroundTheory_AutomorphicForms_GL2Classical_Automorphic
import Definitions.hex_1b.hex_8d.Def_GroundTheory_AutomorphicForms_HeckeAlgebraLevel
import Definitions.hex_41.hex_a4.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeOperator
import Theorems.hex_76.hex_94.Thm_GroundTheory_Automorphic_GL2Classical_heckeAct_liftEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped Pointwise MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {k : ℤ}
variable (N : ℕ) [NeZero N] (p : ℕ) [NeZero p]
variable [Fact p.Prime]
open scoped Manifold
variable (k)
variable {k}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution [MeasurableSpace (FiniteAdelicGL ℚ 2)]
    [BorelSpace (FiniteAdelicGL ℚ 2)] (μ : Measure (FiniteAdelicGL ℚ 2)) [μ.IsHaarMeasure]
    (f : ModularForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) :
    heckeAct μ finRightRep ((heckeSet N p).indicator fun _ => (1 : ℂ))
        (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) =
      (((μ.real (Gamma0Level N : Set (FiniteAdelicGL ℚ 2)) : ℝ) : ℂ) * heckeConst p k) •
        (liftEquiv N k (heckeModular N p k f).toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) :=
  heckeAct_liftEquiv N p μ f.toSlashInvariantForm
end GroundTheory.Automorphic.GL2Classical
