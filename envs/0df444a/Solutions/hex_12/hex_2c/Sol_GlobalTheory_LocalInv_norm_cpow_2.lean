-- Prove2me | solution 2 for GlobalTheory.LocalInv.norm_cpow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:04:21.422626+00:00
-- url     : https://prove2.me/submissions/b869c532-ae4f-45fc-984d-239d807dcf58

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalRingCardinality_DataRows
import Definitions.hex_70.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_NoLocalInvariants
import Definitions.hex_9e.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TemperedRepresentations
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocalInv
open NumberField IsDedekindDomain Polynomial Matrix Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.IndefiniteRowSideFullHecke.NoLocalInvariantsRankParts
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
theorem solution (w : PlE H) (s : ℝ) :
    ‖((normV w : ℕ) : ℂ) ^ ((s : ℝ) : ℂ)‖ = ((normV w : ℕ) : ℝ) ^ s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
