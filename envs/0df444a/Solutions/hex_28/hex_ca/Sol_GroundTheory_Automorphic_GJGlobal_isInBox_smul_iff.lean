-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.isInBox_smul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:15:21.343426+00:00
-- url     : https://prove2.me/submissions/9b73aea9-47ef-44d2-a1d8-01daf31b375f

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
variable {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {a : 𝔸[K]} (ha : a.2 = 1) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (X : Matrix (Fin n) (Fin n) 𝔸[K]) : IsInBox I (a • X) ↔ IsInBox I X := by
  unfold IsInBox
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Matrix.smul_apply, smul_eq_mul, show (a * X i j).2 = a.2 * (X i j).2 from rfl, ha, one_mul]
end GroundTheory.Automorphic.GJGlobal
