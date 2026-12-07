-- Prove2me | solution 2 for Formalism.MainNotions.Gaps.NetNorms.NetData.Bp_supN
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:29.593311+00:00
-- url     : https://prove2.me/submissions/86044d34-f6c4-4838-bb2e-c87f152b5438

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_7d.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtendedPointBaseChange
import Definitions.hex_fe.hex_e5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_NormEuclideanEmbeddingEqNetNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module ComplexConjugate
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.NetNorms
variable {D : D7} {B : WeightFamilies.Prov D} {j : ℕ} {ka : WeightFamilies.Wt D j}
attribute [instance] NetData.fin
open Formalism.MainNotions.Gaps.NetNorms.NetData
variable (Nt : NetData B j ka)
theorem solution (hM : NetMax Nt) (hL : NetLeSup Nt) : (Nt.Bp hM hL).supN = B.supN := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
