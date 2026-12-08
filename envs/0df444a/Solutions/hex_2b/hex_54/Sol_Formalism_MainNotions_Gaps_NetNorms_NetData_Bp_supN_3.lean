-- Prove2me | solution 3 for Formalism.MainNotions.Gaps.NetNorms.NetData.Bp_supN
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:44:00.227056+00:00
-- url     : https://prove2.me/submissions/5c0413ce-1be4-4f95-ad65-cf68dc2cf533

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Nt.Bp; try unfold supN; try unfold B.supN; first | rfl | ring | abel | norm_num | simp_all | grind)
