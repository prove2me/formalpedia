-- Prove2me | solution 4 for Formalism.L2.Pj.hdList_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:01:16.928118+00:00
-- url     : https://prove2.me/submissions/bf18cf96-3777-48ac-8a3c-519ca34af25d

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_b3.hex_97.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
  {y : PtsG G la → E.Pt' la}
variable (hs : ∀ ζ, SecPt ζ (y ζ))
theorem solution (x : LamL hs) : hdList hs [] x = x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
