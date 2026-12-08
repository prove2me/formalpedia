-- Prove2me | solution 3 for Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology.locallyConstantH1_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:01:54.816575+00:00
-- url     : https://prove2.me/submissions/eb9700b1-ce63-4310-bac2-c1469836fe0c

import Definitions.hex_ab.hex_98.Def_Formalism_WachLatticeTwists_ShapeRowIsomorphisms_Statement
import Definitions.hex_16.hex_f1.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_InChiSplit
import Definitions.hex_6b.hex_01.Def_Formalism_WachLatticeTwists_ShapeRowIsomorphisms_ShapeRowProofs_LocallyConstantH1Eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.JT
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (GK PadicCoeff FracTop IsCyc IsCycOn)
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology
theorem solution {O Γ M : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [Module O M]
    (ρ : Representation O Γ M) : lcH1 ρ = ReciprocityTheory.ChartRestriction.T2.HcLC ρ := by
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
  | (try unfold lcH1; try unfold ReciprocityTheory.ChartRestriction.T2.HcLC; first | rfl | ring | abel | norm_num | simp_all | grind)
