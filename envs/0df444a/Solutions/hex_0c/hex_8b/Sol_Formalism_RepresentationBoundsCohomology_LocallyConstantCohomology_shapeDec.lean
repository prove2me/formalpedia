-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology.shapeDec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:58:23.150965+00:00
-- url     : https://prove2.me/submissions/aed6ac0f-ef7b-473a-9a1b-cad781bdf4d6

import Definitions.hex_ab.hex_98.Def_Formalism_WachLatticeTwists_ShapeRowIsomorphisms_Statement
import Definitions.hex_16.hex_f1.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_InChiSplit
import Definitions.hex_6b.hex_01.Def_Formalism_WachLatticeTwists_ShapeRowIsomorphisms_ShapeRowProofs_LocallyConstantH1Eq
import Theorems.hex_e6.hex_d5.Thm_Formalism_RepresentationBoundsCohomology_LocallyConstantCohomology_shapeRow
import Theorems.hex_47.hex_7d.Thm_ReciprocityTheory_ChartRestriction_T2_exists_dec_equiv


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
namespace Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology
theorem _root_.solution : StatShapeDec := by
  intro p _ O _ _ _ _ _ hinj E Ω _ _ _ _ _ Aw hp v hv A T' _ _ _ _ M _ _ _ _ r χ ε e hε hM hact
  obtain ⟨K, hK, i, h1, h2, h3⟩ := ReciprocityTheory.ChartRestriction.T2.exists_dec_equiv (F := E) Aw hp
  obtain ⟨_, _, _, _, hO, hF⟩ := hT2Core.out.top p O hinj
  have h := shapeRow p K O A T' (Ω ≃ₐ[E] Ω) M r χ (Aw.decompositionSubgroup E) ε e hK hO hF i
    (h1 O _ hε) hM hact
  rw [h3 v hv] at h
  refine ⟨h.1, fun he => h.2 he _ fun g => ?_⟩
  rw [h2 g, Subgroup.mem_subgroupOf]
end Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology
