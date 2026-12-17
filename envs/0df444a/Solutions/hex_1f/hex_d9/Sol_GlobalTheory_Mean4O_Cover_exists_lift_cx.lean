-- Prove2me | solution 1 for GlobalTheory.Mean4O.Cover.exists_lift_cx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:38:02.211249+00:00
-- url     : https://prove2.me/submissions/0f0405e5-e828-4aaa-b292-940103386faa

import Mathlib
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_aa.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentMapContinuousSurjective
import Theorems.hex_c8.hex_21.Thm_GlobalTheory_Mean4O_Cover_residueDegree_pos_at
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_40.hex_d8.Thm_GlobalTheory_Mean4O_CoverHt_card_lifts
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.Cover
variable {F : Type} [Field F] [NumberField F] {Y : Var F} (V : Cover Y)
namespace GlobalTheory.Mean4O.Cover
theorem _root_.solution (y : Sp ℂ ⟶ Y.X) : ∃ w : Sp ℂ ⟶ V.G, w ≫ V.π = y := by
  obtain ⟨x, hx⟩ := V.π.surjective (below y)
  have hp : 0 < Nat.card {z : Sp ℂ ⟶ V.G // below z = x ∧ z ≫ V.π = y} :=
    (CoverHt.card_lifts V.π x y hx.symm).symm ▸ residueDegree_pos_at V x
  obtain ⟨⟨z, -, hz⟩⟩ := (Nat.card_pos_iff.1 hp).1
  exact ⟨z, hz⟩
end GlobalTheory.Mean4O.Cover
