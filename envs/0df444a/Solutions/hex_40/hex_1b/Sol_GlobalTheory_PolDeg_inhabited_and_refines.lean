-- Prove2me | solution 1 for GlobalTheory.PolDeg.inhabited_and_refines
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:08:37.140894+00:00
-- url     : https://prove2.me/submissions/d8935162-f1d5-4bd4-9a4a-cc28ad85fba4

import Mathlib
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcVarZpowInjective
import Definitions.hex_a7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InhabitedAndRefines
import Theorems.hex_e4.hex_10.Thm_GlobalTheory_PolDeg_exists_nontrivial
import Theorems.hex_b2.hex_58.Thm_GlobalTheory_PolDeg_refines_ofDeg
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_d8.hex_8d.Thm_GlobalTheory_PolDeg_Wit_refines_ofDeg
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolDeg
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.PolDeg
theorem _root_.solution :
    (∀ (k : Type) [Field k], ∃ Q : Data (PowerSeries k), Nontrivial Q.X) ∧
    ∀ (R : Type) [CommRing R] [IsDomain R] (D : DegPre R) (hB : D.TauBimult),
      Refines (ofDeg D hB) (RingHom.id R) D (AddEquiv.refl _) :=
  ⟨fun k _ => exists_nontrivial k, fun _ _ _ D hB => refines_ofDeg D hB⟩
end GlobalTheory.PolDeg
