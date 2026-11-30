-- Prove2me | solution 1 for GlobalTheory.TorusExt.relations_are_functions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:22:15.022497+00:00
-- url     : https://prove2.me/submissions/89614f59-c904-4d49-b81f-569909c7cc66

import Mathlib
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Theorems.hex_a4.hex_9d.Thm_GlobalTheory_TorusExt_qkAdd_qkAdd
import Theorems.hex_43.hex_b3.Thm_GlobalTheory_TorusExt_qkAdd_iff_of_equiv
import Theorems.hex_d8.hex_ec.Thm_GlobalTheory_TorusExt_qkAct_qkSmul
import Theorems.hex_7f.hex_76.Thm_GlobalTheory_TorusExt_qkAct_iff_of_equiv
import Theorems.hex_cc.hex_aa.Thm_GlobalTheory_TorusExt_existsUnique_qkExt
import Theorems.hex_88.hex_42.Thm_GlobalTheory_TorusExt_equiv_of_qkExt
import Theorems.hex_83.hex_fd.Thm_GlobalTheory_TorusExt_qkAdd_of_qkExt
import Theorems.hex_5e.hex_96.Thm_GlobalTheory_TorusExt_qkAct_of_qkExt
import Theorems.hex_04.hex_17.Thm_GlobalTheory_TorusExt_gtAct_iff_eq_gtSmul
import Theorems.hex_59.hex_f0.Thm_GlobalTheory_TorusExt_gtProj_apply
import Theorems.hex_42.hex_f4.Thm_GlobalTheory_TorusExt_gt_ext
import Theorems.hex_79.hex_64.Thm_GlobalTheory_TorusExt_iota_smul
import Theorems.hex_0d.hex_15.Thm_GlobalTheory_TorusExt_isIota_iff_eq
import Theorems.hex_cc.hex_1e.Thm_GlobalTheory_TorusExt_isNsmul_iff_eq
import Theorems.hex_59.hex_c5.Thm_GlobalTheory_TorusExt_isZero_iff_eq
import Theorems.hex_05.hex_0a.Thm_GlobalTheory_TorusExt_zero_b
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
variable (hB : D.TauBimult) {k : ℕ}
namespace GlobalTheory.TorusExt
theorem _root_.solution (hG : GlobalFnsSt) {R : Type} [CommRing R] [IsDomain R] (D : DegPre R)
    (hB : D.TauBimult) (F : Type) [Field F] [Algebra (FractionRing R) F] :
    letI := gtGroup D F
    (∀ g g' : GtPtF D F, g.b = g'.b → (∀ χ, LB.Gen.Corr D.P.L _ _ _ _ (g.s χ) (g'.s χ)) → g = g') ∧
    ((∀ g g' g'' : GtPtF D F, g.IsAdd g' g'' ↔ g'' = g + g') ∧ (∀ g : GtPtF D F, g.IsZero ↔ g = 0) ∧
      ∀ (k : ℕ) (g h : GtPtF D F), GtPtF.IsNsmul k g h ↔ h = k • g) ∧
    ((∀ (y : D.X) (g : GtPtF D F), GtPtF.IsIota y g ↔ g = iota hB F y) ∧
      (∀ g : GtPtF D F, gtProj D F g = Additive.ofMul g.b) ∧
      (0 : GtPtF D F).b = 1 ∧ ∀ g g' : GtPtF D F, (g + g').b = g.b * g'.b) ∧
    (∀ k : ℕ, Equivalence (QkPt.Equiv D F (k := k)) ∧ (∀ p p' : QkPt D F k, ∃ r, QkAdd p p' r) ∧
      ∀ p p' q q' r r' : QkPt D F k, QkPt.Equiv D F p q → QkPt.Equiv D F p' q' → QkAdd p p' r →
        (QkAdd q q' r' ↔ QkPt.Equiv D F r r')) ∧
    (∀ (O : Type) [CommRing O] [StarRing O] [Module O D.X] (oa : D.OAct O),
      letI := gtModule hG oa F
      (∀ (a : O) (g g' : GtPtF D F), GtAct oa a g g' ↔ g' = a • g) ∧
      (∀ (a : O) (y : D.X), iota hB F (a • y) = a • iota hB F y) ∧
      (∀ (a : O) (g : GtPtF D F), (a • g).b = g.b ≫ oa.onB.act a) ∧
      ∀ (k : ℕ) (a : O), (∀ p : QkPt D F k, ∃ r, QkAct oa a p r) ∧
        ∀ p q r r' : QkPt D F k, QkPt.Equiv D F p q → QkAct oa a p r → (QkAct oa a q r' ↔ QkPt.Equiv D F r r')) ∧
    ∀ (F' : Type) [Field F'] [Algebra (FractionRing R) F'] (f : F →+* F'),
      f.comp (algebraMap (FractionRing R) F) = algebraMap (FractionRing R) F' → ∀ k : ℕ,
      (∀ p : QkPt D F k, ∃! p' : QkPt D F' k, QkExt f p p') ∧
      (∀ (p q : QkPt D F k) (p' q' : QkPt D F' k), QkExt f p p' → QkExt f q q' → QkPt.Equiv D F p q →
        QkPt.Equiv D F' p' q') ∧
      (∀ (p q r : QkPt D F k) (p' q' r' : QkPt D F' k), QkExt f p p' → QkExt f q q' → QkExt f r r' → QkAdd p q r →
        QkAdd p' q' r') ∧
      ∀ (O : Type) [CommRing O] [StarRing O] [Module O D.X] (oa : D.OAct O) (a : O) (p r : QkPt D F k)
        (p' r' : QkPt D F' k), QkExt f p p' → QkExt f r r' → QkAct oa a p r → QkAct oa a p' r' :=
  ⟨fun _ _ => gt_ext, ⟨isAdd_iff_eq, isZero_iff_eq, isNsmul_iff_eq⟩, ⟨isIota_iff_eq hB, gtProj_apply, zero_b, add_b⟩,
    fun _ => ⟨equiv_equivalence hB, fun p p' => ⟨_, qkAdd_qkAdd hB p p'⟩,
      fun _ _ _ _ _ _ h h' e => qkAdd_iff_of_equiv hB h h' e⟩,
    fun _ _ _ _ oa => ⟨gtAct_iff_eq_gtSmul hG oa, iota_smul hG oa hB, gtSmul_b hG oa,
      fun _ a => ⟨fun p => ⟨_, qkAct_qkSmul hB hG oa a p⟩, fun _ _ _ _ h e => qkAct_iff_of_equiv hB hG oa h e⟩⟩,
    fun _ _ _ f hf _ => ⟨existsUnique_qkExt hB f hf, fun _ _ _ _ => equiv_of_qkExt hB f hf,
      fun _ _ _ _ _ _ => qkAdd_of_qkExt hB f hf, fun _ _ _ _ oa _ _ _ _ _ => qkAct_of_qkExt hB f hf hG oa⟩⟩
end GlobalTheory.TorusExt
