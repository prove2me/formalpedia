-- Prove2me | solution 1 for GlobalTheory.ProjSpace.toProj_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:22:02.394548+00:00
-- url     : https://prove2.me/submissions/c32366f2-8732-4626-acdc-d323e92c884f

import Mathlib
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Theorems.hex_e0.hex_1f.Thm_GlobalTheory_ProjSpace_secMaps_toProjIso
import Theorems.hex_88.hex_b7.Thm_GlobalTheory_ProjSpace_toProjIso_isGen
import Theorems.hex_91.hex_c2.Thm_GlobalTheory_ProjSpace_eq_toProjIso
import Theorems.hex_c4.hex_40.Thm_GlobalTheory_ProjSpace_eq_toProj_of_secMaps
import Theorems.hex_49.hex_dd.Thm_GlobalTheory_ProjSpace_toProj_secScale
import Theorems.hex_e7.hex_c4.Thm_GlobalTheory_ProjSpace_toProj_eq_of_secMaps
import Theorems.hex_84.hex_eb.Thm_GlobalTheory_ProjSpace_iSup_nonzeroLocus_of_secMaps
import Theorems.hex_f9.hex_69.Thm_GlobalTheory_ProjSpace_toProj_secPull
import Theorems.hex_98.hex_2f.Thm_GlobalTheory_ProjSpace_isProjOver_polAV
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus PolAV RelAmple VeryAmpleAt powOver)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG LBIso IsProjOver)
open ReciprocityTheory.ChartRestriction.G.DVR.SecOps (secScale)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.AbLaw
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {M : ℕ} {Y Z : Scheme.{0}} {L L' : LB Y}
namespace GlobalTheory.ProjSpace
theorem _root_.solution (f : Y ⟶ Sp R) (s : Fin (M + 1) → L.Sec) (hs : ⨆ i, nonzeroLocus (s i) = ⊤) :
    toProj f s hs ≫ PSpace.str R M = f ∧
    (∃ h : ∀ i, toProj f s hs ⁻¹ᵁ Proj.basicOpen (grading R M) (X i) = nonzeroLocus (s i),
      ∀ i j k, resG Y (inf_le_right : nonzeroLocus (s i) ⊓ L.U k ≤ L.U k) ((s j).f k) =
        resG Y inf_le_left (((toProj f s hs).appLE (chart R M i) _ (h i).ge).hom (ratio R M i j)) *
          resG Y inf_le_right ((s i).f k)) ∧
    (∃! w : LB.Iso ((O1 R M).pull (toProj f s hs)) L,
      w.IsGen ∧ ∀ j, SecMaps w (secPull (coord R M j) (toProj f s hs)) (s j)) ∧
    (∀ (φ : Y ⟶ PSpace R M) (w : LB.Iso ((O1 R M).pull φ) L), φ ≫ PSpace.str R M = f →
      (∀ j, SecMaps w (secPull (coord R M j) φ) (s j)) → φ = toProj f s hs) ∧
    (∀ u : Γ(Y, ⊤)ˣ, ∃ hu : ⨆ i, nonzeroLocus (secScale u.val (s i)) = ⊤,
      toProj f (fun i => secScale u.val (s i)) hu = toProj f s hs) ∧
    (∀ (B : LB Y) (t : Fin (M + 1) → B.Sec) (w : LB.Iso L B), L.IsLB → B.IsLB →
      (∀ j, SecMaps w (s j) (t j)) → ∃ ht : ⨆ i, nonzeroLocus (t i) = ⊤, toProj f t ht = toProj f s hs) ∧
    (∀ (T : Scheme.{0}) (g : T ⟶ Y), ∃ hg : ⨆ i, nonzeroLocus (secPull (s i) g) = ⊤,
      toProj (g ≫ f) (fun i => secPull (s i) g) hg = g ≫ toProj f s hs) ∧
    (IsClosedImmersion (toProj f s hs) ↔ VeryAmpleBy f L s) ∧
    ∀ P : PolAV (Sp R), IsProjOver P.A.hom :=
  ⟨toProj_str f s hs,
    ⟨toProj_preimage_chart f s hs, fun i j k => (secRatio_spec (s i) (s j) k).trans
      (congrArg (resG Y inf_le_left · * _) (pullRatio_toProj f s hs i j).symm)⟩,
    ⟨toProjIso f s hs, ⟨toProjIso_isGen f s hs, secMaps_toProjIso f s hs⟩,
      fun _ hw => eq_toProjIso f s hs hw.2⟩,
    fun _ _ hφ hw => eq_toProj_of_secMaps hs hφ hw,
    fun u => ⟨_, toProj_secScale hs u⟩,
    fun _ _ _ hL hB hw => ⟨iSup_nonzeroLocus_of_secMaps hs hL hB hw, toProj_eq_of_secMaps hs _ hw⟩,
    fun _ g => ⟨_, toProj_secPull hs g⟩,
    ⟨fun h => (veryAmpleBy_iff f s).2 ⟨hs, h⟩, fun h => ((veryAmpleBy_iff f s).1 h).2⟩,
    isProjOver_polAV⟩
end GlobalTheory.ProjSpace
