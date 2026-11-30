-- Prove2me | solution 1 for GlobalTheory.LBDescent.exists_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:08:55.027983+00:00
-- url     : https://prove2.me/submissions/68a26529-e73e-4faa-adf3-27c79e7084d5

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_61.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleDescentToSubfield
import Theorems.hex_07.hex_91.Thm_GlobalTheory_exists_common_refinement
import Theorems.hex_3e.hex_38.Thm_GlobalTheory_exists_pullU_eq
import Theorems.hex_be.hex_4c.Thm_GlobalTheory_gm_id_pullU
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.LBDescent
variable {I : Type} [SmallCategory I] [IsCofiltered I]
variable (D : I ⥤ Scheme.{0}) {X : Scheme.{0}} (π : ∀ i, X ⟶ D.obj i)
  (w : ∀ {i j} (f : i ⟶ j), π i ≫ D.map f = π j) (hc : IsLimit (schemeConeOfFamily D π w))
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
omit [∀ i, CompactSpace (D.obj i)]
include hc
namespace GlobalTheory.LBDescent
theorem _root_.solution {j : I} (M : LB (D.obj j)) [Finite M.ι]
    (hM : ∀ a, IsCompact (M.U a : Set (D.obj j)))
    (h : ∀ (y : X) a b c, π j y ∈ M.U a → π j y ∈ M.U b → π j y ∈ M.U c →
      gm (π j) y _ (M.g a b) * gm (π j) y _ (M.g b c) = gm (π j) y _ (M.g a c)) :
    ∃ (k : I) (g : k ⟶ j), ∀ (z : D.obj k) a b c, D.map g z ∈ M.U a → D.map g z ∈ M.U b →
      D.map g z ∈ M.U c →
      gm (D.map g) z _ (M.g a b) * gm (D.map g) z _ (M.g b c) = gm (D.map g) z _ (M.g a c) := by
  have l₁ : ∀ a b c, M.U a ⊓ M.U b ⊓ M.U c ≤ M.U a ⊓ M.U b := fun a b c => inf_le_left
  have l₂ : ∀ a b c, M.U a ⊓ M.U b ⊓ M.U c ≤ M.U b ⊓ M.U c := fun a b c _ hy => ⟨hy.1.2, hy.2⟩
  have l₃ : ∀ a b c, M.U a ⊓ M.U b ⊓ M.U c ≤ M.U a ⊓ M.U c := fun a b c _ hy => ⟨hy.1.1, hy.2⟩
  obtain ⟨k, g, hk⟩ := exists_common_refinement (i := j)
    (fun (p : M.ι × M.ι × M.ι) k g =>
      pullU (D.map g) _ (res (l₁ p.1 p.2.1 p.2.2) (M.g p.1 p.2.1) * res (l₂ p.1 p.2.1 p.2.2) (M.g p.2.1 p.2.2)) =
        pullU (D.map g) _ (res (l₃ p.1 p.2.1 p.2.2) (M.g p.1 p.2.2)))
    (by
      intro p k g k' g' h
      rw [D.map_comp]
      exact congrArg (pullU (D.map g') _) h)
    (by
      rintro ⟨a, b, c⟩
      refine exists_pullU_eq D π w hc ?_ _ _ fun y hy => ?_
      · exact QuasiSeparatedSpace.inter_isCompact _ _ (M.U a ⊓ M.U b).isOpen
          (QuasiSeparatedSpace.inter_isCompact _ _ (M.U a).isOpen (hM a) (M.U b).isOpen (hM b))
          (M.U c).isOpen (hM c)
      · rw [map_mul, gm_res _ y _ hy, gm_res _ y _ hy, gm_res _ y _ hy]
        exact h y a b c hy.1.1 hy.1.2 hy.2)
  refine ⟨k, g, fun z a b c ha hb hc' => ?_⟩
  have hz : D.map g z ∈ M.U a ⊓ M.U b ⊓ M.U c := ⟨⟨ha, hb⟩, hc'⟩
  have e := (gm_id_pullU (D.map g) z _ hz _).symm.trans
    ((congrArg (gm (𝟙 (D.obj k)) z (D.map g ⁻¹ᵁ (M.U a ⊓ M.U b ⊓ M.U c))) (hk (a, b, c))).trans
      (gm_id_pullU (D.map g) z _ hz _))
  rwa [map_mul, gm_res _ z _ hz, gm_res _ z _ hz, gm_res _ z _ hz] at e
end GlobalTheory.LBDescent
