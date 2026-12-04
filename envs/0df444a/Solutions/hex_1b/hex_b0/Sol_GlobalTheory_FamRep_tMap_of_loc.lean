-- Prove2me | solution 1 for GlobalTheory.FamRep.tMap_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:30:43.147484+00:00
-- url     : https://prove2.me/submissions/45f2a72e-f8bc-4373-9e57-56341ee72c00

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_0b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SurjectiveAppTopPullbackSndOfApp
import Definitions.hex_03.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AppTopSurjective
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_71.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsGrpPullbackOfLoc
import Theorems.hex_ea.hex_7a.Thm_GlobalTheory_FamRep_hom_ext_loc
import Theorems.hex_58.hex_92.Thm_GlobalTheory_FamRep_range_of_isPullback
import Theorems.hex_05.hex_05.Thm_GlobalTheory_FamRep_isGrpPullback_of_loc
import Theorems.hex_b1.hex_41.Thm_GlobalTheory_FamRep_lbIso_of_loc
import Theorems.hex_ae.hex_f4.Thm_GlobalTheory_FamRep_tMap_iff
import Theorems.hex_de.hex_fd.Thm_GlobalTheory_FamRep_lbIso_pull_pull
import Theorems.hex_e2.hex_ae.Thm_GlobalTheory_FamRep_exists_glue_tm
import Theorems.hex_bf.hex_67.Thm_GlobalTheory_PolBaseChange_rigidified_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.FamRep
variable {o : Type} [CommRing o] {S S' S'' : Scheme.{0}} {g k : ℕ} {J : Type} {b : TBase o k}
  {s : S ⟶ Sp o} {s' : S' ⟶ Sp o} {s'' : S'' ⟶ Sp o}
namespace GlobalTheory.FamRep
theorem _root_.solution (hG : Out.GlobalFnsSt) (t t' : TObj g k J b s)
    (h : ∀ p : S, ∃ (W : Scheme.{0}) (x : W ⟶ S) (u : TObj g k J b (x ≫ s)),
      IsOpenImmersion x ∧ p ∈ Set.range x ∧ TMap u t x ∧ TMap u t' x)
    (hp : ∀ (t : TObj g k J b s) (R : Type) [CommRing R] (z : Sp R ⟶ S), ∃ w : TObj g k J b (z ≫ s), TMap w t z)
    (hu : ∀ (t : TObj g k J b s) (R : Type) [CommRing R] (z : Sp R ⟶ S) (w : TObj g k J b (z ≫ s)) φ φ',
      IsOpenImmersion z → IsTM w t z φ → IsTM w t z φ' → φ = φ') : TMap t t' (𝟙 S) := by
  choose W x u hx hc ha ha' using h
  choose a ha using fun p => tMap_iff.1 (ha p)
  choose a' ha' using fun p => tMap_iff.1 (ha' p)
  obtain ⟨φ, hφ⟩ := exists_glue_tm t t' W x u a a' hx (fun p => ⟨p, hc p⟩) ha ha' (hp t) (hu t')
  obtain ⟨φ', hφ'⟩ := exists_glue_tm t' t W x u a' a hx (fun p => ⟨p, hc p⟩) ha' ha (hp t') (hu t)
  have ext : ∀ {Y : Scheme.{0}} {f f' : t.A.left ⟶ Y}, (∀ p, a p ≫ f = a p ≫ f') → f = f' := fun H =>
    hom_ext_loc fun q => ⟨_, a (t.A.hom q), MorphismProperty.of_isPullback (ha _).1.1.flip (hx _),
      (range_of_isPullback (ha _).1.1 q).2 (hc _), H _⟩
  have ext' : ∀ {Y : Scheme.{0}} {f f' : t'.A.left ⟶ Y}, (∀ p, a' p ≫ f = a' p ≫ f') → f = f' := fun H =>
    hom_ext_loc fun q => ⟨_, a' (t'.A.hom q), MorphismProperty.of_isPullback (ha' _).1.1.flip (hx _),
      (range_of_isPullback (ha' _).1.1 q).2 (hc _), H _⟩
  have : IsIso φ := ⟨φ', ext fun p => by rw [← Category.assoc, hφ, hφ', Category.comp_id],
    ext' fun p => by rw [← Category.assoc, hφ', hφ, Category.comp_id]⟩
  have gp : IsGrpPullback t.A t'.A (𝟙 S) φ :=
    isGrpPullback_of_loc φ (ext fun p => by rw [← Category.assoc, hφ, (ha p).1.1.w, (ha' p).1.1.w])
      fun p => ⟨W p, x p, (u p).A, inferInstance, a p, hx p, hc p, (ha p).1, by rw [hφ]; exact (ha' p).1⟩
  refine ⟨φ, gp, ?_, fun i => hom_ext_loc fun p => ⟨W p, x p, hx p, hc p, ?_⟩, fun j => ext fun p => ?_⟩
  · refine lbIso_of_loc hG t.ab t.isLB (pull_isLB t'.isLB _) t.rigid (PolBaseChange.rigidified_pull gp t'.rigid)
      fun p => ⟨W p, _, x p, a p, _, hx p, hc p, (ha p).1.1, ?_⟩
    have H := (ha' p).2.1
    rw [← hφ] at H
    exact LBIso.trans (pull_isLB t.isLB _) (u p).isLB (pull_isLB (pull_isLB t'.isLB _) _) (ha p).2.1.symm
      (LBIso.trans (u p).isLB (pull_isLB t'.isLB _) (pull_isLB (pull_isLB t'.isLB _) _) H
        (lbIso_pull_pull t'.isLB φ (a p)).symm)
  · rw [← Category.assoc, ← (ha p).2.2.1, Category.assoc, hφ, (ha' p).2.2.1, Category.id_comp]
  · rw [← Category.assoc, ← (ha p).2.2.2, Category.assoc, hφ, (ha' p).2.2.2, ← Category.assoc, hφ]
end GlobalTheory.FamRep
