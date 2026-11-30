-- Prove2me | solution 1 for GlobalTheory.DefiniteAbelian.ext_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:32:28.460156+00:00
-- url     : https://prove2.me/submissions/858b3263-f04d-4c70-9cad-00ccbc629a51

import Mathlib
import Definitions.hex_16.hex_65.Def_Formalism_SharpRestriction_AbelianModels_AbelianLocalSystemsExist
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffHasMultiplicities
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_5f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SubsingletonOfScalar
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b3.hex_6e.Thm_GlobalTheory_GroupRingConst_powChar_apply
import Theorems.hex_ac.hex_cc.Thm_GlobalTheory_GroupRingConst_pt_single
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.GroupRingConst.powChar_apply
attribute [local simp] GlobalTheory.GroupRingConst.pt_single
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefiniteAbelian
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {S S' : Scheme.{0}} {k : Type} [CommRing k]
namespace GlobalTheory.DefiniteAbelian
theorem _root_.solution {R A : Type} [CommRing R] [CommRing A] (i : R →+* A) (hi : Function.Injective i)
    {X : Scheme.{0}} (s : X ⟶ S) [IsSeparated s] (f g : Sp R ⟶ X) (hs : f ≫ s = g ≫ s)
    (h : spMap i ≫ f = spMap i ≫ g) : f = g := by
  let f' : Over.mk (f ≫ s) ⟶ Over.mk s := Over.homMk f rfl
  let g' : Over.mk (f ≫ s) ⟶ Over.mk s := Over.homMk g hs.symm
  have : IsSeparated (Over.mk s).hom := ‹_›
  have hci : IsClosedImmersion (equalizer.ι f' g').left := inferInstance
  let l : Over.mk (spMap i ≫ f ≫ s) ⟶ Over.mk (f ≫ s) := Over.homMk (spMap i) rfl
  obtain ⟨l', hl⟩ : ∃ l' : Sp A ⟶ (equalizer f' g').left, l' ≫ (equalizer.ι f' g').left = spMap i :=
    ⟨_, congrArg (·.left) (equalizer.lift_ι l (Over.OverMorphism.ext h : l ≫ f' = l ≫ g'))⟩
  have hc : (equalizer.ι f' g').left ≫ f = (equalizer.ι f' g').left ≫ g :=
    congrArg (·.left) (equalizer.condition f' g')
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.mp hci
  rw [he, ← Category.assoc, ← Spec.map_preimage (l' ≫ e.hom), ← Spec.map_comp] at hl
  have hI : I = ⊥ := le_bot_iff.mp fun x hx => hi (by
    have h8 := congrArg (fun φ => φ.hom x) (Spec.map_injective hl)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h8
    rw [← h8, Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero, map_zero])
  subst hI
  have : IsIso (CommRingCat.ofHom (Ideal.Quotient.mk (⊥ : Ideal (CommRingCat.of R)))) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact (RingEquiv.quotientBot R).symm.bijective
  rw [he] at hc
  exact (cancel_epi _).1 hc
end GlobalTheory.DefiniteAbelian
