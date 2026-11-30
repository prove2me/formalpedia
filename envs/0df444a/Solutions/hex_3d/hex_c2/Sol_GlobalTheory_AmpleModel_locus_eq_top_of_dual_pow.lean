-- Prove2me | solution 1 for GlobalTheory.AmpleModel.locus_eq_top_of_dual_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:32:48.146107+00:00
-- url     : https://prove2.me/submissions/f8daf222-1d7e-4347-bb4b-0c5ae548720d

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_70.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_LocusEqTopOfDualPow
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_90.hex_c0.Thm_GlobalTheory_nonzeroLocus_inf_chart
import Theorems.hex_19.hex_69.Thm_GlobalTheory_nonzeroLocus_inf_powSecFn
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AmpleModel
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LBGerm GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}}
namespace GlobalTheory.AmpleModel
theorem _root_.solution [IrreducibleSpace X] (hF : IsField Γ(X, ⊤)) {L : LB X} (hL : L.IsLB) {n : ℕ}
    (hn : 1 ≤ n) (t : (lbPow (CechPic.dual L) n).Sec) (ht : nonzeroLocus t ≠ ⊥) (s : L.Sec)
    (hs : nonzeroLocus s ≠ ⊥) : nonzeroLocus s = ⊤ := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ∀ i, Γ(X, L.U i), ∀ i, τ i = powSecFn t i := ⟨fun i => powSecFn t i, fun _ => rfl⟩
  let f : ∀ i, Γ(X, L.U i) := fun i => τ i * s.f i ^ n
  have hc : TopCat.Presheaf.IsCompatible X.presheaf L.U f := fun i j => by
    have e1 := powSecFn_compat t i j
    have e2 := s.compat i j
    rw [← hτ, ← hτ] at e1
    change resG X (inf_le_left : L.U i ⊓ L.U j ≤ L.U i) (τ i) =
      ((L.g i j)⁻¹).val ^ n * resG X (inf_le_right : L.U i ⊓ L.U j ≤ L.U j) (τ j) at e1
    change resG X (inf_le_left : L.U i ⊓ L.U j ≤ L.U i) (s.f i) =
      (L.g i j).val * resG X (inf_le_right : L.U i ⊓ L.U j ≤ L.U j) (s.f j) at e2
    change resG X (inf_le_left : L.U i ⊓ L.U j ≤ L.U i) (f i) = resG X (inf_le_right : L.U i ⊓ L.U j ≤ L.U j) (f j)
    simp only [f, map_mul, map_pow]
    rw [e1, e2, mul_pow, mul_mul_mul_comm, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  obtain ⟨c, hc', -⟩ := X.sheaf.existsUnique_gluing' L.U ⊤ (fun i => homOfLE le_top) hL.cover.ge f hc
  have hci : ∀ i, resG X (le_top : L.U i ≤ ⊤) c = f i := hc'
  have hb : ∀ i, L.U i ⊓ X.basicOpen c = nonzeroLocus t ⊓ nonzeroLocus s ⊓ L.U i := fun i => by
    have e : X.basicOpen (resG X (le_top : L.U i ≤ ⊤) c) = L.U i ⊓ X.basicOpen c := X.basicOpen_res _ _
    have e3 : X.basicOpen (τ i) = nonzeroLocus t ⊓ L.U i := (hτ i).symm ▸ (nonzeroLocus_inf_powSecFn t i).symm
    rw [← e, hci, Scheme.basicOpen_mul, X.basicOpen_pow _ hn, e3, ← nonzeroLocus_inf_chart]
    ext y
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩⟩
  have ne : ∀ U : X.Opens, U ≠ ⊥ → (U : Set X).Nonempty := fun U h => (Opens.ne_bot_iff_nonempty U).1 h
  obtain ⟨y, hyt, hys⟩ := nonempty_preirreducible_inter (nonzeroLocus t).isOpen (nonzeroLocus s).isOpen (ne _ ht) (ne _ hs)
  obtain ⟨i, hi⟩ := exists_chart hL y
  have hy : y ∈ X.basicOpen c := ((hb i).ge ⟨⟨hyt, hys⟩, hi⟩).2
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact (X.basicOpen_zero ⊤).le hy
  obtain ⟨d, hd⟩ := hF.mul_inv_cancel hc0
  have hu : X.basicOpen c = ⊤ := X.basicOpen_of_isUnit (IsUnit.of_mul_eq_one d hd)
  refine top_le_iff.1 fun z _ => ?_
  obtain ⟨j, hj⟩ := exists_chart hL z
  exact ((hb j).le ⟨hj, hu.ge trivial⟩).1.2
end GlobalTheory.AmpleModel
