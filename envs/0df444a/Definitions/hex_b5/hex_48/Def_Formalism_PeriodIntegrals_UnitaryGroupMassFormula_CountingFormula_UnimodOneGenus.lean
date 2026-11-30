-- Prove2me | Definitions.hex_b5.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnimodOneGenus
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnimodOneGenus
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:08:11.465977+00:00
-- url     : https://prove2.me/theorems/b5482656-663e-5766-9099-4366344e152b
-- title:
--   Unimod One Genus
-- statement:
--   Definitions and structural lemmas for Unimod One Genus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/UnimodOneGenus.lean

import Mathlib
import Definitions.hex_84.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ZMemPerp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_38.hex_68.Thm_Formalism_HermitianLattices_Ext_L3_StandardSymmetricSums_star_int
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def UnimodOneGenus : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [StarRing K] (V : Type) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K),
    Formalism.HermitianLatticesTheory.IsCMUnram K → h.IsSymm → h.Nondegenerate →
    ∀ L M : Submodule (𝓞 K) V, Submodule.IsLattice K L → Submodule.IsLattice K M →
      Formalism.HermitianLatticesTheory.IsUnimodular h L → Formalism.HermitianLatticesTheory.IsUnimodular h M → Formalism.HermitianLatticesTheory.SameGenus h L M
section Constr
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
def aaI (a : Fin D.R.rS) : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E :=
  ddS D ^ (-((D.R.rS : ℤ) - (a : ℕ)))
def PartnerOK (f : Fin D.R.rS → (VS D).V) : Prop :=
  (∀ a b, (VS D).hT (F0.e a) (f b) = if a = b then 1 else 0) ∧ (∀ a b, (VS D).hT (f a) (f b) = 0) ∧
    ∀ a, (VS D).hT (f a) F0.z = 0
def vPr (f : Fin D.R.rS → (VS D).V) (v : (VS D).V) : (VS D).V :=
  v - ∑ a, (VS D).hT (F0.e a) v • f a
theorem vPr_add (f : Fin D.R.rS → (VS D).V) (v w : (VS D).V) :
    vPr D F0 f (v + w) = vPr D F0 f v + vPr D F0 f w := by
  simp only [vPr, map_add, add_smul, Finset.sum_add_distrib]
  abel
theorem vPr_smul (f : Fin D.R.rS → (VS D).V) (c : D.host.E) (v : (VS D).V) :
    vPr D F0 f (c • v) = c • vPr D F0 f v := by
  simp only [vPr, map_smul, smul_eq_mul, mul_smul, smul_sub, Finset.smul_sum]
theorem vPr_zero (f : Fin D.R.rS → (VS D).V) : vPr D F0 f 0 = 0 := by
  simp [vPr]
theorem fi_add {I : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E} {x y : D.host.E}
    (hx : x ∈ I) (hy : y ∈ I) : x + y ∈ I := by
  have h := Submodule.add_mem (I : Submodule (𝓞 D.host.E) D.host.E)
    (FractionalIdeal.mem_coe.mpr hx) (FractionalIdeal.mem_coe.mpr hy)
  exact FractionalIdeal.mem_coe.mp h
theorem fi_zero (I : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) : (0 : D.host.E) ∈ I := by
  exact FractionalIdeal.mem_coe.mp (Submodule.zero_mem (I : Submodule (𝓞 D.host.E) D.host.E))
theorem fi_mul {I : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E} (o : 𝓞 D.host.E) {x : D.host.E}
    (hx : x ∈ I) : (o : D.host.E) * x ∈ I := by
  have h := Submodule.smul_mem (I : Submodule (𝓞 D.host.E) D.host.E) o (FractionalIdeal.mem_coe.mpr hx)
  rw [Algebra.smul_def] at h
  exact FractionalIdeal.mem_coe.mp h
theorem star_int (o : 𝓞 D.host.E) : ∃ o' : 𝓞 D.host.E, (o' : D.host.E) = star (o : D.host.E) := by
  exact ⟨NumberField.RingOfIntegers.mapRingHom (starRingEnd D.host.E) o, rfl⟩
def lamC (f : Fin D.R.rS → (VS D).V) (M : Submodule (𝓞 D.host.E) (WbQ D F0)) :
    Submodule (𝓞 D.host.E) (VS D).V where
  carrier := {v | (∀ a, star ((VS D).hT (F0.e a) v) ∈ (aaI D a)⁻¹) ∧
    (∃ w : perpS (VS D) F0.X, (w : (VS D).V) = vPr D F0 f v ∧ (Submodule.Quotient.mk w : WbQ D F0) ∈ M) ∧
    ∀ a, (VS D).hT (f a) (vPr D F0 f v) ∈ aaI D a}
  add_mem' := by
    rintro v v' ⟨h1, ⟨w, hw, hwM⟩, h3⟩ ⟨h1', ⟨w', hw', hwM'⟩, h3'⟩
    refine ⟨fun a => ?_, ⟨w + w', ?_, ?_⟩, fun a => ?_⟩
    · rw [map_add, star_add]; exact fi_add D (h1 a) (h1' a)
    · rw [Submodule.coe_add, hw, hw', vPr_add]
    · rw [Submodule.Quotient.mk_add]; exact M.add_mem hwM hwM'
    · rw [vPr_add, map_add]; exact fi_add D (h3 a) (h3' a)
  zero_mem' := by
    refine ⟨fun a => ?_, ⟨0, ?_, ?_⟩, fun a => ?_⟩
    · simp only [map_zero, star_zero]; exact fi_zero D _
    · simp [vPr_zero]
    · simp
    · simp only [vPr_zero, map_zero]; exact fi_zero D _
  smul_mem' := by
    rintro o v ⟨h1, ⟨w, hw, hwM⟩, h3⟩
    have hs : o • v = (o : D.host.E) • v := (algebraMap_smul D.host.E o v).symm
    refine ⟨fun a => ?_, ⟨o • w, ?_, ?_⟩, fun a => ?_⟩
    · obtain ⟨o', ho'⟩ := star_int D o
      rw [hs, map_smul, smul_eq_mul, star_mul, ← ho', mul_comm]
      exact fi_mul D o' (h1 a)
    · rw [hs, vPr_smul, ← hw]
      show o • (w : (VS D).V) = _
      exact (algebraMap_smul D.host.E o (w : (VS D).V)).symm
    · rw [Submodule.Quotient.mk_smul]; exact M.smul_mem o hwM
    · rw [hs, vPr_smul, map_smul, smul_eq_mul]; exact fi_mul D o (h3 a)
end Constr
def PartnerEx : Prop :=
  ∀ (D : D7) (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (Tn u)), ∃ f, PartnerOK D F0 f
def LamLattice : Prop :=
  ∀ (D : D7) (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (Tn u)) (f : Fin D.R.rS → (VS D).V)
    (M : Submodule (𝓞 D.host.E) (WbQ D F0)), PartnerOK D F0 f → IsGlueLat (hWb D F0) (zbar D F0) M →
      Submodule.IsLattice D.host.E (lamC D F0 f M)
def LamUnimod : Prop :=
  ∀ (D : D7) (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (Tn u)) (f : Fin D.R.rS → (VS D).V)
    (M : Submodule (𝓞 D.host.E) (WbQ D F0)), PartnerOK D F0 f → IsGlueLat (hWb D F0) (zbar D F0) M →
      Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT (lamC D F0 f M)
def LamFlag : Prop :=
  ∀ (D : D7) (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (Tn u)) (f : Fin D.R.rS → (VS D).V)
    (M : Submodule (𝓞 D.host.E) (WbQ D F0)), PartnerOK D F0 f → IsGlueLat (hWb D F0) (zbar D F0) M →
      F0.z ∈ lamC D F0 f M ∧ XLam (lamC D F0 f M) (lf D F0) = XS D F0 ∧
      (∀ c : D.host.E, c • F0.z ∈ Lsub (lamC D F0 f M) (lf D F0) → ∃ o : 𝓞 D.host.E, (o : D.host.E) = c) ∧
      Mof D F0 (lamC D F0 f M) = M
def LocGenXS : Prop :=
  ∀ (D : D7) (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (Tn u))
    (P : IsDedekindDomain.HeightOneSpectrum (𝓞 D.host.E)), ∃ c : Fin D.R.rS → D.host.E, (∀ a, c a ≠ 0) ∧
      (((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal → ∀ a, c a = 1) ∧
      (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (XS D F0) =
        Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Submodule.span (𝓞 D.host.E) (Set.range fun a => c a • F0.e a)))
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW


