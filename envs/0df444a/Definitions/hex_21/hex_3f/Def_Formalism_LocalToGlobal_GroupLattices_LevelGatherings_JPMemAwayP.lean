-- Prove2me | Definitions.hex_21.hex_3f.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_JPMemAwayP
-- name    : Formalism_LocalToGlobal_GroupLattices_LevelGatherings_JPMemAwayP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T07:07:42.79117+00:00
-- url     : https://prove2.me/theorems/213f3c9b-0be4-5dfe-9f6e-2753b7e7d0f4
-- title:
--   JPMem Away P
-- statement:
--   Definitions and structural lemmas for JPMem Away P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/JPMemAwayP.lean

import Definitions.hex_08.hex_dd.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapENe
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Theorems.hex_a9.hex_4d.Thm_Formalism_BasicNotions_Spaces_baseGram_isHermitian
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8d.hex_d9.Thm_Formalism_UG_P_split_group_points
import Theorems.hex_f7.hex_9b.Thm_Formalism_UG_P_split_unitary_group_iso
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
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
namespace Formalism.L2.G
section Local
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : Type} [Fintype n] [DecidableEq n]
theorem exists_locGL (σE : E →ₐ[F] E) (J : Matrix n n E) (hJ : IsHerm (σE : E →+* E) J) (hdet : IsUnit J.det)
    (R' : Type) [CommRing R'] [Algebra F R'] (φ : E ⊗[F] R' ≃+* R' × R')
    (hφ : ∀ x, φ (sigR σE R' x) = swapR R' (φ x)) :
    ∃ e : UPts σE J R' ≃* GL n R', ∀ X, e X = bc ((RingHom.fst R' R').comp φ.toRingHom) (X : GL n (E ⊗[F] R')) := by
  set ρ : E →+* R' × R' := (φ : E ⊗[F] R' →+* R' × R').comp (inclE (F := F) R') with hρ
  set J1 : Matrix n n R' := J.map ((RingHom.fst R' R').comp ρ) with hJ1
  have hsw : ∀ x : E, ρ (σE x) = swapR R' (ρ x) := by
    intro x
    have h0 := hφ (inclE (F := F) R' x)
    show φ ((σE x) ⊗ₜ[F] (1 : R')) = swapR R' (φ (inclE (F := F) R' x))
    rw [← h0]
    show φ ((σE x) ⊗ₜ[F] (1 : R')) = φ ((Algebra.TensorProduct.map σE (AlgHom.id F R')) (x ⊗ₜ[F] (1 : R')))
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  have hJs : J.map ρ = splitJ J1 := by
    ext a b
    · rfl
    · have h1 : σE (J b a) = J a b := by
        have := congrFun (congrFun hJ a) b
        simpa [cT] using this
      show (ρ (J a b)).2 = (ρ (J b a)).1
      rw [← h1, hsw]
      rfl
  have hd1 : IsUnit J1.det := by
    rw [hJ1, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hdet.map _
  have hsp : ∃ e : UPts σE J R' ≃* UJ (swapR R') (splitJ J1),
      ∀ g, (e g : GL n (R' × R')) = bc (φ : E ⊗[F] R' →+* R' × R') g := by
    rw [← hJs]
    exact Formalism.UG.P.split_group_points F E n σE J R' φ hφ
  obtain ⟨e1, h1⟩ := hsp
  obtain ⟨e2, h2⟩ := Formalism.UG.P.split_unitary_group_iso R' n J1 hd1
  refine ⟨e1.trans e2, fun X => ?_⟩
  rw [MulEquiv.trans_apply, h2, h1]
  rfl
def locGL (σE : E →ₐ[F] E) (J : Matrix n n E) (hJ : IsHerm (σE : E →+* E) J) (hdet : IsUnit J.det)
    (R' : Type) [CommRing R'] [Algebra F R'] (φ : E ⊗[F] R' ≃+* R' × R')
    (hφ : ∀ x, φ (sigR σE R' x) = swapR R' (φ x)) : UPts σE J R' ≃* GL n R' :=
  Classical.choose (exists_locGL σE J hJ hdet R' φ hφ)
end Local
section AtP
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
    {L : ColLevel R F E sp gp C A clsLat} {p nV : ℕ} {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
abbrev LocId.plc (I : LocId L p nV W Qq) (v : Fin nV) : HeightOneSpectrum (𝓞 F) := (I.pl v).1
theorem LocId.plc_inj (I : LocId L p nV W Qq) : Function.Injective I.plc :=
  fun _ _ h => I.pl.injective (Subtype.ext h)
def LocId.uGL (I : LocId L p nV W Qq) (hdet : IsUnit sp.gram0.det) (v : Fin nV) :
    UPts sp.cm.sig sp.gram0 ((I.plc v).adicCompletion F) ≃* GL (Fin R.k) ((I.plc v).adicCompletion F) :=
  locGL sp.cm.sig sp.gram0 sp.baseGram_isHermitian hdet _ (I.spl (I.plc v) (I.pl v).2) (I.spl_sig (I.plc v) (I.pl v).2)
def jP (I : LocId L p nV W Qq) (hdet : IsUnit sp.gram0.det) :
    (∀ v : Fin nV, GL (Fin R.k) ((I.plc v).adicCompletion F)) →* UPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F) :=
  (secAll F E sp.cm.sig sp.gram0 I.plc I.plc_inj).comp
    (Pi.monoidHom fun v => (I.uGL hdet v).symm.toMonoidHom.comp (Pi.evalMonoidHom _ v))
end AtP
end Formalism.L2.G


