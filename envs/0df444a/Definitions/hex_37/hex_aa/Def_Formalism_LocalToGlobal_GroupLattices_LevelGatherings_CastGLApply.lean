-- Prove2me | Definitions.hex_37.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_CastGLApply
-- name    : Formalism_LocalToGlobal_GroupLattices_LevelGatherings_CastGLApply
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:00:45.870047+00:00
-- url     : https://prove2.me/theorems/37aa68c9-cc9c-57ef-9377-b576a1b3d131
-- title:
--   Cast GLApply
-- statement:
--   Definitions and structural lemmas for Cast GLApply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/CastGLApply.lean

import Definitions.hex_fc.hex_2f.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_HostPlacesWeight
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
namespace Formalism.L2.G
open Formalism.MainNotions.G Formalism.UG NumberField IsDedekindDomain
open scoped TensorProduct
def castGL {a b : ℕ} (h : a = b) (R : Type) [CommRing R] : GL (Fin a) R ≃* GL (Fin b) R :=
  Units.mapEquiv (Matrix.reindexAlgEquiv ℕ R (finCongr h)).toMulEquiv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {k : ℕ}
  (σE : E →ₐ[F] E) (J : Matrix (Fin k) (Fin k) E)
  (Up : Subgroup (GL (Fin k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)))
abbrev compC : Type :=
  ClassSet ((ratPts σE J (FiniteAdeleRing (𝓞 F) F)).subgroupOf (UPts σE J (FiniteAdeleRing (𝓞 F) F)))
    (Up.subgroupOf (UPts σE J (FiniteAdeleRing (𝓞 F) F)))
def gamC (y : GL (Fin k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) : Subgroup (UJ (σE : E →+* E) J) :=
  ((Up.map (MulAut.conj y).toMonoidHom).comap
    (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)))).subgroupOf (UJ (σE : E →+* E) J)
def gamMat (y : GL (Fin k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) : gamC σE J Up y →* GL (Fin k) E :=
  (UJ (σE : E →+* E) J).subtype.comp (gamC σE J Up y).subtype
def gamToUp (y : GL (Fin k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) : gamC σE J Up y →* Up :=
  ((MulAut.conj y⁻¹).toMonoidHom.comp
    ((bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F))).comp (gamMat σE J Up y))).codRestrict Up (by
      intro γ
      have h : bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (gamMat σE J Up y γ) ∈
          Up.map (MulAut.conj y).toMonoidHom := γ.2
      obtain ⟨u, hu, hγ⟩ := h
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at hγ ⊢
      rw [← hγ]
      simpa [mul_assoc] using hu)
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} {m : ℕ}
abbrev levC (hS : HidaSetting p n' W Qq O Kf ι σ j w) (nV r : ℕ) (lam0 : Fin nV → Fin n' → Fin (m + 1) → ℤ)
    (dom : ∀ v, IsDominant (lam0 v)) (hk : m + 1 = k) (iw : Fin nV → (E →+* Qq)) (fr : Fin nV → GL (Fin k) Qq) (ψ : Up →* Oˣ)
    (y : GL (Fin k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) : Level (placesConst hS nV m r lam0 dom) where
  Γ := gamC σE J Up y
  act := fun v => (castGL hk Qq).symm.toMonoidHom.comp
    ((MulAut.conj (fr v)⁻¹).toMonoidHom.comp ((bc (iw v)).comp (gamMat σE J Up y)))
  χ := ψ.comp (gamToUp σE J Up y)
abbrev gatConst (hS : HidaSetting p n' W Qq O Kf ι σ j w) (nV r : ℕ) (lam0 : Fin nV → Fin n' → Fin (m + 1) → ℤ)
    (dom : ∀ v, IsDominant (lam0 v)) (hk : m + 1 = k) (iw : Fin nV → (E →+* Qq)) (fr : Fin nV → GL (Fin k) Qq) (ψ : Up →* Oˣ)
    (y : compC σE J Up → GL (Fin k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) [Finite (compC σE J Up)] (e : ℕ) : GAtP p where
  O := O
  Kf := Kf
  P := placesConst hS nV m r lam0 dom
  comp := compC σE J Up
  finComp := Fintype.ofFinite _
  lev := fun i => levC σE J Up hS nV r lam0 dom hk iw fr ψ (y i)
  e := e
end Formalism.L2.G


