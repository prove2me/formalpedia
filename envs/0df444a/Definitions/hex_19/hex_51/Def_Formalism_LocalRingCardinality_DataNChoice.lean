-- Prove2me | Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
-- name    : Formalism_LocalRingCardinality_DataNChoice
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T13:30:38.628156+00:00
-- url     : https://prove2.me/theorems/1951bb40-c65c-5260-b291-c7f61a935fc4
-- title:
--   Data NChoice
-- statement:
--   Definitions and structural lemmas for Data NChoice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataNChoice.lean

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
namespace Formalism.BasicNotions
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000 in

structure NChoice (D : D7) where

  twI : D.what₂.places.Pl → D.ntw.Tw
  twI_l : ∀ w, D.ntw.l (twI w) = D.what₂.places.resChar w
  sd : D.what₂.places.Pl → Bool

  Q : D.what₂.places.Pl → Finset (PlE D.host)
  k' : D.what₂.places.Pl → ℕ
  psi' : ∀ w, D.ntw.RCG (twI w) (Q w) →* (D.ntw.Ok (twI w) (k' w))ˣ

  Oe : D.what₂.places.Pl → Type
  [crOe : ∀ w, CommRing (Oe w)]
  [domOe : ∀ w, IsDomain (Oe w)]
  [dvrOe : ∀ w, IsDiscreteValuationRing (Oe w)]
  [algOe : ∀ w, Algebra (D.ntw.Ok (twI w) (k' w)) (Oe w)]
  [algOOe : ∀ w, Algebra (D.ntw.O (twI w)) (Oe w)]
  [towOe : ∀ w, IsScalarTower (D.ntw.O (twI w)) (D.ntw.Ok (twI w) (k' w)) (Oe w)]
  Oe_inj : ∀ w, Function.Injective (algebraMap (D.ntw.Ok (twI w) (k' w)) (Oe w))
  Oe_fin : ∀ w, Module.Finite (D.ntw.Ok (twI w) (k' w)) (Oe w)
  Oe_loc : ∀ w, IsLocalHom (algebraMap (D.ntw.Ok (twI w) (k' w)) (Oe w))

  embW : ∀ w, D.what₂.LL →+* FractionRing (Oe w)
  embW_w : ∀ w (x : D.what₂.LL), 0 ≤ D.what₂.places.val w x ↔
    embW w x ∈ (algebraMap (Oe w) (FractionRing (Oe w))).range

  eMt : ∀ w j, D.what₂.MtL (D.what₂.muTw w) j →ₛₗ[embW w]
    FractionRing (Oe w) ⊗[D.ntw.Ok (twI w) (k' w)]
      D.nexp.MtV (twI w) j (sd w) (k' w) (Q w) ((psi' w).comp (D.ntw.art (twI w) (Q w)))
  eMt_basis : ∀ w j, D.what₂.muAt w ≠ D.what₂.mu0 → 1 ≤ j → j ≤ D.R.m →
    ∀ b : Module.Basis (Module.Free.ChooseBasisIndex D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j))
      D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j),
    LinearIndependent (FractionRing (Oe w)) (fun i => eMt w j (b i)) ∧
      Submodule.span (FractionRing (Oe w)) (Set.range fun i => eMt w j (b i)) = ⊤
  eMt_lat : ∀ w j, D.what₂.muAt w ≠ D.what₂.mu0 → 1 ≤ j → j ≤ D.R.m → Submodule.span (Oe w)
      (eMt w j '' {x | D.what₂.jMt (D.what₂.muTw w) j x ∈ (D.what₂.MtLat (D.what₂.muTw w) j).gen}) =
    Submodule.span (Oe w)
      ((TensorProduct.mk (D.ntw.Ok (twI w) (k' w)) (FractionRing (Oe w))
          (D.nexp.MtV (twI w) j (sd w) (k' w) (Q w) ((psi' w).comp (D.ntw.art (twI w) (Q w)))) 1) ''
        (D.nexp.MtLat (twI w) j (sd w) (k' w) (Q w) ((psi' w).comp (D.ntw.art (twI w) (Q w))) :
          Set (D.nexp.MtV (twI w) j (sd w) (k' w) (Q w) ((psi' w).comp (D.ntw.art (twI w) (Q w))))))
attribute [instance] NChoice.crOe NChoice.domOe NChoice.dvrOe NChoice.algOe NChoice.algOOe NChoice.towOe
set_option synthInstance.maxHeartbeats 400000 in

def NChoice.kMapE {D : D7} (c : NChoice D) (w : D.what₂.places.Pl) :
    FractionRing (D.ntw.Ok (c.twI w) (c.k' w)) →+* FractionRing (c.Oe w) :=
  IsFractionRing.map (j := algebraMap (D.ntw.Ok (c.twI w) (c.k' w)) (c.Oe w)) (c.Oe_inj w)
namespace NChoice
section OfOk
variable {K V : Type} [CommRing K] [IsDomain K] [AddCommGroup V] [Module (FractionRing K) V] [Module K V]
  [IsScalarTower K (FractionRing K) V]
def fracEquiv (K V : Type) [CommRing K] [IsDomain K] [AddCommGroup V] [Module (FractionRing K) V] [Module K V]
    [IsScalarTower K (FractionRing K) V] : FractionRing K ⊗[K] V ≃ₗ[FractionRing K] V :=
  haveI := isLocalizedModule_id (nonZeroDivisors K) V (FractionRing K)
  (IsLocalizedModule.isBaseChange (nonZeroDivisors K) (FractionRing K) (LinearMap.id : V →ₗ[K] V)).equiv
theorem fracEquiv_tmul (a : FractionRing K) (x : V) : fracEquiv K V (a ⊗ₜ x) = a • x := by
  simp [fracEquiv, IsBaseChange.equiv_tmul]
theorem fracEquiv_symm (x : V) : (fracEquiv K V).symm x = (1 : FractionRing K) ⊗ₜ x := by
  rw [LinearEquiv.symm_apply_eq, fracEquiv_tmul, one_smul]
def toFrac {L W : Type} [Field L] [AddCommGroup W] [Module L W] {σ : L →+* FractionRing K} (f : W →ₛₗ[σ] V) :
    W →ₛₗ[σ] FractionRing K ⊗[K] V :=
  (fracEquiv K V).symm.toLinearMap.comp f
theorem toFrac_apply {L W : Type} [Field L] [AddCommGroup W] [Module L W] {σ : L →+* FractionRing K}
    (f : W →ₛₗ[σ] V) (x : W) : toFrac f x = (fracEquiv K V).symm (f x) := rfl
theorem toFrac_basis {L W : Type} [Field L] [AddCommGroup W] [Module L W] {σ : L →+* FractionRing K}
    (f : W →ₛₗ[σ] V) {ι : Type} (v : ι → W)
    (h : LinearIndependent (FractionRing K) (fun i => f (v i)) ∧
      Submodule.span (FractionRing K) (Set.range fun i => f (v i)) = ⊤) :
    LinearIndependent (FractionRing K) (fun i => toFrac f (v i)) ∧
      Submodule.span (FractionRing K) (Set.range fun i => toFrac f (v i)) = ⊤ := by
  simp only [toFrac_apply]
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1.map' (fracEquiv K V).symm.toLinearMap (fracEquiv K V).symm.ker, ?_⟩
  have h3 : (Set.range fun i => (fracEquiv K V).symm (f (v i))) =
      (fracEquiv K V).symm.toLinearMap '' Set.range fun i => f (v i) := by
    rw [← Set.range_comp]; rfl
  rw [h3, Submodule.span_image, h2, Submodule.map_top]
  exact LinearEquiv.range _
theorem toFrac_lat {L W : Type} [Field L] [AddCommGroup W] [Module L W] {σ : L →+* FractionRing K}
    (f : W →ₛₗ[σ] V) (S : Set W) (p : Submodule K V) (h : Submodule.span K (f '' S) = p) :
    Submodule.span K (toFrac f '' S) =
      Submodule.span K ((TensorProduct.mk K (FractionRing K) V 1) '' (p : Set V)) := by
  have h1 : toFrac f '' S = (TensorProduct.mk K (FractionRing K) V 1) '' (f '' S) := by
    rw [Set.image_image]
    exact Set.image_congr fun x _ => fracEquiv_symm (f x)
  rw [h1, Submodule.span_image, h, Submodule.span_image, Submodule.span_eq]
end OfOk
set_option synthInstance.maxHeartbeats 400000 in

def ofOk (D : D7) (twI : D.what₂.places.Pl → D.ntw.Tw) (twI_l : ∀ w, D.ntw.l (twI w) = D.what₂.places.resChar w)
    (sd : D.what₂.places.Pl → Bool) (Q : D.what₂.places.Pl → Finset (PlE D.host)) (k' : D.what₂.places.Pl → ℕ)
    (psi' : ∀ w, D.ntw.RCG (twI w) (Q w) →* (D.ntw.Ok (twI w) (k' w))ˣ)
    (embW : ∀ w, D.what₂.LL →+* FractionRing (D.ntw.Ok (twI w) (k' w)))
    (embW_w : ∀ w (x : D.what₂.LL), 0 ≤ D.what₂.places.val w x ↔
      embW w x ∈ (algebraMap (D.ntw.Ok (twI w) (k' w)) (FractionRing (D.ntw.Ok (twI w) (k' w)))).range)
    (eMt : ∀ w j, D.what₂.MtL (D.what₂.muTw w) j →ₛₗ[embW w]
      D.nexp.MtV (twI w) j (sd w) (k' w) (Q w) ((psi' w).comp (D.ntw.art (twI w) (Q w))))
    (eMt_basis : ∀ w j, D.what₂.muAt w ≠ D.what₂.mu0 → 1 ≤ j → j ≤ D.R.m →
      ∀ b : Module.Basis (Module.Free.ChooseBasisIndex D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j))
        D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j),
      LinearIndependent (FractionRing (D.ntw.Ok (twI w) (k' w))) (fun i => eMt w j (b i)) ∧
        Submodule.span (FractionRing (D.ntw.Ok (twI w) (k' w))) (Set.range fun i => eMt w j (b i)) = ⊤)
    (eMt_lat : ∀ w j, D.what₂.muAt w ≠ D.what₂.mu0 → 1 ≤ j → j ≤ D.R.m → Submodule.span (D.ntw.Ok (twI w) (k' w))
        (eMt w j '' {x | D.what₂.jMt (D.what₂.muTw w) j x ∈ (D.what₂.MtLat (D.what₂.muTw w) j).gen}) =
      D.nexp.MtLat (twI w) j (sd w) (k' w) (Q w) ((psi' w).comp (D.ntw.art (twI w) (Q w)))) : NChoice D where
  twI := twI
  twI_l := twI_l
  sd := sd
  Q := Q
  k' := k'
  psi' := psi'
  Oe w := D.ntw.Ok (twI w) (k' w)
  Oe_inj _ := Function.injective_id
  Oe_fin _ := Module.Finite.self _
  Oe_loc _ := ⟨fun _ h => h⟩
  embW := embW
  embW_w := embW_w
  eMt w j := toFrac (eMt w j)
  eMt_basis w j h0 h1 h2 b := toFrac_basis (eMt w j) b (eMt_basis w j h0 h1 h2 b)
  eMt_lat w j h0 h1 h2 := toFrac_lat (eMt w j) _ _ (eMt_lat w j h0 h1 h2)
end NChoice
end Formalism.BasicNotions
end


