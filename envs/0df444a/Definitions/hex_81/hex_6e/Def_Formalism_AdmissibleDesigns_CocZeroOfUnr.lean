-- Prove2me | Definitions.hex_81.hex_6e.Def_Formalism_AdmissibleDesigns_CocZeroOfUnr
-- name    : Formalism_AdmissibleDesigns_CocZeroOfUnr
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T18:41:05.741181+00:00
-- url     : https://prove2.me/theorems/816e2133-c0c3-5869-a894-74042ddb9905
-- title:
--   Coc Zero Of Unr
-- statement:
--   Definitions and structural lemmas for Coc Zero Of Unr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CocZeroOfUnr.lean

import Definitions.hex_d3.hex_3f.Def_Formalism_AdmissibleDesigns_BlockTwistedCyclotomic
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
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
attribute [local simp] Formalism.NG.epsMap_apply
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
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Finset Classical Formalism.BasicNotions
namespace Formalism.MainNotions.N.K.ShaT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.MainNotions.N.K.QS Formalism.RepresentationBoundsCohomology.FIN Pointwise
section Coc
variable {R G M : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M] (ρ : Representation R G M)
end Coc
section Rec
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (e : ℕ)
abbrev SS : Set (HeightOneSpectrum (𝓞 D.host.E)) := ((D.nd.ldat (D.nd.l i)).S : Set (HeightOneSpectrum (𝓞 D.host.E)))
theorem qzE_eq (g : GE D.nd) (m : Formalism.GaloisCohomology.QZ (D.nd.l i)) :
    qzE i e g m = Formalism.GaloisCohomology.qzTw (D.nd.ldat (D.nd.l i)) (e : ℤ) (toGS D.nd.Om (SS i) g) m := by
  have h := congrArg (fun f => f g) (D.nd.ldat (D.nd.l i)).hchi
  simp only [MonoidHom.comp_apply] at h
  simp only [qzE, Formalism.GaloisCohomology.qzTw, Formalism.GaloisCohomology.scalRep_apply, MonoidHom.zpow_apply, cycE, h]
end Rec
section Coc2
variable {R G M : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M] (ρ : Representation R G M)
end Coc2
section Desc
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (e : ℕ)
theorem coc_coset (c : coZ1s (qzE i e))
    (hN : ∀ n ∈ NS D.nd.Om (SS i), (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) n = 0) (a b : GE D.nd)
    (h : toGS D.nd.Om (SS i) a = toGS D.nd.Om (SS i) b) :
    (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) a = (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) b := by
  have hab : a⁻¹ * b ∈ NS D.nd.Om (SS i) := QuotientGroup.eq.1 h
  calc (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) a
      = (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) a + qzE i e a ((c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) (a⁻¹ * b)) := by
        rw [hN _ hab, map_zero, add_zero]
    _ = (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) (a * (a⁻¹ * b)) := (c.2 _ _).symm
    _ = (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) b := by rw [mul_inv_cancel_left]
theorem toGS_out (x : GS D.nd.Om (SS i)) : toGS D.nd.Om (SS i) x.out = x := QuotientGroup.out_eq' x
def descFun (c : coZ1s (qzE i e)) : GS D.nd.Om (SS i) → Formalism.GaloisCohomology.QZ (D.nd.l i) :=
  fun x => (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) x.out
theorem descFun_toGS (c : coZ1s (qzE i e))
    (hN : ∀ n ∈ NS D.nd.Om (SS i), (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) n = 0) (g : GE D.nd) :
    descFun i e c (toGS D.nd.Om (SS i) g) = (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) g :=
  coc_coset i e c hN _ _ (toGS_out i _)
theorem descFun_lc (c : coZ1s (qzE i e))
    (hN : ∀ n ∈ NS D.nd.Om (SS i), (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) n = 0)
    (hc : IsLocallyConstant (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i))) : IsLocallyConstant (descFun i e c) := by
  intro U
  have hU : descFun i e c ⁻¹' U = (toGS D.nd.Om (SS i)) '' ((c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) ⁻¹' U) := by
    ext x
    constructor
    · intro hx
      exact ⟨x.out, hx, toGS_out i x⟩
    · rintro ⟨g, hg, rfl⟩
      show descFun i e c (toGS D.nd.Om (SS i) g) ∈ U
      rw [descFun_toGS i e c hN]
      exact hg
  rw [hU]
  exact QuotientGroup.isOpenMap_coe _ (hc U)
def descendLocallyConstantCocycle (c : coZ1s (qzE i e))
    (hN : ∀ n ∈ NS D.nd.Om (SS i), (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) n = 0)
    (hc : IsLocallyConstant (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i))) :
    Z1 (Formalism.GaloisCohomology.qzTw (D.nd.ldat (D.nd.l i)) (e : ℤ)) :=
  ⟨descFun i e c, (descFun_lc i e c hN hc).continuous, fun x y => by
    have hxy : toGS D.nd.Om (SS i) (x.out * y.out) = x * y := by rw [map_mul, toGS_out, toGS_out]
    rw [← hxy, descFun_toGS i e c hN, c.2, qzE_eq, toGS_out]
    rfl⟩
def inflZ : Z1 (Formalism.GaloisCohomology.qzTw (D.nd.ldat (D.nd.l i)) (e : ℤ)) →ₗ[ℤ_[D.nd.l i]] coZ1s (qzE i e) where
  toFun f := ⟨fun g => f.1 (toGS D.nd.Om (SS i) g), fun g h => by
    show f.1 (toGS D.nd.Om (SS i) (g * h)) = f.1 (toGS D.nd.Om (SS i) g) + qzE i e g (f.1 (toGS D.nd.Om (SS i) h))
    rw [map_mul, f.2.2, qzE_eq]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def infl : H1 (Formalism.GaloisCohomology.qzTw (D.nd.ldat (D.nd.l i)) (e : ℤ)) →ₗ[ℤ_[D.nd.l i]] H1z (qzE i e) :=
  Submodule.mapQ _ _ (inflZ i e) (by
    intro f hf
    obtain ⟨m, hm⟩ := (mem_coboundaries1 _ _).1 hf
    refine ⟨m, funext fun g => ?_⟩
    show qzE i e g m - m = f.1 (toGS D.nd.Om (SS i) g)
    rw [qzE_eq]
    exact (hm _).symm)
end Desc
end Formalism.MainNotions.N.K.ShaT
end


