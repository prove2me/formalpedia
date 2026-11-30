-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot35.ExtCPf.coreExt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:35:53.076509+00:00
-- url     : https://prove2.me/submissions/c447c235-ebb3-4095-b11e-6c7c8f71aef9

import Mathlib
import Definitions.hex_ca.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExtensionClauses
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_8e.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExtensionInvariantClause
import Theorems.hex_98.hex_14.Thm_Formalism_MainNotions_UnusedSlot35_ExtCPf_smulO_mem
import Theorems.hex_96.hex_9a.Thm_Formalism_MainNotions_UnusedSlot35_ExtCPf_map_smulO
import Theorems.hex_fb.hex_62.Thm_Formalism_MainNotions_UnusedSlot35_ExtCPf_pull_cocycle
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot35 Formalism.MainNotions.UnusedSlot35.ExtCPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.LiftingTheory
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA] [Algebra O RW]
    {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
namespace Formalism.MainNotions.UnusedSlot35.ExtCPf
theorem _root_.solution (W : LocWach PD LL O v n) (E : EtTie W RA RW inclR φR gR πA)
    (h8 : Formalism.MainNotions.DeltaInvariantLattices.WachMaxJumpBound W) (hH : Formalism.MainNotions.ElementDenominator.coreHerrExt W) : coreExt W := by
  unfold Formalism.MainNotions.LiftingTheory.coreExt
  intro T Tp ι π Mi hi hT hTp hJ c hc hext k hk
  unfold Formalism.MainNotions.LiftingTheory.InImgA at hk
  obtain ⟨e, he, hspan, hφe, hγe, x, hx, hxe⟩ := hk
  unfold Formalism.MainNotions.ElementDenominator.coreHerrExt at hH
  obtain ⟨u, hu⟩ := hH T Tp ι π hT hTp c hc hext e ⟨hspan, hφe, hγe⟩
  have hext' := hext
  unfold Formalism.MainNotions.LiftingTheory.IsExtOf at hext'
  obtain ⟨hses, -⟩ := hext'
  have hinj : Function.Injective (W.map ι) := by
    have hs' := hses
    unfold Formalism.WeaklyAdmissibleFiltrations.IsSESLat at hs'
    obtain ⟨hιinj, -, honto, hex, hsat⟩ := hs'
    unfold Formalism.WeaklyAdmissibleFiltrations.LatHom.Onto at honto
    let ι' : ↥T.L.T →ₗ[O] ↥Tp.L.T := (ι.f.restrictScalars O).restrict ι.T_le
    let π' : ↥Tp.L.T →ₗ[O] ↥W.one.L.T := (π.f.restrictScalars O).restrict π.T_le
    have hπs : Function.Surjective π' := by
      rintro ⟨w, hw⟩
      obtain ⟨x0, hx0, hxw⟩ := honto w hw
      exact ⟨⟨x0, hx0⟩, Subtype.ext hxw⟩
    haveI : Module.Free O ↥W.one.L.T := W.one.L.free
    obtain ⟨s, hs⟩ := Module.projective_lifting_property π' LinearMap.id hπs
    let p0 : ↥Tp.L.T →ₗ[O] ↥Tp.L.T := LinearMap.id - s ∘ₗ π'
    have hrange : ∀ b : ↥Tp.L.T, p0 b ∈ LinearMap.range ι' := by
      intro b
      have h0 : π' (p0 b) = 0 := by
        rw [show p0 b = b - s (π' b) from rfl, map_sub,
          ← LinearMap.comp_apply π' s, hs, LinearMap.id_apply, sub_self]
      obtain ⟨y0, hy0⟩ := (hex _).1 (congrArg Subtype.val h0)
      have hyT : y0 ∈ T.L.T := hsat y0 (by rw [hy0]; exact (p0 b).2)
      exact ⟨⟨y0, hyT⟩, Subtype.ext hy0⟩
    have hι'inj : Function.Injective ι' := by
      intro a b hab
      exact Subtype.ext (hιinj (congrArg Subtype.val hab))
    let e := LinearEquiv.ofInjective ι' hι'inj
    let cr := p0.codRestrict (LinearMap.range ι') hrange
    let r : ↥Tp.L.T →ₗ[O] ↥T.L.T := e.symm.toLinearMap ∘ₗ cr
    have hr : ∀ a, r (ι' a) = a := by
      intro a
      have hπι : π' (ι' a) = 0 := by
        apply Subtype.ext
        show π.f (ι.f (a : T.V)) = 0
        exact (hex _).2 ⟨a, rfl⟩
      have hcr : cr (ι' a) = e a := by
        apply Subtype.ext
        simp only [cr, p0, LinearMap.codRestrict_apply, LinearMap.sub_apply, LinearMap.id_apply,
          LinearMap.comp_apply, hπι, map_zero, sub_zero, e, LinearEquiv.ofInjective_apply]
      change e.symm (cr (ι' a)) = a
      rw [hcr, e.symm_apply_apply]
    have hL : Function.LeftInverse (LinearMap.lTensor RW r) (LinearMap.lTensor RW ι') := by
      intro t0
      have h3 : r ∘ₗ ι' = LinearMap.id := LinearMap.ext hr
      have h4 := congrArg (fun f => f t0) (congrArg (LinearMap.lTensor RW) h3)
      simpa only [LinearMap.lTensor_comp, LinearMap.comp_apply, LinearMap.lTensor_id,
        LinearMap.id_apply] using h4
    intro x1 x2 h12
    apply E.jD_inj T
    apply hL.injective
    have h1 := E.jD_map ι x1
    have h2 := E.jD_map ι x2
    rw [h12] at h1
    exact h1.symm.trans h2
  have hx' : ((u⁻¹ : Oˣ) : O) • x ∈ W.N Tp := smulO_mem W Tp _ hx
  have hx'e : W.map π (((u⁻¹ : Oˣ) : O) • x) = (((u⁻¹ : Oˣ) : O) * ((PD.p : ℕ) : O) ^ k) • e := by
    rw [map_smulO, hxe, smul_smul]
  have hJ' : Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W T Mi hi := fun τ i hτ => hJ i τ hτ
  unfold Formalism.MainNotions.DeltaInvariantLattices.WachMaxJumpBound at h8
  have h8' := h8 T Mi hi hT hJ'
  unfold Formalism.MainNotions.DeltaInvariantLattices.p8 at h8'
  obtain ⟨⟨y, hy, hy'⟩, ⟨z, hz, hz'⟩⟩ := h8' Tp ι π hses hTp e he hφe hγe _ hx' _ hx'e
  have hcoc : (y, z) ∈ W.divisibleCocycles T := by
    have h0 := pull_cocycle W ι hinj W.gam _ y z hy' hz'
    simp only [LocWach.divisibleCocycles, herrCocycles, LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.sub_apply,
      LinearMap.neg_apply, LinearMap.id_apply]
    rw [← sub_eq_add_neg]
    exact h0
  refine ⟨y, z, hcoc, ?_, ?_, ?_⟩
  · have hy2 : W.Q ^ Formalism.MainNotions.DeltaInvariantLattices.mx Mi • y ∈ W.N T := hy
    have hn : n ≠ 0 := by
      haveI := PD.finK₀
      rw [W.n_eq]
      exact Module.finrank_pos.ne'
    haveI : NeZero n := ⟨hn⟩
    have hle : Formalism.MainNotions.DeltaInvariantLattices.mx Mi ≤ Mmax n Mi := by
      unfold Formalism.MainNotions.DeltaInvariantLattices.mx Mmax
      apply ciSup_le
      intro i
      calc Mi i = Mi ((i.val : ℕ) : ZMod n) := by rw [ZMod.natCast_zmod_val]
        _ ≤ _ := Finset.le_sup (f := fun k : ℕ => Mi (k : ZMod n)) (Finset.mem_range.2 (ZMod.val_lt i))
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul]
    exact (W.N T).smul_mem _ hy2
  · obtain ⟨z', hz'N, hzz⟩ := hz
    exact ⟨z', hz'N, hzz.symm⟩
  · rw [hu _ _ hx'e y z hcoc hy' hz', ← mul_assoc, Units.mul_inv, one_mul]
end Formalism.MainNotions.UnusedSlot35.ExtCPf
