-- Prove2me | solution 1 for PIW.MassDataColumns.hImU_of_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:23:06.121725+00:00
-- url     : https://prove2.me/submissions/34f4caa1-d5ee-47a6-b624-a19f896df900

import Definitions.hex_f7.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HBlock
import Definitions.hex_64.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxDone
import Definitions.hex_14.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicReductionImage
import Definitions.hex_11.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_GlRedEqOneIff
import Definitions.hex_8f.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SplitTransport
import Definitions.hex_9d.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxCountStepOfModels
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b4.hex_ee.Thm_MassDataIdxRed_glRed_surjective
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


section
noncomputable section
namespace PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3
open scoped Matrix
variable {D : D7}
private theorem hEmbGL_inj {A : Type} [CommRing A] (r k : ℕ) {B B' : GL (Fin k) A}
    (h : hEmbGL (A := A) r k B = hEmbGL (A := A) r k B') : B = B' := by
  ext i j
  have := congrArg (fun g : GL (Idx r k) A => (g : Matrix (Idx r k) (Idx r k) A)
    (Sum.inr (Sum.inl (Sum.inl i))) (Sum.inr (Sum.inl (Sum.inl j)))) h
  change hEmb r (B : Matrix (Fin k) (Fin k) A) _ _ = hEmb r (B' : Matrix (Fin k) (Fin k) A) _ _ at this
  simpa [hEmb, midEmb] using this
private theorem glRed_eq_one_iff_sub_one_mem_ker {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
    (π : R →+* S) (g : GL ι R) :
    MassDataIdxRed.glRed π g = 1 ↔ ∀ i j, ((g : Matrix ι ι R) - 1) i j ∈ RingHom.ker π := by
  rw [Units.ext_iff, ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  change π ((g : Matrix ι ι R) i j) = (1 : Matrix ι ι S) i j ↔ _
  rw [RingHom.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero]
  simp only [Matrix.one_apply]
  split_ifs <;> simp
private theorem glRed_hEmbGL {R S : Type} [CommRing R] [CommRing S] (π : R →+* S) (r k : ℕ)
    (B : GL (Fin k) R) :
    MassDataIdxRed.glRed π (hEmbGL (A := R) r k B) = hEmbGL (A := S) r k (MassDataIdxRed.glRed π B) := by
  apply Units.ext
  change (hEmb r (B : Matrix (Fin k) (Fin k) R)).map π = hEmb r ((B : Matrix (Fin k) (Fin k) R).map π)
  simp [hEmb, midEmb, Matrix.fromBlocks_map, Matrix.map_one, Matrix.map_zero]
end PIW.MassDataColumns
end
end

set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3
open scoped Matrix
variable {D : D7}
set_option maxHeartbeats 800000
namespace PIW.MassDataColumns
theorem _root_.solution (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (hL : X.LevelSubgroupNormalized)
    (u : D.what₂.Word) (p : TypX X) (h : HModelU X hb u p) : HImU X hb u p := by
  obtain ⟨ψ, c, π, d, hψ, hker, hH, hπ, hπker, hK2⟩ := h
  intro ρ hρ hρker
  have hconj : ∀ {G : Type} [Group G] (a b : G), a⁻¹ * b * a = 1 ↔ b = 1 := by
    intro G _ a b
    constructor
    · intro h'
      calc b = a * (a⁻¹ * b * a) * a⁻¹ := by group
        _ = 1 := by rw [h']; group
    · intro h'
      rw [h']; group
  have hmem : ∀ x : KvH X u p.1, ∃ B, hEmbGL (A := MassDataIdxSteps.Op X p) D.R.rS D.R.k B =
      c⁻¹ * ψ (inclH X u p x) * c :=
    fun x => MonoidHom.mem_range.1 ((hH (inclH X u p x)).1 (x.1).2)
  choose B hB using hmem
  obtain ⟨β, hβ⟩ : ∃ β : KvH X u p.1 →* GL (Fin D.R.k) (MassDataIdxSteps.Op X p),
      ∀ x, hEmbGL (A := MassDataIdxSteps.Op X p) D.R.rS D.R.k (β x) = c⁻¹ * ψ (inclH X u p x) * c :=
    ⟨MonoidHom.mk' B (fun x y => hEmbGL_inj D.R.rS D.R.k (by
      simp only [map_mul, hB]
      group)), hB⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : KvH X u p.1 →* GL (Fin D.R.k) (ZMod (gOf p)),
      ∀ x, σ x = MassDataIdxRed.glRed π (β x) := ⟨(MassDataIdxRed.glRed π).comp β, fun _ => rfl⟩
  have hS : ∀ x, x ∈ (unitaryLevelLocalComponent X hb u p.1).subgroupOf (KvH X u p.1) ↔
      d⁻¹ * σ x * d ∈ Formalism.DoubleCosetMeasures.upUniG (ZMod (gOf p)) D.R.k := by
    intro x
    rw [hσ]
    exact hK2 x (β x) (hβ x).symm
  have e2 : ∀ z : GL (Fin D.R.k) (ZMod (gOf p)),
      hEmbGL (A := ZMod (gOf p)) D.R.rS D.R.k z = 1 ↔ z = 1 := fun z =>
    ⟨fun h' => hEmbGL_inj D.R.rS D.R.k (h'.trans (map_one _).symm), fun h' => by rw [h', map_one]⟩
  have hσker : ∀ x, σ x = 1 ↔ x ∈ KgH X u p := by
    intro x
    have e1 : MassDataIdxRed.glRed π (ψ (inclH X u p x)) = 1 ↔ x ∈ KgH X u p := by
      rw [glRed_eq_one_iff_sub_one_mem_ker, hπker]
      exact hker (inclH X u p x)
    rw [← e1, hσ]
    exact (e2 _).symm.trans (by
      rw [← glRed_hEmbGL, hβ x, map_mul, map_mul, map_inv, hconj])
  have hgl : Function.Surjective (MassDataIdxRed.glRed (ι := Fin D.R.k) π) := by
    by_cases hs : Subsingleton (ZMod (gOf p))
    · intro z
      exact ⟨1, Units.ext (Matrix.ext fun i j => @Subsingleton.elim _ hs _ _)⟩
    · refine MassDataIdxRed.glRed_surjective π hπ ?_
      intro r hr
      by_contra hnu
      apply hs
      obtain ⟨s, hs'⟩ := hr.exists_right_inv
      obtain ⟨t, rfl⟩ := hπ s
      have hm : r * t ∈ nonunits (MassDataIdxSteps.Op X p) :=
        mem_nonunits_iff.2 fun h' => hnu (isUnit_of_mul_isUnit_left h')
      have hu := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hm
      have h0 : π (1 - r * t) = 0 := by rw [map_sub, map_one, map_mul, hs', sub_self]
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      have h1 := congrArg π hw
      rw [map_mul, h0, zero_mul, map_one] at h1
      exact subsingleton_of_zero_eq_one h1
  have hβs : Function.Surjective β := by
    intro Bz
    obtain ⟨y, hy⟩ := hψ (c * hEmbGL (A := MassDataIdxSteps.Op X p) D.R.rS D.R.k Bz * c⁻¹)
    have hyH : (y : HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J) ∈
        Hsub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X u) :=
      (hH y).2 (MonoidHom.mem_range.2 ⟨Bz, by rw [hy]; group⟩)
    refine ⟨⟨⟨(y : HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J), hyH⟩, y.2⟩, ?_⟩
    apply hEmbGL_inj D.R.rS D.R.k
    rw [hβ]
    show c⁻¹ * ψ y * c = hEmbGL (A := MassDataIdxSteps.Op X p) D.R.rS D.R.k Bz
    rw [hy]
    group
  have hσs : Function.Surjective σ := by
    intro z
    obtain ⟨Bz, rfl⟩ := hgl z
    obtain ⟨x, rfl⟩ := hβs Bz
    exact ⟨x, hσ x⟩
  have hkerEq : σ.ker = ρ.ker := by
    ext x
    exact MonoidHom.mem_ker.trans ((hσker x).trans ((hρker x).symm.trans MonoidHom.mem_ker.symm))
  let eσ := QuotientGroup.quotientKerEquivOfSurjective σ hσs
  let eρ := QuotientGroup.quotientKerEquivOfSurjective ρ hρ
  obtain ⟨α, hα⟩ : ∃ α : GL (Fin D.R.k) (ZMod (gOf p)) ≃* GL (Fin D.R.k) (ZMod (gOf p)),
      ∀ x, α (σ x) = ρ x := by
    refine ⟨(eσ.symm.trans (QuotientGroup.quotientMulEquivOfEq hkerEq)).trans eρ, fun x => ?_⟩
    have h1 : eσ.symm (σ x) = (x : ↥(KvH X u p.1) ⧸ σ.ker) := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, h1]
    rfl
  have hmap : ((unitaryLevelLocalComponent X hb u p.1).subgroupOf (KvH X u p.1)).map ρ =
      ((Formalism.DoubleCosetMeasures.upUniG (ZMod (gOf p)) D.R.k).map (MulAut.conj d).toMonoidHom).map α.toMonoidHom := by
    ext z
    simp only [Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨σ x, ⟨d⁻¹ * σ x * d, (hS x).1 hx, ?_⟩, hα x⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨x, hx⟩ := hσs ((MulAut.conj d).toMonoidHom v)
      refine ⟨x, (hS x).2 ?_, ?_⟩
      · rw [hx]
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        have hdv : d⁻¹ * (d * v * d⁻¹) * d = v := by group
        rw [hdv]
        exact hv
      · rw [← hα x, hx]
        rfl
  rw [hmap, Subgroup.card_map_of_injective (show Function.Injective α.toMonoidHom from α.injective),
    Subgroup.card_map_of_injective (show Function.Injective (MulAut.conj d).toMonoidHom from
      (MulAut.conj d).injective)]
  rfl
end PIW.MassDataColumns
