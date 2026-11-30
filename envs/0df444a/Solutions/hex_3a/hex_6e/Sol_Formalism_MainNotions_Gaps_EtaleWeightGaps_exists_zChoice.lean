-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.exists_zChoice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:01:11.87664+00:00
-- url     : https://prove2.me/submissions/b9c75682-b052-414f-9803-21b01be1eb64

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
import Definitions.hex_c9.hex_d8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WedgeDetNz
import Definitions.hex_57.hex_0e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsGlobalFamilyZeroChoice
import Theorems.hex_16.hex_fc.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_exists_max_indep
import Theorems.hex_76.hex_df.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_jF_injective
import Theorems.hex_97.hex_f3.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_emb_smul_jF
import Theorems.hex_2c.hex_80.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_psi_eq_sum_coord
import Theorems.hex_47.hex_3f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_exists_zc
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_4d.hex_54.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_psi_zPoly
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
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (X : PJ D B P j) (ka wL wF : WeightFamilies.Wt D j) (T : ℕ)
    (hwt : SizeBoundsAlt.wtIter wadd wL (X.wF0 wL wF) (a0 D j T) = ka) {N : ℕ} (w : Fin N → B.Cusp j wL)
    (Sh : Finset (B.Cusp j (X.wF0 wL wF))) :
    ∃ (rz : ℕ) (alz : Fin rz → Fin (WeightFamilies.dimY D j) → ℕ) (th0 : Fin rz → B.Cusp j (X.wF0 wL wF))
      (zc : Fin rz → ((Fin (WeightFamilies.dimY D j + 1) × Fin N) →₀ ℕ) →₀ B.Cusp j ka),
      (∀ k, ∑ i, alz k i = a0 D j T) ∧ (∀ k, th0 k ∈ Sh) ∧
      (∀ k β, X.inc ka (zc k β) = (SizeBoundsAlt.zPoly X w (alz k) (th0 k)).coeff β) ∧
      (∃ φ : Fin rz → B.Cusp j ka →ₗ[B.KO] B.KO, SizeBoundsAlt.detPoly φ zc ≠ 0) ∧
      ∀ la : HeightOneSpectrum (𝓞 B.KO),
        Submodule.span (Kp X la N)
            {v | ∃ (al : Fin (WeightFamilies.dimY D j) → ℕ) (θ : B.Cusp j (X.wF0 wL wF)), ∑ i, al i = a0 D j T ∧
              θ ∈ Submodule.span B.KO (Sh : Set (B.Cusp j (X.wF0 wL wF))) ∧
              v = secPow X la w al * emb X la N (X.inc _ θ)} ≤
          Submodule.span (Kp X la N)
            (Set.range fun k => secPow X la w (alz k) * emb X la N (X.inc _ (th0 k))) := by
  classical
  let I : Type := ↥(Finset.piAntidiag (Finset.univ : Finset (Fin (WeightFamilies.dimY D j))) (a0 D j T)) × ↥Sh
  have hI : ∀ i : I, ∑ m, i.1.1 m = a0 D j T := fun i => (Finset.mem_piAntidiag.mp i.1.2).1
  have hex : ∀ i : I, ∃ z : ((Fin (WeightFamilies.dimY D j + 1) × Fin N) →₀ ℕ) →₀ B.Cusp j ka,
      ∀ β, X.inc ka (z β) = (SizeBoundsAlt.zPoly X w i.1.1 i.2.1).coeff β := by
    intro i
    have := exists_zc X w i.1.1 i.2.1
    rw [hI i, hwt] at this
    exact this
  choose zI hzI using hex
  let b : Basis (Fin (finrank B.KO (B.Cusp j ka))) B.KO (B.Cusp j ka) := Module.finBasis B.KO (B.Cusp j ka)
  let A : Type := MvPolynomial (Idx D j N) B.KO
  obtain ⟨ρ, e, J, hdet, hsp⟩ := exists_max_indep (A := A) (F := FractionRing A) (I := I)
    (fun i l => SizeBoundsAlt.polyOf (b.coord l) (zI i))
  refine ⟨ρ, fun k => (e k).1.1, fun k => (e k).2.1, fun k => zI (e k), fun k => hI (e k), fun k => (e k).2.2,
    fun k β => hzI (e k) β, ⟨fun i => b.coord (J i), hdet⟩, fun la => ?_⟩
  let g : FractionRing A →+* Kp X la N := IsFractionRing.lift (jF_injective X la N)
  have hg : ∀ q : A, g (algebraMap A (FractionRing A) q) = jF X la N q :=
    fun q => IsFractionRing.lift_algebraMap (jF_injective X la N) q
  have hval : ∀ i : I, secPow X la w i.1.1 * emb X la N (X.inc _ i.2.1) =
      ∑ l, jF X la N (SizeBoundsAlt.polyOf (b.coord l) (zI i)) • emb X la N (X.inc ka (b l)) := fun i => by
    rw [← psi_zPoly, psi_eq_sum_coord X la N ka b _ (zI i) (hzI i)]
  rw [Submodule.span_le]
  rintro _ ⟨al, θ, hal, hθ, rfl⟩
  induction hθ using Submodule.span_induction with
  | mem θ hθ =>
    let i0 : I := (⟨al, Finset.mem_piAntidiag.mpr ⟨hal, fun _ _ => Finset.mem_univ _⟩⟩, ⟨θ, hθ⟩)
    obtain ⟨a, ha⟩ := hsp i0
    have hsum : secPow X la w al * emb X la N (X.inc _ θ) =
        ∑ k, g (a k) • (secPow X la w (e k).1.1 * emb X la N (X.inc _ (e k).2.1)) := by
      rw [hval i0]
      simp only [hval (e _), Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hg, ha l, map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, hg, smul_smul]
    show secPow X la w al * emb X la N (X.inc _ θ) ∈ _
    rw [hsum]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  | zero => simp only [map_zero, mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => simp only [map_add, mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    simp only [map_smul, emb_smul_jF, mul_smul_comm]
    exact Submodule.smul_mem _ _ hx
end Formalism.MainNotions.Gaps.EtaleWeightGaps
