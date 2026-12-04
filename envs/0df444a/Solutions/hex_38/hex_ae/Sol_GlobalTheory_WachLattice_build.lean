-- Prove2me | solution 1 for GlobalTheory.WachLattice.build
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:58:05.889279+00:00
-- url     : https://prove2.me/submissions/f7911cc1-4c39-4835-90d9-4aea301f6992

import Mathlib
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_91.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInterStatement
import Definitions.hex_7e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWittTiltLatticeTensorCancelStatement
import Definitions.hex_c3.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittTwistInvariantBasisChangeStatement
import Definitions.hex_f3.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachPrismOverIntegersStatement
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_2e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalValueLocalPrismAinfWittTensorStatement
import Definitions.hex_26.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdicCoordinatesOfBasisModPStatement
import Definitions.hex_4c.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBaseChangeLatticeOfBasisAfterExtensionStatement
import Definitions.hex_33.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsUnitMatrixOfPowSmulSpanInvertStatement
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProjectiveOfFreeLatticeOverFiniteFreeRingStatement
import Definitions.hex_5e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitOfOneTmul
import Theorems.hex_67.hex_fb.Thm_GlobalTheory_WachLattice_jD_smulA
import Theorems.hex_80.hex_fb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_exists_congr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_4f.hex_4e.Thm_GlobalTheory_ExpImage_Lifts_unique
import Theorems.hex_7f.hex_fc.Thm_GlobalTheory_Fon_EE_inj
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_77.hex_a2.Thm_GlobalTheory_T_isBaseChange_lattice_of_basis_after_extension
import Theorems.hex_32.hex_3a.Thm_GlobalTheory_T_projective_of_free_lattice_over_finite_free_ring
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
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Prism
open GlobalTheory GlobalTheory.WachLattice
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : WGam PD LL O v n s} {R : WSer Γ}
    {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    {I : WIo R RA RW inclR φR gR πA}
set_option maxHeartbeats 1000000
namespace GlobalTheory.WachLattice
theorem _root_.solution (E : WEt I) [Nontrivial R.EE] {Zl S W : Type} [CommRing Zl] [CommRing S] [CommRing W]
    (a : S →+* LetA O n) (z : PowerSeries Zl →+* S) (c : W →+* RW) (ψ : S →+* W) (π Q : S)
    (hψ : ∀ s, I.ioE (algebraMap _ R.EE (a s)) = c (ψ s)) (ha : Function.Injective a)
    (hinj : Function.Injective I.ioE) (hunit : ∀ x : R.EE, IsUnit (I.ioE x) → IsUnit x)
    (hπ : a π = letπ) (hQ : a Q = R.Q)
    (hz : ∃ (d : ℕ) (w : Fin d → S), ∀ y : S, ∃! c : Fin d → PowerSeries Zl, y = ∑ i, z (c i) * w i)
    (d : ℕ) (o : Fin d → O) (hA : ∀ α : LetA O n, ∃ s : Fin d → S, α = ∑ j, o j • a (s j))
    (hE : ∀ e : R.EE, ∃ e' : Fin d → R.EE, (∀ j, I.ioE (e' j) ∈ Set.range c) ∧ e = ∑ j, o j • e' j)
    (L : ∀ T : LocLat G Qp LL O, Set (TW RW T))
    (hB : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∃ (q : ℕ) (x : Fin q → E.DD T),
      q = d * Module.finrank O ↥T.L.T ∧ (∀ y, ∃! w : Fin q → W, y = ∑ i, c (w i) • E.jD T (x i)) ∧
      ∀ y, y ∈ L T ↔ ∃ s : Fin q → S, y = ∑ i, c (ψ (s i)) • E.jD T (x i))
    (hφ : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ y ∈ L T, ∃ k : ℕ, c (ψ Q) ^ k • TWmap φR T y ∈ L T)
    (hφi : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ y ∈ L T, ∃ (k q : ℕ) (s : Fin q → S) (u : Fin q → TW RW T),
      (∀ i, u i ∈ L T) ∧ c (ψ Q) ^ k • y = ∑ i, c (ψ (s i)) • TWmap φR T (u i))
    (hΓ : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ (g : G), ∀ y ∈ L T, ∃ u ∈ L T,
      TWact (gR g) T g y - y = c (ψ π) • u)
    (hmap : ∀ (T T' : LocLat G Qp LL O) (f : LatHom T.L T'.L), IsCrys PD T.ρ → IsCrys PD T'.ρ → ∀ y ∈ L T,
      TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) ((f.f.restrictScalars O).restrict f.T_le) y ∈ L T')
    (hone : IsCrys PD Γ.one.ρ) (e₀ : ↥Γ.one.L.T) (he₀ : Submodule.span O {e₀} = ⊤)
    (hLone : ∀ y, y ∈ L Γ.one ↔ ∃ α : LetA O n, y = I.ioE (algebraMap _ R.EE α) • ((1 : RW) ⊗ₜ[O] e₀)) :
    Nonempty (WN E (a.comp z)) := by
  classical
  have hj : ∀ T (t : S) (x : E.DD T), E.jD T (a t • x) = c (ψ t) • E.jD T x := fun T t x => by
    rw [jD_smulA, hψ]
  choose q x hq hbas hL using hB
  have hsum : ∀ T hT (t : Fin (q T hT) → S),
      E.jD T (∑ i, a (t i) • x T hT i) = ∑ i, c (ψ (t i)) • E.jD T (x T hT i) := fun T hT t => by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => hj _ _ _
  have hD : ∀ T hT (y : E.DD T), E.jD T y ∈ L T ↔ ∃ t : Fin (q T hT) → S, y = ∑ i, a (t i) • x T hT i :=
    fun T hT y => by
      rw [hL T hT]
      refine exists_congr fun t => ?_
      rw [← hsum, (E.jD_inj T).eq_iff]
  have hlift : ∀ T, IsCrys PD T.ρ → ∀ y ∈ L T, ∃ y', E.jD T y' = y := fun T hT y hy => by
    obtain ⟨t, rfl⟩ := (hL T hT y).1 hy
    exact ⟨_, hsum T hT t⟩
  have hadd : ∀ T, IsCrys PD T.ρ → ∀ y y' : E.DD T, E.jD T y ∈ L T → E.jD T y' ∈ L T →
      E.jD T (y + y') ∈ L T := fun T hT y y' hy hy' => by
    obtain ⟨t, rfl⟩ := (hD T hT y).1 hy
    obtain ⟨t', rfl⟩ := (hD T hT y').1 hy'
    refine (hD T hT _).2 ⟨t + t', ?_⟩
    simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
  have hzero : ∀ T, IsCrys PD T.ρ → E.jD T 0 ∈ L T := fun T hT => (hD T hT _).2 ⟨0, by simp⟩
  have hS : ∀ T, IsCrys PD T.ρ → ∀ (t : S) (y : E.DD T), E.jD T y ∈ L T → E.jD T (a t • y) ∈ L T :=
    fun T hT t y hy => by
    obtain ⟨t', rfl⟩ := (hD T hT y).1 hy
    refine (hD T hT _).2 ⟨fun i => t * t' i, ?_⟩
    simp only [map_mul, mul_smul, Finset.smul_sum]
  have hO : ∀ T, IsCrys PD T.ρ → ∀ (t : O) (y : E.DD T), E.jD T y ∈ L T → E.jD T (t • y) ∈ L T :=
    fun T hT t y hy => by
    rw [← E.map_latSmul, E.jD_map]
    exact hmap T T _ hT hT _ hy
  let N₀ : ∀ T, IsCrys PD T.ρ → Submodule (LetA O n) (E.DD T) := fun T hT =>
    { carrier := {y | E.jD T y ∈ L T}
      add_mem' := fun hy hy' => hadd T hT _ _ hy hy'
      zero_mem' := hzero T hT
      smul_mem' := fun α y hy => by
        obtain ⟨t, rfl⟩ := hA α
        rw [Finset.sum_smul]
        refine Finset.sum_induction _ (fun y => E.jD T y ∈ L T) (hadd T hT) (hzero T hT) fun j _ => ?_
        rw [smul_assoc]
        exact hO T hT _ _ (hS T hT _ _ hy) }
  let N : ∀ T, Submodule (LetA O n) (E.DD T) := fun T => if hT : IsCrys PD T.ρ then N₀ T hT else ⊥
  have hN : ∀ T, IsCrys PD T.ρ → ∀ y, y ∈ N T ↔ E.jD T y ∈ L T := fun T hT y => by
    simp only [N, dif_pos hT]; rfl
  have hN0 : ∀ T, ¬ IsCrys PD T.ρ → N T = ⊥ := fun T hT => dif_neg hT
  have hNx : ∀ T hT (y : E.DD T), y ∈ N T ↔ ∃ t : Fin (q T hT) → S, y = ∑ i, a (t i) • x T hT i :=
    fun T hT y => (hN T hT y).trans (hD T hT y)
  have hQk : ∀ T (k : ℕ) (y : E.DD T), E.jD T (R.Q ^ k • y) = c (ψ Q) ^ k • E.jD T y := fun T k y => by
    rw [← hQ, ← map_pow, hj, map_pow, map_pow]
  have hNπ : ∀ T (g : Γ.Gam), ∀ y ∈ N T, ∃ y' ∈ N T, E.γD T g y - y = (letπ : LetA O n) • y' := by
    intro T g y hy
    by_cases hT : IsCrys PD T.ρ
    · obtain ⟨g, rfl⟩ := Γ.resΓ_onto g
      obtain ⟨u, hu, h⟩ := hΓ T hT g _ ((hN T hT y).1 hy)
      obtain ⟨y', rfl⟩ := hlift T hT u hu
      refine ⟨y', (hN T hT _).2 hu, E.jD_inj T ?_⟩
      rw [map_sub, E.jD_act, h, ← hπ, hj]
    · rw [hN0 T hT] at hy ⊢
      rw [Submodule.mem_bot] at hy
      exact ⟨0, Submodule.zero_mem _, by simp [hy]⟩
  refine ⟨{ N := N, N_base := ?_, N_φ := ?_, N_φinv := ?_, N_fg := ?_, N_Γ := ?_, N_π := hNπ, map_N := ?_,
            one_e := ?_, N_proj := ?_, N_junk := hN0 }⟩
  · intro T hT
    have hfree := (E.DD_free T).1
    have hfin : Module.Finite R.EE (E.DD T) := by
      rcases Nat.eq_zero_or_pos (Module.finrank R.EE (E.DD T)) with h0 | h0
      · have hq0 : q T hT = 0 := by rw [hq, ← (E.DD_free T).2, h0, mul_zero]
        have : Subsingleton (E.DD T) := ⟨fun y y' => E.jD_inj T (by
          obtain ⟨w, hw, -⟩ := hbas T hT (E.jD T y)
          obtain ⟨w', hw', -⟩ := hbas T hT (E.jD T y')
          have : IsEmpty (Fin (q T hT)) := by rw [hq0]; infer_instance
          rw [hw, hw', Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty])⟩
        infer_instance
      · exact Module.finite_of_finrank_pos h0
    exact GlobalTheory.T.isBaseChange_lattice_of_basis_after_extension S (LetA O n) R.EE O W RW (E.DD T) (TW RW T) a I.ioE c (E.jD T).toAddMonoidHom hinj hunit
      (E.jD_smul T) (fun t => ⟨_, (hψ t).symm⟩) d _ o hE ⟨Module.finBasis R.EE (E.DD T)⟩ _ (x T hT)
      (by rw [hq, (E.DD_free T).2]) (hbas T hT) _ (hNx T hT)
  · intro T y hy
    by_cases hT : IsCrys PD T.ρ
    · obtain ⟨k, hk⟩ := hφ T hT _ ((hN T hT y).1 hy)
      refine ⟨k, (hN T hT _).2 ?_⟩
      rw [← E.jD_φ, ← hQk] at hk
      exact hk
    · rw [hN0 T hT] at hy ⊢
      rw [Submodule.mem_bot] at hy
      exact ⟨0, by simp [hy]⟩
  · intro T y hy
    by_cases hT : IsCrys PD T.ρ
    · obtain ⟨k, m, t, u, hu, hk⟩ := hφi T hT _ ((hN T hT y).1 hy)
      choose u' hu' using fun i => hlift T hT _ (hu i)
      have e : R.Q ^ k • y = ∑ i, a (t i) • E.φD T (u' i) := E.jD_inj T (by
        rw [hQk, hk, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hj, E.jD_φ, hu'])
      refine ⟨k, ?_⟩
      change R.Q ^ k • y ∈ _
      rw [e]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨u' i, (hN T hT _).2 (by rw [hu']; exact hu i), rfl⟩)
    · rw [hN0 T hT, Submodule.mem_bot] at hy
      exact ⟨0, by simp [hy]⟩
  · intro T
    by_cases hT : IsCrys PD T.ρ
    · have e : N T = Submodule.span (LetA O n) (Set.range (x T hT)) := by
        refine le_antisymm (fun y hy => ?_) (Submodule.span_le.2 ?_)
        · obtain ⟨t, rfl⟩ := (hNx T hT y).1 hy
          exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        · rintro _ ⟨i, rfl⟩
          refine (hNx T hT _).2 ⟨Pi.single i 1, ?_⟩
          rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
          simp
      rw [e]
      exact Submodule.fg_span (Set.finite_range _)
    · rw [hN0 T hT]; exact Submodule.fg_bot
  · intro T g y hy
    obtain ⟨y', hy', h⟩ := hNπ T g y hy
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    exact (N T).add_mem ((N T).smul_mem _ hy') hy
  · intro T T' f hT hT' y hy
    rw [hN T' hT', E.jD_map]
    exact hmap T T' f hT hT' _ ((hN T hT y).1 hy)
  · obtain ⟨e, he⟩ := hlift _ hone _ ((hLone ((1 : RW) ⊗ₜ[O] e₀)).2 ⟨1, by simp⟩)
    refine ⟨e, e₀, he₀, he, Submodule.ext fun y => ?_⟩
    rw [hN _ hone, hLone, Submodule.mem_span_singleton]
    refine exists_congr fun α => ?_
    rw [← he, ← jD_smulA, (E.jD_inj _).eq_iff, eq_comm]
  · intro T
    by_cases hT : IsCrys PD T.ρ
    · refine GlobalTheory.T.projective_of_free_lattice_over_finite_free_ring _ S _ _ z a (N T) _ (x T hT) (hNx T hT) (fun t ht => ?_) hz
      have h1 := congrArg (E.jD T) ht
      rw [hsum, map_zero] at h1
      have h2 := (hbas T hT 0).unique (y₁ := fun i => ψ (t i)) (y₂ := 0) h1.symm (by simp)
      funext i
      apply ha
      apply R.EE_inj
      apply hinj
      rw [hψ, congrFun h2 i]
      simp
    · let _ := Module.compHom ↥(N T) (a.comp z)
      have : Subsingleton ↥(N T) := by rw [hN0 T hT]; infer_instance
      infer_instance
end GlobalTheory.WachLattice
