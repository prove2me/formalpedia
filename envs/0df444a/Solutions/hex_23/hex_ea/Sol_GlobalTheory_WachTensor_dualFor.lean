-- Prove2me | solution 1 for GlobalTheory.WachTensor.dualFor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:31:23.216182+00:00
-- url     : https://prove2.me/submissions/967fe55b-f0ac-497c-8303-1c7e3b843834

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_13.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_UnitDualParts
import Definitions.hex_02.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GammaStableInverse
import Definitions.hex_c0.hex_41.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_WachLettersFree
import Definitions.hex_e9.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CrystallineSubrepresentation
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_35.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IoEquivariant
import Definitions.hex_6b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisDD
import Definitions.hex_35.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisMul
import Definitions.hex_e4.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveIffGram
import Theorems.hex_1b.hex_f3.Thm_GlobalTheory_WachTensor_isCrys_dual
import Theorems.hex_b4.hex_18.Thm_GlobalTheory_WachTensor_exists_intPair
import Theorems.hex_d3.hex_08.Thm_GlobalTheory_WachTensor_exists_pair
import Theorems.hex_93.hex_c5.Thm_GlobalTheory_WachTensor_pair_perfect
import Theorems.hex_49.hex_21.Thm_GlobalTheory_WachTensor_isUnit_or_smul_pi
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_ed.Thm_GlobalTheory_EtaleExact_ioE_injective
import Theorems.hex_ef.hex_1e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GammaStableInverse_invSub_le
import Theorems.hex_81.hex_57.Thm_GlobalTheory_WachTensor_exists_bases
import Theorems.hex_87.hex_46.Thm_GlobalTheory_WachTensor_exists_frob_inv
import Theorems.hex_d8.hex_f4.Thm_GlobalTheory_WachTensor_map_pairL
import Theorems.hex_4d.hex_c1.Thm_P2M_GlobalTheory_WachTensor__A_sub_97cc43d0c5c9
import Theorems.hex_03.hex_2d.Thm_P2M_GlobalTheory_WachTensor_ioE__E_83de48f5e60b
import Theorems.hex_87.hex_dd.Thm_P2M_GlobalTheory_WachTensor_ioE__E_f041a5d009b8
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open GlobalTheory GlobalTheory.WachTensor
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.UnitDualParts GlobalTheory.EtaleExact
open GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation (QuotCrys TensorCrys DualCrys)
open GlobalTheory.IndefiniteRowSideFullHecke.GammaStableInverse GlobalTheory.IndefiniteRowSideFullHecke.WachLettersFreeness
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    (E : EtTie W RA RW inclR φR gR πA)
namespace GlobalTheory.WachTensor
theorem _root_.solution [IsFractionRing O LL]
    (hm : ∀ m : Ideal W.EE, m.IsMaximal → m.map E.ioE.toRingHom ≠ ⊤)
    (hφ : Function.Surjective φR) (hd : Descends E) (hq : QuotCrys PD LL) (hdu : DualCrys PD LL)
    (hU : WachUniqueAt W) (hF : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → FreeLetters W T) :
    DualFor E := by
  classical
  intro T T' hT Pr hPr
  have hO := IsFractionRing.injective O LL
  obtain ⟨β, hβ, hβb⟩ := exists_intPair hPr
  have hβg : ∀ g x y, β (T.actT g x) (T'.actT g y) = β x y := fun g x y => hO (by
    rw [← hβ, ← hβ]; exact hPr.1 g x y)
  obtain ⟨b, hb⟩ := exists_pair E hm hφ hd β hβg
  obtain ⟨hb1, hb2⟩ := pair_perfect E hm β hβb b hb
  have hφb : ∀ x y, b (W.φD T x) (W.φD T' y) = W.φE (b x y) := fun x y => by
    apply ioE_injective E
    rw [ioE_φE E hO, hb, hb, E.jD_φ, E.jD_φ]
    exact (map_pairL RW β φR LinearMap.id LinearMap.id (fun _ _ => rfl) _ _).symm
  have hγb : ∀ (g : W.Gam) x y, b (W.γD T g x) (W.γD T' g y) = W.γE g (b x y) := fun g x y => by
    obtain ⟨g, rfl⟩ := W.resΓ_onto g
    apply ioE_injective E
    rw [ioE_γE E hO, hb, hb, E.jD_act, E.jD_act]
    exact (map_pairL RW β (gR g) (T.actT g) (T'.actT g) (hβg g) _ _).symm
  obtain ⟨⟨b₀, hb₀⟩, -⟩ := hF T hT
  obtain ⟨e, c, hec⟩ := exists_bases hb₀
  obtain ⟨e', hee⟩ : ∃ e' : Module.Basis (Fin (Module.finrank O ↥T.L.T)) W.EE (W.DD T'),
      ∀ x i, b x (e' i) = e.repr x i := by
    refine ⟨e.dualBasis.map (LinearEquiv.ofBijective b.flip hb2).symm, fun x i => ?_⟩
    have : b.flip (e.dualBasis.map (LinearEquiv.ofBijective b.flip hb2).symm i) = e.dualBasis i :=
      (LinearEquiv.ofBijective b.flip hb2).apply_symm_apply _
    rw [← LinearMap.flip_apply b, this, Module.Basis.dualBasis_apply]
  have hA₁ : ∀ (a : LetA O n) x y, b (a • x) y = algebraMap _ W.EE a * b x y := fun a x y => by
    rw [← algebraMap_smul W.EE a x, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hA₂ : ∀ (a : LetA O n) x y, b x (a • y) = algebraMap _ W.EE a * b x y := fun a x y => by
    rw [← algebraMap_smul W.EE a y, map_smul, smul_eq_mul]

  let δ₀ : Module.Dual (LetA O n) ↥(W.N T) →ₗ[LetA O n] W.DD T' := c.dualBasis.constr (LetA O n) e'
  have hδe : ∀ i, δ₀ (c.dualBasis i) = e' i := fun i => Module.Basis.constr_basis _ _ _ _
  have hinj : Function.Injective δ₀ :=
    c.dualBasis.injective_constr_of_linearIndependent
      (e'.linearIndependent.restrict_scalars (by simpa [Algebra.smul_def] using W.EE_inj))
  have hsum : ∀ f, δ₀ f = ∑ i, f (c i) • e' i := fun f => by
    simp [δ₀, Module.Basis.constr_apply_fintype]
  have hci : ∀ i y, e'.repr y i = b (c i) y := fun i y => by
    conv_rhs => rw [← e'.sum_repr y, ← hec]
    simp only [map_sum, map_smul, hee, e.repr_self, Finsupp.single_apply, smul_eq_mul]
    simp
  have hδ : ∀ (x : ↥(W.N T)) f, b x (δ₀ f) = algebraMap _ W.EE (f x) := fun x f => by
    conv_lhs => rw [← c.sum_repr x]
    conv_rhs => rw [← c.sum_repr x]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, LinearMap.sum_apply, hA₁, map_smul,
      smul_eq_mul, map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsum]
    simp [map_sum, hA₂, hee, ← hec, Finsupp.single_apply]
  have hbas : ∀ y, (∀ i, ∃ a : LetA O n, b (c i) y = algebraMap _ W.EE a) →
      y ∈ LinearMap.range δ₀ := by
    intro y hy
    choose a ha using hy
    rw [← e'.sum_repr y]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hci, ha, algebraMap_smul]
    exact Submodule.smul_mem _ _ ⟨_, hδe i⟩
  have hiff : ∀ y, y ∈ LinearMap.range δ₀ ↔
      ∀ x ∈ W.N T, ∃ a : LetA O n, b x y = algebraMap _ W.EE a := fun y =>
    ⟨by rintro ⟨f, rfl⟩ x hx; exact ⟨_, hδ ⟨x, hx⟩ f⟩, fun h => hbas y fun i => h _ (c i).2⟩
  have hγinv : ∀ (g : W.Gam) x, W.γD T g (W.γD T g⁻¹ x) = x := fun g x => by
    rw [← W.γD_mul, mul_inv_cancel, W.γD_one]
  have hγmem : ∀ (g : W.Gam), ∀ z ∈ LinearMap.range δ₀, W.γD T' g z ∈ LinearMap.range δ₀ := by
    intro g z hz
    rw [hiff] at hz ⊢
    intro x hx
    obtain ⟨a, ha⟩ := hz _ (W.N_Γ T g⁻¹ x hx)
    exact ⟨_, by rw [← hγinv g x, hγb, ha, W.γE_ext]⟩
  have hN : LinearMap.range δ₀ = W.N T' := by
    refine hU T' (isCrys_dual hq hdu hT hPr) _ ?_ ?_ ?_ ?_
    · exact ⟨_, c.dualBasis.map (LinearEquiv.ofInjective δ₀ hinj), e', fun p => (hδe p).symm⟩
    · apply Set.Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact hγmem W.gam x hx
      · intro x hx
        refine ⟨W.γD T' W.gam⁻¹ x, hγmem _ x hx, ?_⟩
        change W.γD T' W.gam (W.γD T' W.gam⁻¹ x) = x
        rw [← W.γD_mul, mul_inv_cancel, W.γD_one]
    · intro y hy
      obtain ⟨y', hy'⟩ := isUnit_or_smul_pi W T' (W.γ T' y - y)
      refine ⟨y', (hiff y').2 fun x hx => ?_, hy'⟩
      rw [hiff] at hy
      obtain ⟨x', hx', h1⟩ := W.N_π T W.gam⁻¹ x hx
      obtain ⟨a, ha⟩ := hy _ (W.N_Γ T W.gam⁻¹ x hx)
      obtain ⟨a', ha'⟩ := hy _ hx'
      obtain ⟨d, hd⟩ := γA_sub W W.gam a
      refine ⟨d + a', W.EE_π.mul_left_cancel ?_⟩
      have h2 : b x (W.γ T' y) = algebraMap _ W.EE (W.γA W.gam a) := by
        rw [← hγinv W.gam x, LocWach.γ, hγb, ha, W.γE_ext]; rfl
      have h3 : algebraMap _ W.EE a - b x y =
          algebraMap (LetA O n) W.EE letπ * algebraMap _ W.EE a' := by
        rw [← ha, ← ha', ← hA₁, ← h1, map_sub, LinearMap.sub_apply]
      have h4 := congrArg (algebraMap _ W.EE) hd
      rw [map_sub, map_mul] at h4
      rw [← hA₂, ← hy', map_sub, h2, map_add]
      linear_combination h4 + h3
    · apply le_antisymm
      · apply invSub_le
        apply Submodule.span_le.mpr
        rintro _ ⟨y, hy, rfl⟩
        choose k hk using fun i => W.N_φinv T (c i) (c i).2
        have key : ∀ u ∈ Submodule.span (LetA O n) (W.φD T '' (W.N T : Set (W.DD T))),
            ∃ a : LetA O n, b u (W.φD T' y) = algebraMap _ W.EE a := by
          intro u hu
          induction hu using Submodule.span_induction with
          | zero => exact ⟨0, by simp⟩
          | add x y _ _ hx hy =>
            obtain ⟨a, ha⟩ := hx
            obtain ⟨a', ha'⟩ := hy
            exact ⟨a + a', by rw [map_add, LinearMap.add_apply, ha, ha', map_add]⟩
          | smul a x _ hx =>
            obtain ⟨a', ha'⟩ := hx
            exact ⟨a * a', by rw [hA₁, ha', map_mul]⟩
          | mem u hu =>
            obtain ⟨x, hx, rfl⟩ := hu
            obtain ⟨a, ha⟩ := (hiff y).1 hy x hx
            exact ⟨_, by rw [hφb, ha, W.φE_ext]⟩
        refine ⟨∑ i, k i, hbas _ fun i => ?_⟩
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le'
          (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        rw [hA₂, ← hA₁, hr, pow_add, mul_smul]
        exact key _ (Submodule.smul_mem _ _ (hk i))
      · apply invSub_le
        intro y hy
        have h1 : y = ∑ i, b (W.φD T (e i)) y • W.φD T' (e' i) := by
          apply hb2.1
          refine LinearMap.ext_on_range (exists_frob_inv E hm hφ T e) fun j => ?_
          simp [map_sum, hφb, hee, Finsupp.single_apply, apply_ite W.φE]
        rw [h1]
        refine Submodule.sum_mem _ fun i _ => ?_
        obtain ⟨k, hk⟩ := W.N_φ T (c i) (c i).2
        obtain ⟨a, ha⟩ := (hiff y).1 hy _ hk
        refine ⟨k, ?_⟩
        rw [hA₁, ← hec] at ha
        have h2 : W.Q ^ k • b (W.φD T (e i)) y • W.φD T' (e' i) = a • W.φD T' (e' i) := by
          rw [← algebraMap_smul W.EE (W.Q ^ k), smul_smul, ← algebraMap_smul W.EE a, ← ha]
          rfl
        rw [h2]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e' i, ⟨_, hδe i⟩, rfl⟩)
  refine ⟨β, b, hβ, hb, hb1, hb2, hφb, hγb, fun y => by rw [← hN]; exact hiff y,
    ((LinearEquiv.ofInjective δ₀ hinj).trans (LinearEquiv.ofEq _ _ hN)).symm, fun x y => ?_⟩
  obtain ⟨f, rfl⟩ := ((LinearEquiv.ofInjective δ₀ hinj).trans (LinearEquiv.ofEq _ _ hN)).surjective y
  rw [LinearEquiv.symm_apply_apply]
  exact hδ x f
end GlobalTheory.WachTensor
