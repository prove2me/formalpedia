-- Prove2me | solution 1 for PositivityTheory.ThKH.Evl.exists_dual_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:47:27.306533+00:00
-- url     : https://prove2.me/submissions/603b909d-5c2d-4610-9b2a-bafc2e9a1d04

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_1f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorSkewHermitianLatticeOpenCompact
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSelfDualLatticeSpaceFormHermitianNondeg
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_6f.hex_c6.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_EvlDual
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_47.hex_83.Thm_Formalism_MainNotions_GL3Theta_lift_eq
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Evl
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
open scoped nonZeroDivisors
namespace PositivityTheory.ThKH.Evl
theorem _root_.solution {R K V : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] (L : Submodule R V) [Module.Finite R L]
    (hden : ∀ z : V, ∃ a : R, a ≠ 0 ∧ a • z ∈ L) :
    ∃ (N : ℕ) (e : Fin N → V) (g : Fin N → V →ₗ[K] K), (∀ i, e i ∈ L) ∧
      (∀ i, ∀ x ∈ L, ∃ a : R, g i x = algebraMap R K a) ∧ ∀ x, ∑ i, g i x • e i = x := by
  classical
  have inj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have canc : ∀ a : R, a ≠ 0 → ∀ x y : V, a • x = a • y → x = y := fun a ha x y h => by
    rw [← algebraMap_smul K, ← algebraMap_smul K a y] at h
    exact smul_right_injective V ((map_ne_zero_iff _ inj).2 ha) h
  have : Module.IsTorsionFree R L := by
    refine ⟨fun a ha x y h => Subtype.ext (canc a ha.ne_zero _ _ (congrArg Subtype.val h))⟩
  have : Module.FinitePresentation R L := Module.finitePresentation_of_finite R L
  have : Module.Projective R L := Module.Flat.projective_of_finitePresentation
  obtain ⟨N, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R L
  have : IsLocalizedModule R⁰ L.subtype :=
    { map_units := fun a => by
        rw [← (Algebra.lsmul R (A := K) R V).commutes]
        exact (IsLocalization.map_units K a).map _
      surj := fun y => by
        obtain ⟨a, ha, h⟩ := hden y
        exact ⟨(⟨_, h⟩, ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩), rfl⟩
      exists_of_eq := fun h => ⟨1, by rw [Subtype.ext h]⟩ }
  have hb := IsLocalizedModule.isBaseChange R⁰ K L.subtype
  let G : Fin N → V →ₗ[K] K := fun i => hb.lift (Algebra.linearMap R K ∘ₗ LinearMap.proj i ∘ₗ g)
  have hG : ∀ i (x : L), G i x = algebraMap R K (g x i) := fun i x => hb.lift_eq _ x
  refine ⟨N, fun i => f (Pi.single i 1), G, fun i => (f _).2, fun i x hx => ⟨_, hG i ⟨x, hx⟩⟩, fun x => ?_⟩
  obtain ⟨a, ha, h⟩ := hden x
  refine canc a ha _ _ ?_
  have h1 : f (g ⟨_, h⟩) = ⟨_, h⟩ := LinearMap.congr_fun hfg _
  rw [← Finset.univ_sum_single (g ⟨_, h⟩), map_sum] at h1
  have h2 := congrArg Subtype.val h1
  rw [Submodule.coe_sum] at h2
  rw [Finset.smul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h2
  have e1 : (Pi.single i (g ⟨_, h⟩ i) : Fin N → R) = g ⟨_, h⟩ i • (Pi.single i 1 : Fin N → R) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [e1, map_smul, Submodule.coe_smul, ← algebraMap_smul K (g ⟨_, h⟩ i), ← hG, ← smul_assoc, LinearMap.map_smul_of_tower]
end PositivityTheory.ThKH.Evl
