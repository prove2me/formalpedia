-- Prove2me | Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T07:06:55.528196+00:00
-- url     : https://prove2.me/theorems/45c48318-5938-59c1-80de-1bf8d0a6f3cc
-- title:
--   Unitary Points Rank Zero Subsingleton
-- statement:
--   Definitions and structural lemmas for Unitary Points Rank Zero Subsingleton, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/UnitaryPointsRankZeroSubsingleton.lean

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c7.hex_e1.Thm_Formalism_UG_P_adelstabL_lower
import Theorems.hex_69.hex_9d.Thm_Formalism_UG_P_adelstabL_upper
import Theorems.hex_c8.hex_e6.Thm_Formalism_UG_P_levelafC_mem
import Theorems.hex_a5.hex_a4.Thm_Formalism_UG_P_levelafC_mul
import Theorems.hex_94.hex_9a.Thm_Formalism_UG_P_levelaf_exists_denom
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
namespace Formalism.MainNotions.S.Inh
section Aut
open MeasureTheory NumberField Matrix Finset IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S
open scoped TensorProduct InnerProductSpace ComplexOrder
theorem aut_exists_emb (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    (cm : CMData F E) (v : InfinitePlace F) : ∃ φ : E →+* ℂ, ∀ a : F, φ (algebraMap F E a) = v.embedding a := by
  letI : Algebra F ℂ := v.embedding.toAlgebra
  haveI : Module.Finite F E := Module.finite_of_finrank_pos (by rw [cm.deg2]; norm_num)
  refine ⟨(IsAlgClosed.lift : E →ₐ[F] ℂ).toRingHom, fun a => ?_⟩
  exact (IsAlgClosed.lift : E →ₐ[F] ℂ).commutes a
theorem unitary_points_rank_zero_subsingleton {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E]
    [Algebra F E] (cm : CMData F E) (J : Matrix (Fin 0) (Fin 0) E) :
    Subsingleton (Formalism.UG.UPts cm.sig J (Af F)) := by
  constructor
  intro a b
  apply Subtype.ext
  apply Units.ext
  ext i j
  exact i.elim0
attribute [local instance] unitary_points_rank_zero_subsingleton
def aut_inst0 (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    (cm : CMData F E) : AutInst :=
  letI : TopologicalSpace (Formalism.UG.UPts cm.sig (0 : Matrix (Fin 0) (Fin 0) E) (Af F)) := ⊥
  { F := F, E := E, cm := cm, n := 0, J := 0
    J_herm := Subsingleton.elim _ _
    J_det := by simp
    L := ⊤
    L_span := Subsingleton.elim _ _
    L_fg := by rw [Subsingleton.elim (⊤ : Submodule (𝓞 E) (Fin 0 → E)) ⊥]; exact Submodule.fg_bot
    L_dual := fun x => ⟨fun _ y _ => ⟨0, by simp [Formalism.UG.hform]⟩, fun _ => trivial⟩
    ε := fun _ i => i.elim0
    φ := fun v => (aut_exists_emb F E cm v).choose
    φ_over := fun v => (aut_exists_emb F E cm v).choose_spec
    P := fun _ => 1
    P_unit := fun _ => isUnit_one
    P_spec := fun _ => Subsingleton.elim _ _
    topf := ⊥
    topf_group := inferInstance
    topf_open := fun _ _ => isOpen_discrete _
    topf_basis := fun U hU => ⟨1, le_rfl, fun x _ => by rw [Subsingleton.elim x 1]; exact mem_of_mem_nhds hU⟩ }
def aut_triv (n : ℕ) : Matrix (Fin n) (Fin n) ℂ → (ℂ →L[ℂ] ℂ) := fun _ => ContinuousLinearMap.id ℂ ℂ
theorem aut_Jm_allPos (n : ℕ) : Formalism.REAL.Jm (allPos n) = 1 := by
  unfold Formalism.REAL.Jm allPos
  simp
theorem aut_compact_allPos (n : ℕ) : CompactSpace (Formalism.REAL.UJ (allPos n)) := by
  have hJ : Formalism.REAL.Jm (allPos n) = 1 := aut_Jm_allPos n
  let S : Set (Matrix (Fin n) (Fin n) ℂ) := {A | Aᴴ * A = 1}
  have hSc : IsCompact S := by
    have hcl : IsClosed S :=
      isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id) continuous_const
    have hbd : S ⊆ Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Metric.closedBall (0 : ℂ) 1)) := by
      intro A hA i _ j _
      have h1 := congrFun (congrFun hA j) j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have h2 : ∑ x, Complex.normSq (A x j) = 1 := by
        have h3 : ((∑ x, Complex.normSq (A x j) : ℝ) : ℂ) = 1 := by
          rw [← h1]
          push_cast
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
        exact_mod_cast h3
      have h4 : Complex.normSq (A i j) ≤ 1 :=
        h2 ▸ Finset.single_le_sum (fun x _ => Complex.normSq_nonneg (A x j)) (Finset.mem_univ i)
      rw [Complex.normSq_eq_norm_sq] at h4
      rw [mem_closedBall_zero_iff]
      nlinarith [norm_nonneg (A i j)]
    exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      hcl hbd
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp hSc
  let φ : S → Formalism.REAL.UJ (allPos n) := fun A =>
    ⟨⟨A.1, A.1ᴴ, by
        first
          | exact mul_eq_one_comm.mp A.2
          | (rw [← Matrix.inv_eq_left_inv A.2]; exact Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_of_left_inverse A.2)), A.2⟩, by
      show A.1ᴴ * Formalism.REAL.Jm (allPos n) * A.1 = Formalism.REAL.Jm (allPos n)
      rw [hJ, Matrix.mul_one, A.2]⟩
  have hφ : Continuous φ := by
    apply Continuous.subtype_mk
    exact Units.continuous_iff.mpr ⟨continuous_subtype_val, continuous_subtype_val.matrix_conjTranspose⟩
  have hsurj : Function.Surjective φ := by
    intro g
    have hg : ((g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) ∈ S := by
      have h := g.2
      change ((g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)ᴴ * Formalism.REAL.Jm (allPos n) *
        ((g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = Formalism.REAL.Jm (allPos n) at h
      rwa [hJ, Matrix.mul_one] at h
    exact ⟨⟨_, hg⟩, Subtype.ext (Units.ext rfl)⟩
  exact hsurj.compactSpace hφ
attribute [local instance] aut_compact_allPos
def aut_HDS : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ), Formalism.QuantumDeterminants.IsHCParam lam →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsDS ε lam σ
def aut_HRows (D : D7) : Prop := ∃ X : RowsAut, Formalism.MainNotions.PlaceDegreeData.RowsTie D X
section Top
theorem aut_top_of_subgroups {G : Type*} [Group G] (K : ℕ → Subgroup G)
    (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → K (a * b) ≤ K a ⊓ K b)
    (hconj : ∀ (x : G) (g : ℕ), 1 ≤ g → ∃ g', 1 ≤ g' ∧ ∀ k ∈ K g', x * k * x⁻¹ ∈ K g) :
    ∃ t : TopologicalSpace G, @IsTopologicalGroup G t _ ∧ (∀ g, 1 ≤ g → @IsOpen G t (K g : Set G)) ∧
      ∀ U ∈ @nhds G t 1, ∃ g, 1 ≤ g ∧ (K g : Set G) ⊆ U := by
  let B : GroupFilterBasis G :=
    { sets := {S | ∃ g, 1 ≤ g ∧ S = (K g : Set G)}
      nonempty := ⟨_, 1, le_rfl, rfl⟩
      inter_sets := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨_, ⟨a * b, Nat.mul_pos ha hb, rfl⟩, fun x hx => hmul a b ha hb hx⟩
      one' := by rintro _ ⟨g, _, rfl⟩; exact (K g).one_mem
      mul' := by
        rintro _ ⟨g, hg, rfl⟩
        exact ⟨_, ⟨g, hg, rfl⟩, by rintro _ ⟨a, ha, b, hb, rfl⟩; exact (K g).mul_mem ha hb⟩
      inv' := by
        rintro _ ⟨g, hg, rfl⟩
        exact ⟨_, ⟨g, hg, rfl⟩, fun x hx => (K g).inv_mem hx⟩
      conj' := by
        rintro x _ ⟨g, hg, rfl⟩
        obtain ⟨g', hg', h⟩ := hconj x g hg
        exact ⟨_, ⟨g', hg', rfl⟩, fun k hk => h k hk⟩ }
  refine ⟨B.topology, B.isTopologicalGroup, ?_, ?_⟩
  · intro g hg
    let _ := B.topology
    have := B.isTopologicalGroup
    exact Subgroup.isOpen_of_mem_nhds (K g) (g := 1) (B.nhds_one_hasBasis.mem_of_mem ⟨g, hg, rfl⟩)
  · intro U hU
    obtain ⟨S, ⟨g, hg, rfl⟩, hS⟩ := B.nhds_one_hasBasis.mem_iff.1 hU
    exact ⟨g, hg, hS⟩
variable {A : Type} [CommRing A] {R : Type} [CommRing R] [Algebra R A] {n : ℕ}
theorem aut_natSmul_mem (Λ : Submodule R (Fin n → A)) (N : ℕ) {z : Fin n → A} (hz : z ∈ Λ) : (N : A) • z ∈ Λ := by
  rw [Nat.cast_smul_eq_nsmul]
  exact nsmul_mem hz N
def aut_KG (Λ : Submodule R (Fin n → A)) (g : ℕ) : Subgroup (GL (Fin n) A) where
  carrier := {x | x ∈ Formalism.UG.stabGL Λ ∧ ∀ y ∈ Λ, ∃ z ∈ Λ,
      ((x : Matrix (Fin n) (Fin n) A) - 1) *ᵥ y = (g : A) • z}
  one_mem' := ⟨one_mem _, fun y _ => ⟨0, zero_mem _, by simp⟩⟩
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨mul_mem ha1 hb1, fun y hy => ?_⟩
    obtain ⟨z1, hz1, e1⟩ := hb2 y hy
    obtain ⟨z2, hz2, e2⟩ := ha2 y hy
    have ha1' : ∀ v, v ∈ Λ ↔ (a : Matrix (Fin n) (Fin n) A) *ᵥ v ∈ Λ := ha1
    refine ⟨(a : Matrix (Fin n) (Fin n) A) *ᵥ z1 + z2, add_mem ((ha1' z1).1 hz1) hz2, ?_⟩
    have h : (((a * b : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) - 1) =
        (a : Matrix (Fin n) (Fin n) A) * ((b : Matrix (Fin n) (Fin n) A) - 1) +
          ((a : Matrix (Fin n) (Fin n) A) - 1) := by
      rw [Units.val_mul, mul_sub, mul_one]; abel
    rw [h, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, e1, e2, Matrix.mulVec_smul, smul_add]
  inv_mem' := by
    rintro a ⟨h1, h2⟩
    refine ⟨inv_mem h1, fun y hy => ?_⟩
    obtain ⟨z, hz, e⟩ := h2 y hy
    have hi : ∀ v, v ∈ Λ ↔ ((a⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) *ᵥ v ∈ Λ := inv_mem h1
    refine ⟨-(((a⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) *ᵥ z), neg_mem ((hi z).1 hz), ?_⟩
    have h : (((a⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) - 1) =
        -(((a⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) * ((a : Matrix (Fin n) (Fin n) A) - 1)) := by
      rw [mul_sub, mul_one, Units.inv_mul]; abel
    rw [h, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_smul, smul_neg]
theorem aut_KG_mul (Λ : Submodule R (Fin n → A)) (a b : ℕ) : aut_KG Λ (a * b) ≤ aut_KG Λ a ⊓ aut_KG Λ b := by
  rintro x ⟨hx1, hx2⟩
  refine Subgroup.mem_inf.mpr ⟨⟨hx1, fun y hy => ?_⟩, ⟨hx1, fun y hy => ?_⟩⟩
  · obtain ⟨z, hz, e⟩ := hx2 y hy
    exact ⟨(b : A) • z, aut_natSmul_mem Λ b hz, by rw [e, Nat.cast_mul, mul_smul]⟩
  · obtain ⟨z, hz, e⟩ := hx2 y hy
    exact ⟨(a : A) • z, aut_natSmul_mem Λ a hz, by rw [e, Nat.cast_mul, mul_comm, mul_smul]⟩
theorem aut_KG_conj (Λ : Submodule R (Fin n → A)) (hunit : ∀ N : ℕ, 1 ≤ N → IsUnit (N : A))
    (hden : ∀ x : GL (Fin n) A, ∃ N : ℕ, 1 ≤ N ∧ ∀ y ∈ Λ, (N : A) • ((x : Matrix (Fin n) (Fin n) A) *ᵥ y) ∈ Λ)
    (x : GL (Fin n) A) (g : ℕ) (hg : 1 ≤ g) :
    ∃ g', 1 ≤ g' ∧ ∀ k ∈ aut_KG Λ g', x * k * x⁻¹ ∈ aut_KG Λ g := by
  obtain ⟨N1, hN1, h1⟩ := hden x
  obtain ⟨N2, hN2, h2⟩ := hden x⁻¹
  have hg1 : 1 ≤ g * N1 * N2 := Nat.mul_pos (Nat.mul_pos hg hN1) hN2
  refine ⟨g * N1 * N2, hg1, ?_⟩
  have C : ∀ k ∈ aut_KG Λ (g * N1 * N2), ∀ y ∈ Λ, ∃ z ∈ Λ,
      (((x * k * x⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) - 1) *ᵥ y = (g : A) • z := by
    rintro k ⟨-, hk⟩ y hy
    obtain ⟨z0, hz0, e0⟩ := hk _ (h2 y hy)
    have e1 : ((k : Matrix (Fin n) (Fin n) A) - 1) *ᵥ (((x⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) *ᵥ y)
        = ((g * N1 : ℕ) : A) • z0 := by
      rw [Matrix.mulVec_smul, Nat.cast_mul (g * N1) N2, mul_comm ((g * N1 : ℕ) : A), mul_smul] at e0
      exact ((hunit N2 hN2).smul_left_cancel).mp e0
    refine ⟨(N1 : A) • ((x : Matrix (Fin n) (Fin n) A) *ᵥ z0), h1 z0 hz0, ?_⟩
    have hM : ((x * k * x⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) - 1 =
        (x : Matrix (Fin n) (Fin n) A) * ((k : Matrix (Fin n) (Fin n) A) - 1) *
          ((x⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) := by
      rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [hM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1, Matrix.mulVec_smul, Nat.cast_mul, mul_smul]
  have F : ∀ k ∈ aut_KG Λ (g * N1 * N2), ∀ v ∈ Λ,
      ((x * k * x⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) *ᵥ v ∈ Λ := by
    intro k hk v hv
    obtain ⟨z, hz, e⟩ := C k hk v hv
    have e2 : ((x * k * x⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) *ᵥ v = v + (g : A) • z := by
      rw [← e, Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    rw [e2]
    exact add_mem hv (aut_natSmul_mem Λ g hz)
  intro k hk
  have hki : k⁻¹ ∈ aut_KG Λ (g * N1 * N2) := inv_mem hk
  refine ⟨fun v => ⟨F k hk v, fun hv => ?_⟩, C k hk⟩
  have h3 := F k⁻¹ hki _ hv
  rwa [Matrix.mulVec_mulVec, ← Units.val_mul, show x * k⁻¹ * x⁻¹ * (x * k * x⁻¹) = 1 by group, Units.val_one,
    Matrix.one_mulVec] at h3
end Top
section Std
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
def aut_HTop (cm : CMData F E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E)) : Prop :=
  ∃ t : TopologicalSpace (Formalism.UG.UPts cm.sig J (Af F)), @IsTopologicalGroup _ t _ ∧
    (∀ g : ℕ, 1 ≤ g → @IsOpen _ t {x : Formalism.UG.UPts cm.sig J (Af F) |
      (x : GL (Fin n) (E ⊗[F] Af F)) ∈ Formalism.UG.stabGL (lamAf (F := F) L) ∧
        ∀ y ∈ lamAf (F := F) L, ∃ z ∈ lamAf (F := F) L,
          ((x : GL (Fin n) (E ⊗[F] Af F)) - 1 : Matrix (Fin n) (Fin n) (E ⊗[F] Af F)) *ᵥ y = (g : E ⊗[F] Af F) • z}) ∧
    ∀ U ∈ @nhds _ t (1 : Formalism.UG.UPts cm.sig J (Af F)), ∃ g : ℕ, 1 ≤ g ∧
      {x : Formalism.UG.UPts cm.sig J (Af F) |
        (x : GL (Fin n) (E ⊗[F] Af F)) ∈ Formalism.UG.stabGL (lamAf (F := F) L) ∧
        ∀ y ∈ lamAf (F := F) L, ∃ z ∈ lamAf (F := F) L,
          ((x : GL (Fin n) (E ⊗[F] Af F)) - 1 : Matrix (Fin n) (Fin n) (E ⊗[F] Af F)) *ᵥ y = (g : E ⊗[F] Af F) • z} ⊆ U
def aut_sgn (E : Type) [Field E] {n : ℕ} (ε : Fin n → Bool) : Fin n → E := fun a => if ε a then 1 else -1
def aut_Jstd (E : Type) [Field E] {n : ℕ} (ε : Fin n → Bool) : Matrix (Fin n) (Fin n) E :=
  Matrix.diagonal (aut_sgn E ε)
def aut_Lstd (E : Type) [Field E] [NumberField E] (n : ℕ) : Submodule (𝓞 E) (Fin n → E) :=
  Submodule.pi Set.univ fun _ => (1 : Submodule (𝓞 E) E)
theorem aut_mem_Lstd {n : ℕ} (x : Fin n → E) :
    x ∈ aut_Lstd E n ↔ ∀ i, x i ∈ (algebraMap (𝓞 E) E).range := by
  unfold aut_Lstd
  simp [Submodule.mem_pi, Submodule.mem_one, RingHom.mem_range]
theorem aut_sgn_mem {n : ℕ} (ε : Fin n → Bool) (a : Fin n) : aut_sgn E ε a ∈ (algebraMap (𝓞 E) E).range := by
  unfold aut_sgn
  split_ifs
  · exact one_mem _
  · exact neg_mem (one_mem _)
theorem aut_sgn_sq {n : ℕ} (ε : Fin n → Bool) (a : Fin n) : aut_sgn E ε a * aut_sgn E ε a = 1 := by
  unfold aut_sgn
  split_ifs <;> simp
theorem aut_star_mem {x : E} (hx : x ∈ (algebraMap (𝓞 E) E).range) :
    starRingEnd E x ∈ (algebraMap (𝓞 E) E).range := by
  obtain ⟨y, rfl⟩ := hx
  have hi : IsIntegral ℤ (starRingEnd E (algebraMap (𝓞 E) E y)) :=
    (NumberField.RingOfIntegers.isIntegral_coe y).map (starRingEnd E).toIntAlgHom
  exact ⟨⟨_, hi⟩, rfl⟩
theorem aut_hform_std {n : ℕ} (ε : Fin n → Bool) (y x : Fin n → E) :
    Formalism.UG.hform (starRingEnd E) (aut_Jstd E ε) y x = ∑ i, starRingEnd E (y i) * aut_sgn E ε i * x i := by
  unfold Formalism.UG.hform aut_Jstd
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.diagonal_apply_eq]
  · intro j _ hj
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)]
  · intro h
    exact absurd (Finset.mem_univ i) h
def aut_instStd (cm : CMData F E) {n : ℕ} (ε : Fin n → Bool)
    (hT : aut_HTop cm (aut_Jstd E ε) (aut_Lstd E n)) : AutInst :=
  { F := F, E := E, cm := cm, n := n, J := aut_Jstd E ε
    J_herm := by
      unfold Formalism.UG.IsHerm Formalism.UG.cT aut_Jstd
      ext i j
      by_cases h : i = j
      · subst h
        simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.diagonal_apply_eq]
        unfold aut_sgn
        split_ifs <;> simp
      · simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]
    J_det := by
      unfold aut_Jstd
      rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
      intro a _ h0
      have := aut_sgn_sq (E := E) ε a
      rw [h0] at this
      simp at this
    L := aut_Lstd E n
    L_span := by
      rw [eq_top_iff, ← (Pi.basisFun E (Fin n)).span_eq]
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, aut_mem_Lstd]
      intro j
      rw [Pi.basisFun_apply, Pi.single_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    L_fg := Submodule.fg_pi fun _ => by rw [Submodule.one_eq_span]; exact Submodule.fg_span_singleton 1
    L_dual := fun x => by
      constructor
      · intro hx y hy
        rw [aut_hform_std]
        rw [aut_mem_Lstd] at hx hy
        exact sum_mem fun i _ => mul_mem (mul_mem (aut_star_mem (hy i)) (aut_sgn_mem ε i)) (hx i)
      · intro h
        rw [aut_mem_Lstd]
        intro i
        have hi : (Pi.single i 1 : Fin n → E) ∈ aut_Lstd E n := by
          rw [aut_mem_Lstd]
          intro j
          rw [Pi.single_apply]
          split_ifs
          · exact one_mem _
          · exact zero_mem _
        have h1 := h _ hi
        rw [aut_hform_std, Finset.sum_eq_single i] at h1
        · simp only [Pi.single_eq_same, map_one, one_mul] at h1
          have h2 := mul_mem (aut_sgn_mem (E := E) ε i) h1
          rwa [← mul_assoc, aut_sgn_sq, one_mul] at h2
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro hh; exact absurd (Finset.mem_univ i) hh
    ε := fun _ => ε
    φ := fun v => (aut_exists_emb F E cm v).choose
    φ_over := fun v => (aut_exists_emb F E cm v).choose_spec
    P := fun _ => 1
    P_unit := fun _ => isUnit_one
    P_spec := fun v => by
      simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      unfold aut_Jstd Formalism.REAL.Jm
      rw [Matrix.diagonal_map (map_zero _)]
      congr 1
      funext a
      simp only [aut_sgn]
      split_ifs <;> simp
    topf := hT.choose
    topf_group := hT.choose_spec.1
    topf_open := hT.choose_spec.2.1
    topf_basis := hT.choose_spec.2.2 }
end Std
section Den
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
open Formalism.UG Formalism.UG.P
theorem aut_lamAf_eq (L : Submodule (𝓞 E) (Fin n → E)) :
    lamAf (F := F) L = latS (F := F) (Af F) (IntAf F E) L := by
  unfold lamAf Formalism.UG.latS
  rw [Set.image_eq_range]
  rfl
theorem aut_natCast_eq (N : ℕ) : ((N : ℕ) : E ⊗[F] Af F) = levelafC E ((N : ℕ) : 𝓞 F) := by
  unfold Formalism.UG.P.levelafC
  rw [map_natCast, ← Algebra.TensorProduct.includeRight_apply, map_natCast]
theorem aut_unit (N : ℕ) (hN : 1 ≤ N) : IsUnit ((N : ℕ) : E ⊗[F] Af F) := by
  have h : ((N : ℕ) : E ⊗[F] Af F) = algebraMap F (E ⊗[F] Af F) (N : F) := (map_natCast _ N).symm
  rw [h]
  have hN' : (N : F) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  exact hN'.isUnit.map _
theorem aut_den (L : Submodule (𝓞 E) (Fin n → E)) (hfg : L.FG)
    (hspan : Submodule.span E (L : Set (Fin n → E)) = ⊤) (x : GL (Fin n) (E ⊗[F] Af F)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ y ∈ lamAf (F := F) L,
      ((N : ℕ) : E ⊗[F] Af F) • ((x : Matrix (Fin n) (Fin n) (E ⊗[F] Af F)) *ᵥ y) ∈ lamAf (F := F) L := by
  obtain ⟨c1, hc1, h1⟩ := adelstabL_lower (F := F) L hspan
  obtain ⟨c2, hc2, h2⟩ := adelstabL_upper (F := F) L (Module.Finite.iff_fg.mpr hfg)
  obtain ⟨d, hd, c, hc, ⟨X', hX'⟩, -⟩ := levelaf_exists_denom (F := F) (E := E) x
  have hD0 : c1 * c2 * d ≠ 0 := mul_ne_zero (mul_ne_zero hc1 hc2) hd
  have hmem := Ideal.absNorm_mem (Ideal.span {c1 * c2 * d})
  obtain ⟨D', hD'⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨Ideal.absNorm (Ideal.span {c1 * c2 * d}), ?_, fun y hy => ?_⟩
  · have : Ideal.absNorm (Ideal.span {c1 * c2 * d}) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
      exact hD0
    omega
  · rw [aut_lamAf_eq] at hy ⊢
    have hent : ∀ i j, levelafC E d * (x : Matrix (Fin n) (Fin n) (E ⊗[F] Af F)) i j ∈ IntAf F E := by
      intro i j
      have := congrFun (congrFun hX' i) j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hc] at this
      rw [← this]
      exact (X' i j).2
    have hu : ∀ i, (∑ j, (levelafC E d * (x : Matrix (Fin n) (Fin n) (E ⊗[F] Af F)) i j) *
        (levelafC E c2 * y j)) ∈ IntAf F E :=
      fun i => sum_mem fun j _ => mul_mem (hent i j) (h2 y hy j)
    have h3 := Submodule.smul_mem _ (⟨levelafC E D', levelafC_mem D'⟩ : IntAf F E) (h1 _ hu)
    convert h3 using 1
    funext i
    rw [aut_natCast_eq, ← hD', levelafC_mul, levelafC_mul, levelafC_mul]
    simp only [Pi.smul_apply, smul_eq_mul, Subring.smul_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
end Den
theorem aut_HTop_holds {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    (cm : CMData F E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E)) (hfg : L.FG)
    (hspan : Submodule.span E (L : Set (Fin n → E)) = ⊤) : aut_HTop cm J L := by
  let K : ℕ → Subgroup (Formalism.UG.UPts cm.sig J (Af F)) := fun g =>
    (aut_KG (lamAf (F := F) L) g).comap (Formalism.UG.UPts cm.sig J (Af F)).subtype
  obtain ⟨t, ht1, ht2, ht3⟩ := aut_top_of_subgroups K
    (fun a b ha hb x hx => by
      have h := aut_KG_mul (lamAf (F := F) L) a b hx
      exact Subgroup.mem_inf.mpr ⟨(Subgroup.mem_inf.mp h).1, (Subgroup.mem_inf.mp h).2⟩)
    (fun x g hg => by
      obtain ⟨g', hg', h'⟩ := aut_KG_conj (lamAf (F := F) L) (aut_unit (F := F) (E := E)) (aut_den L hfg hspan)
        (x : GL (Fin n) (E ⊗[F] Af F)) g hg
      exact ⟨g', hg', fun k hk => h' k hk⟩)
  exact ⟨t, ht1, ht2, ht3⟩
theorem aut_Lstd_fg (E : Type) [Field E] [NumberField E] (n : ℕ) : (aut_Lstd E n).FG := by
  unfold aut_Lstd
  exact Submodule.fg_pi fun _ => by rw [Submodule.one_eq_span]; exact Submodule.fg_span_singleton 1
theorem aut_Lstd_span (E : Type) [Field E] [NumberField E] [StarRing E] (n : ℕ) :
    Submodule.span E (aut_Lstd E n : Set (Fin n → E)) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun E (Fin n)).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, aut_mem_Lstd]
  intro j
  rw [Pi.basisFun_apply, Pi.single_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _
def aut_instGen {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    (cm : CMData F E) {n : ℕ} (ε : Fin n → Bool) : AutInst :=
  aut_instStd cm ε (aut_HTop_holds cm _ _ (aut_Lstd_fg E n) (aut_Lstd_span E n))
section AtRecord
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end AtRecord
end Aut
end Formalism.MainNotions.S.Inh
end


