-- Prove2me | Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:44:46.229053+00:00
-- url     : https://prove2.me/theorems/b270cdf1-1c38-4d1d-b929-f54b8a7b79d9
-- title:
--   Block Product Isomorphism
-- statement:
--   Definitions and structural lemmas for Block Product Isomorphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/BlockProductIsomorphism.lean

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_90.hex_a7.Thm_Formalism_L2_DIV_mem_blockTri
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
namespace GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism
open Formalism.L2.DIV GlobalTheory.FinGL Matrix
variable {F : Type} [Field F] {r d : ℕ}
def incl (F : Type) [Field F] (e : Fin d → Fin r) : Matrix (Fin r) (Fin d) F :=
  (1 : Matrix (Fin r) (Fin r) F).submatrix id e
theorem incl_transpose_mul (e : Fin d ↪ Fin r) : (incl F e)ᵀ * incl F e = 1 := by
  ext a a'
  simp [incl, Matrix.mul_apply, Matrix.one_apply, eq_comm]
def extendMat (e : Fin d ↪ Fin r) : Matrix (Fin d) (Fin d) F →* Matrix (Fin r) (Fin r) F where
  toFun g := 1 + incl F e * (g - 1) * (incl F e)ᵀ
  map_one' := by simp
  map_mul' g h := by
    have key : incl F e * (g - 1) * (incl F e)ᵀ * (incl F e * (h - 1) * (incl F e)ᵀ)
        = incl F e * ((g - 1) * (h - 1)) * (incl F e)ᵀ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (incl F e)ᵀ, incl_transpose_mul, Matrix.one_mul]
    have e2 : g * h - 1 = (h - 1) + (g - 1) + (g - 1) * (h - 1) := by noncomm_ring
    rw [add_mul, mul_add, mul_add, key, e2]
    simp only [Matrix.mul_add, Matrix.add_mul, one_mul, mul_one, add_assoc]
theorem extendMat_apply (e : Fin d ↪ Fin r) (g : Matrix (Fin d) (Fin d) F) (i j : Fin r) :
    extendMat e g i j = (1 : Matrix (Fin r) (Fin r) F) i j +
      ∑ a', (∑ a, (if i = e a then 1 else 0) * (g - 1) a a') * (if j = e a' then 1 else 0) := by
  simp only [extendMat, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.add_apply, Matrix.mul_apply, incl,
    Matrix.transpose_apply, Matrix.submatrix_apply, id, Matrix.one_apply]
theorem extendMat_out (e : Fin d ↪ Fin r) (g : Matrix (Fin d) (Fin d) F) (i j : Fin r)
    (h : i ∉ Set.range e ∨ j ∉ Set.range e) : extendMat e g i j = (1 : Matrix (Fin r) (Fin r) F) i j := by
  rw [extendMat_apply]
  rcases h with h | h
  · have : ∀ a, i ≠ e a := fun a ha => h ⟨a, ha.symm⟩
    simp [this]
  · have : ∀ a, j ≠ e a := fun a ha => h ⟨a, ha.symm⟩
    simp [this]
def block (b : Fin r → ℕ) (c : ℕ) : Finset (Fin r) := Finset.univ.filter fun i => b i = c
def blockEnum (b : Fin r → ℕ) (c : ℕ) (h : (block b c).card = d) : Fin d ↪ Fin r :=
  ((block b c).orderEmbOfFin h).toEmbedding
theorem blockEnum_mem (b : Fin r → ℕ) (c : ℕ) (h : (block b c).card = d) (a : Fin d) :
    b (blockEnum b c h a) = c := by
  exact (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem (block b c) h a)).2
def blockHom (F : Type) [Field F] (b : Fin r → ℕ) (c : ℕ) (h : (block b c).card = d) :
    GL (Fin d) F →* blockTri (κ := F) b :=
  (Units.map (extendMat (blockEnum b c h))).codRestrict _ fun g => by
    refine mem_blockTri.2 fun i j hij => ?_
    show extendMat (blockEnum b c h) (g : Matrix (Fin d) (Fin d) F) i j = 0
    rw [extendMat_out, Matrix.one_apply_ne]
    · rintro rfl
      exact lt_irrefl _ hij
    · by_contra hc
      push Not at hc
      obtain ⟨⟨a, rfl⟩, ⟨a', rfl⟩⟩ := hc
      rw [blockEnum_mem b c h, blockEnum_mem b c h] at hij
      exact lt_irrefl _ hij
def IsIsotypicOf {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ G V) (ρ : Representation ℂ G W) : Prop :=
  (⨆ f : Representation.IntertwiningMap ρ τ, LinearMap.range f.toLinearMap) = ⊤
def IsFactor {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (b : Fin r → ℕ) (σ : Representation ℂ (blockTri (κ := F) b) V) (c : ℕ)
    (ρ : Representation ℂ (GL (Fin d) F) W) : Prop :=
  ρ.IsIrreducible ∧ ∃ h : (block b c).card = d,
    IsIsotypicOf (show Representation ℂ (GL (Fin d) F) V from σ.comp (blockHom F b c h)) ρ
def IsoGL {d d' : ℕ} {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (ρ : Representation ℂ (GL (Fin d) F) W) (ρ' : Representation ℂ (GL (Fin d') F) W') : Prop :=
  ∃ h : d' = d, Nonempty (Representation.Equiv ρ (h ▸ ρ' : Representation ℂ (GL (Fin d) F) W'))
def IsRegularCusp {V : Type} [AddCommGroup V] [Module ℂ V]
    (b : Fin r → ℕ) (σ : Representation ℂ (blockTri (κ := F) b) V)
    (d : ℕ → ℕ) (W : ℕ → Type) [∀ c, AddCommGroup (W c)] [∀ c, Module ℂ (W c)]
    (ρ : ∀ c, Representation ℂ (GL (Fin (d c)) F) (W c)) : Prop :=
  IsCuspDatum b σ ∧ (∀ c ∈ Set.range b, IsFactor b σ c (ρ c)) ∧
    ∀ c ∈ Set.range b, ∀ c' ∈ Set.range b, c ≠ c' → ¬ IsoGL (ρ c) (ρ c')
def ProductIrreducible : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (r : ℕ) (b : Fin r → ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (blockTri (κ := F) b) V)
    (d : ℕ → ℕ) (W : ℕ → Type) [∀ c, AddCommGroup (W c)] [∀ c, Module ℂ (W c)]
    (ρ : ∀ c, Representation ℂ (GL (Fin (d c)) F) (W c)),
    IsRegularCusp b σ d W ρ → (parInd b σ).IsIrreducible
def ProductIsoIff : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (r : ℕ)
    (b : Fin r → ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (blockTri (κ := F) b) V)
    (d : ℕ → ℕ) (W : ℕ → Type) [∀ c, AddCommGroup (W c)] [∀ c, Module ℂ (W c)]
    (ρ : ∀ c, Representation ℂ (GL (Fin (d c)) F) (W c))
    (b' : Fin r → ℕ) (V' : Type) [AddCommGroup V'] [Module ℂ V'] (σ' : Representation ℂ (blockTri (κ := F) b') V')
    (d' : ℕ → ℕ) (W' : ℕ → Type) [∀ c, AddCommGroup (W' c)] [∀ c, Module ℂ (W' c)]
    (ρ' : ∀ c, Representation ℂ (GL (Fin (d' c)) F) (W' c)),
    IsRegularCusp b σ d W ρ → IsRegularCusp b' σ' d' W' ρ' →
    (Nonempty (Representation.Equiv (parInd b σ) (parInd b' σ')) ↔
      (∀ c ∈ Set.range b, ∃ c' ∈ Set.range b', IsoGL (ρ c) (ρ' c')) ∧
      (∀ c' ∈ Set.range b', ∃ c ∈ Set.range b, IsoGL (ρ c) (ρ' c')))
def IrrPar : Prop := ProductIrreducible ∧ ProductIsoIff
theorem isIsotypicOf_self {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ G V) :
    IsIsotypicOf τ τ := by
  refine top_le_iff.1 (le_trans ?_ (le_iSup _ (Representation.IntertwiningMap.id τ)))
  intro v _
  exact ⟨v, rfl⟩
theorem trivial_irreducible (G : Type) [Group G] : (Representation.trivial ℂ G ℂ).IsIrreducible := by
  refine { toNontrivial := ⟨⟨⊥, ⊤, fun h => ?_⟩⟩, eq_bot_or_eq_top := fun S => ?_ }
  · have := congrArg Subrepresentation.toSubmodule h
    exact bot_ne_top (α := Submodule ℂ ℂ) this
  · rcases eq_bot_or_eq_top (α := Submodule ℂ ℂ) S.toSubmodule with h | h
    · exact Or.inl (Subrepresentation.ext h)
    · exact Or.inr (Subrepresentation.ext h)
example : IsRegularCusp (F := F) (fun _ : Fin 1 => 0) (Representation.trivial ℂ _ ℂ) (fun _ => 1) (fun _ => ℂ)
    (fun _ => Representation.trivial ℂ _ ℂ) := by
  refine ⟨⟨monotone_const, trivial_irreducible _, fun _ _ => rfl, ?_⟩, ?_, ?_⟩
  · rintro S ⟨i, j, -, hi, hj⟩
    exact absurd (Subsingleton.elim i j ▸ hi) hj
  · rintro c ⟨_, rfl⟩
    exact ⟨trivial_irreducible _, by simp [block], isIsotypicOf_self _⟩
  · rintro c ⟨_, rfl⟩ c' ⟨_, rfl⟩ h
    exact absurd rfl h
end GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism


