-- Prove2me | Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
-- name    : GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T21:42:29.826731+00:00
-- url     : https://prove2.me/theorems/23b4edc0-fa35-424d-9473-52b10795439c
-- title:
--   GKStructure
-- statement:
--   Definitions and structural lemmas for GKStructure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStructure.lean

import Mathlib
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_9c.hex_5d.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_rightTranslate_finEmb
import Theorems.hex_c6.hex_59.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_rightTranslate_infEmb
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_be.hex_83.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_finset_eval_eq_zero
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_95.hex_ec.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdU_inv_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_7e.hex_06.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_uAction___apply_ad6675253a6e
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace AutomorphicForm
set_option linter.unusedSectionVars false
theorem mem_of_hasDerivAt {X : Type*} (W : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ W]
    {c : ℝ → X → ℂ} (hc : ∀ t, c t ∈ W) {d : X → ℂ}
    (hd : ∀ x, HasDerivAt (fun t => c t x) (d x) 0) : d ∈ W := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_eval_eq_zero W

  have key : ∀ y : X, ∃ w ∈ W, ∀ x ∈ insert y S, w x = d x := by
    intro y
    let T : Finset X := insert y S
    let ev : (X → ℂ) →ₗ[ℂ] (T → ℂ) :=
      { toFun := fun f x => f x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hR : IsClosed ((W.map ev : Submodule ℂ _) : Set (T → ℂ)) :=
      Submodule.closed_of_finiteDimensional _
    have hder : HasDerivAt (fun t => ev (c t)) (ev d) 0 :=
      hasDerivAt_pi.2 fun x => hd x
    have hlim := hasDerivAt_iff_tendsto_slope.1 hder
    have hmem : ev d ∈ W.map ev := by
      refine hR.mem_of_tendsto hlim (Eventually.of_forall fun t => ?_)
      rw [slope_def_module]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.sub_mem _ ⟨_, hc t, rfl⟩ ⟨_, hc 0, rfl⟩)
    obtain ⟨w, hw, hwd⟩ := hmem
    exact ⟨w, hw, fun x hx => congrFun hwd ⟨x, hx⟩⟩
  rcases isEmpty_or_nonempty X with hX | ⟨⟨y₀⟩⟩
  · have : d = 0 := funext fun x => (IsEmpty.false x).elim
    rw [this]
    exact W.zero_mem
  choose w hwW hwd using key
  have huniq : ∀ y, w y = w y₀ := by
    intro y
    have := hS _ (W.sub_mem (hwW y) (hwW y₀)) fun x hx => by
      rw [Pi.sub_apply, hwd y x (Finset.mem_insert_of_mem hx), hwd y₀ x (Finset.mem_insert_of_mem hx),
        sub_self]
    exact sub_eq_zero.1 this
  have : d = w y₀ := funext fun y => by
    rw [← huniq y, hwd y y (Finset.mem_insert_self y S)]
  rw [this]
  exact hwW y₀
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
theorem smoothKZ_le_archSmooth : smoothKZ K n ≤ archSmooth K n := fun _ hφ => hφ.isSmooth.1
def toArchSmooth : smoothKZ K n →ₗ[ℂ] archSmooth K n := Submodule.inclusion smoothKZ_le_archSmooth
@[simp] theorem coe_toArchSmooth (φ : smoothKZ K n) :
    ((toArchSmooth φ : archSmooth K n) : AdelicGLn.AdelicGL K n → ℂ) = φ := rfl
variable (K n) in

def uActionKZ : UEnv K n →ₐ[ℝ] Module.End ℂ (smoothKZ K n) where
  toFun u := LinearMap.codRestrict (smoothKZ K n)
    ((archSmooth K n).subtype ∘ₗ uAction u ∘ₗ toArchSmooth) fun φ => φ.2.uAction u
  map_one' := LinearMap.ext fun φ => Subtype.ext (by
    show ((uAction 1 (toArchSmooth φ) : archSmooth K n) : AdelicGLn.AdelicGL K n → ℂ) = φ
    rw [map_one]; rfl)
  map_mul' u v := LinearMap.ext fun φ => Subtype.ext (by
    show ((uAction (u * v) (toArchSmooth φ) : archSmooth K n) : AdelicGLn.AdelicGL K n → ℂ) =
      ((uAction u (uAction v (toArchSmooth φ)) : archSmooth K n) : AdelicGLn.AdelicGL K n → ℂ)
    rw [map_mul]; rfl)
  map_zero' := LinearMap.ext fun φ => Subtype.ext (by
    show ((uAction 0 (toArchSmooth φ) : archSmooth K n) : AdelicGLn.AdelicGL K n → ℂ) = 0
    rw [map_zero]; rfl)
  map_add' u v := LinearMap.ext fun φ => Subtype.ext (by
    show ((uAction (u + v) (toArchSmooth φ) : archSmooth K n) : AdelicGLn.AdelicGL K n → ℂ) = _
    rw [map_add]; rfl)
  commutes' r := LinearMap.ext fun φ => Subtype.ext (by
    show ((uAction (algebraMap ℝ (UEnv K n) r) (toArchSmooth φ) : archSmooth K n) :
      AdelicGLn.AdelicGL K n → ℂ) = _
    rw [AlgHom.commutes]; rfl)
@[simp] theorem coe_uActionKZ (u : UEnv K n) (φ : smoothKZ K n) :
    ((uActionKZ K n u φ : smoothKZ K n) : AdelicGLn.AdelicGL K n → ℂ) =
      ((uAction u (toArchSmooth φ) : archSmooth K n) : AdelicGLn.AdelicGL K n → ℂ) := rfl
variable (K n) in

def finRepKZ : Representation ℂ (AdelicGLn.FiniteAdelicGL K n) (smoothKZ K n) where
  toFun h := (rightTranslateL (finEmb K n h)).restrict fun _ hφ => hφ.rightTranslate_finEmb h
  map_one' := LinearMap.ext fun φ => Subtype.ext (funext fun g => by
    simp [GroundTheory.Automorphic.rightTranslate])
  map_mul' h₁ h₂ := LinearMap.ext fun φ => Subtype.ext (funext fun g => by
    show (φ : AdelicGLn.AdelicGL K n → ℂ) (g * finEmb K n (h₁ * h₂)) =
      (φ : AdelicGLn.AdelicGL K n → ℂ) (g * finEmb K n h₁ * finEmb K n h₂)
    rw [map_mul, mul_assoc])
variable (K n) in

def archCompactRepKZ : Representation ℂ (archCompact K n) (smoothKZ K n) where
  toFun k := (rightTranslateL (infEmb K n k)).restrict fun _ hφ => hφ.rightTranslate_infEmb k.2
  map_one' := LinearMap.ext fun φ => Subtype.ext (funext fun g => by
    simp [GroundTheory.Automorphic.rightTranslate])
  map_mul' k₁ k₂ := LinearMap.ext fun φ => Subtype.ext (funext fun g => by
    show (φ : AdelicGLn.AdelicGL K n → ℂ) (g * infEmb K n ((k₁ * k₂ : archCompact K n) : archGroup K n)) =
      (φ : AdelicGLn.AdelicGL K n → ℂ) (g * infEmb K n k₁ * infEmb K n k₂)
    rw [Subgroup.coe_mul, map_mul, mul_assoc])
@[simp] theorem coe_finRepKZ (h : AdelicGLn.FiniteAdelicGL K n) (φ : smoothKZ K n) :
    ((finRepKZ K n h φ : smoothKZ K n) : AdelicGLn.AdelicGL K n → ℂ) =
      rightTranslate (finEmb K n h) (φ : AdelicGLn.AdelicGL K n → ℂ) := rfl
@[simp] theorem coe_archCompactRepKZ (k : archCompact K n) (φ : smoothKZ K n) :
    ((archCompactRepKZ K n k φ : smoothKZ K n) : AdelicGLn.AdelicGL K n → ℂ) =
      rightTranslate (infEmb K n k) (φ : AdelicGLn.AdelicGL K n → ℂ) := rfl
theorem archCompactRepKZ_uActionKZ (k : archCompact K n) (u : UEnv K n) (φ : smoothKZ K n) :
    archCompactRepKZ K n k (uActionKZ K n u φ) =
      uActionKZ K n ((isExpLieAlgebra K n).AdU (k : archGroup K n) u) (archCompactRepKZ K n k φ) := by
  apply Subtype.ext
  have := congrArg Subtype.val (uAction_rtInf ((isExpLieAlgebra K n).AdU (k : archGroup K n) u)
    (k : archGroup K n) (toArchSmooth φ))
  rw [IsExpLieAlgebra.AdU_inv_apply] at this
  exact this.symm
theorem exists_linearMap_eval_eq (W : Submodule ℂ (smoothKZ K n)) [FiniteDimensional ℂ W]
    (φ : Module.Dual ℂ (smoothKZ K n)) :
    ∃ (S : Finset (AdelicGLn.AdelicGL K n)) (ψ : (S → ℂ) →ₗ[ℂ] ℂ),
      ∀ w ∈ W, φ w = ψ (fun x => (w : AdelicGLn.AdelicGL K n → ℂ) x) := by
  classical
  set Wf := W.map (smoothKZ K n).subtype
  obtain ⟨S, hS⟩ := exists_finset_eval_eq_zero Wf
  let ev : W →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun w x => ((w : smoothKZ K n) : AdelicGLn.AdelicGL K n → ℂ) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker ev = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    have h0 := hS _ ⟨(w : smoothKZ K n), w.2, rfl⟩ fun x hx => congrFun hw ⟨x, hx⟩
    exact Subtype.ext (Subtype.ext h0)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (K := ℂ) (V := W) (V' := S → ℂ) ev hker
  refine ⟨S, φ ∘ₗ W.subtype ∘ₗ g, fun w hw => ?_⟩
  have : g (ev ⟨w, hw⟩) = ⟨w, hw⟩ := by rw [← LinearMap.comp_apply, hg, LinearMap.id_apply]
  show φ w = φ (W.subtype (g (ev ⟨w, hw⟩)))
  rw [this]
  rfl
theorem continuous_archSlice {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsArchSmooth φ)
    (g : AdelicGLn.AdelicGL K n) : Continuous (archSlice φ g) := by
  letI := (isExpLieAlgebra K n).chartedSpace
  exact (hφ g).continuous
theorem finiteDimensional_span_archCompactRepKZ (v : smoothKZ K n) :
    FiniteDimensional ℂ (Submodule.span ℂ (range fun k : archCompact K n => archCompactRepKZ K n k v)) := by
  set Wf := Submodule.span ℂ (range fun k : (maxCompact : Subgroup (AdelicGLn.AdelicGL K n)) =>
    rightTranslate (k : AdelicGLn.AdelicGL K n) (v : AdelicGLn.AdelicGL K n → ℂ))
  have : FiniteDimensional ℂ Wf := v.2.isKFinite
  set W := Submodule.span ℂ (range fun k : archCompact K n => archCompactRepKZ K n k v)
  have hW : ∀ w : W, ((w : smoothKZ K n) : AdelicGLn.AdelicGL K n → ℂ) ∈ Wf := by
    rintro ⟨w, hw⟩
    refine Submodule.span_induction
      (p := fun w _ => ((w : smoothKZ K n) : AdelicGLn.AdelicGL K n → ℂ) ∈ Wf) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨⟨infEmb K n k, k.2⟩, rfl⟩
    · exact Wf.zero_mem
    · intro x y _ _ hx hy
      exact Wf.add_mem hx hy
    · intro c x _ hx
      exact Wf.smul_mem c hx
  refine FiniteDimensional.of_injective
    (((smoothKZ K n).subtype ∘ₗ W.subtype).codRestrict Wf hW) ?_
  intro x y hxy
  have := congrArg Subtype.val hxy
  exact Subtype.ext (Subtype.ext this)
theorem hasContinuousCoeff_archCompactRepKZ :
    Representation.HasContinuousCoeff (archCompactRepKZ K n) := by
  intro φ v
  have := finiteDimensional_span_archCompactRepKZ v
  obtain ⟨S, ψ, hψ⟩ := exists_linearMap_eval_eq
    (Submodule.span ℂ (range fun k : archCompact K n => archCompactRepKZ K n k v)) φ
  have e : (fun k : archCompact K n => φ (archCompactRepKZ K n k v)) =
      fun k : archCompact K n =>
        ψ (fun x : S => archSlice (v : AdelicGLn.AdelicGL K n → ℂ) x (k : archGroup K n)) :=
    funext fun k => hψ _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [e]
  refine (LinearMap.continuous_of_finiteDimensional ψ).comp (continuous_pi fun x => ?_)
  exact (continuous_archSlice v.2.isSmooth.1 x).comp continuous_subtype_val
theorem hasDerivAt_uActionKZ_ι (X : archLie K n) (v : smoothKZ K n) (x : AdelicGLn.AdelicGL K n) :
    HasDerivAt (fun t : ℝ => (v : AdelicGLn.AdelicGL K n → ℂ)
        (x * infEmb K n ((isExpLieAlgebra K n).expG (t • X))))
      (((uActionKZ K n (UniversalEnvelopingAlgebra.ι ℝ ((isExpLieAlgebra K n).toLie X)) v :
        smoothKZ K n) : AdelicGLn.AdelicGL K n → ℂ) x) 0 := by
  have h := (isExpLieAlgebra K n).hasDerivAt_rightDeriv (v.2.isSmooth.1 x) X 1
  simp only [one_mul] at h
  rw [coe_uActionKZ, uAction_ι_apply]
  exact h
theorem hasDerivAt_archCompactRepKZ (X : archLie K n)
    (hX : ∀ t : ℝ, (isExpLieAlgebra K n).expG (t • X) ∈ archCompact K n)
    (φ : Module.Dual ℂ (smoothKZ K n)) (v : smoothKZ K n) :
    HasDerivAt (fun t : ℝ => φ (archCompactRepKZ K n ⟨(isExpLieAlgebra K n).expG (t • X), hX t⟩ v))
      (φ (uActionKZ K n (UniversalEnvelopingAlgebra.ι ℝ ((isExpLieAlgebra K n).toLie X)) v)) 0 := by
  set W := Submodule.span ℂ (range fun k : archCompact K n => archCompactRepKZ K n k v)
  have : FiniteDimensional ℂ W := finiteDimensional_span_archCompactRepKZ v
  set Xv := uActionKZ K n (UniversalEnvelopingAlgebra.ι ℝ ((isExpLieAlgebra K n).toLie X)) v
  have hmem : Xv ∈ W := by
    have hf : ((Xv : smoothKZ K n) : AdelicGLn.AdelicGL K n → ℂ) ∈ W.map (smoothKZ K n).subtype :=
      mem_of_hasDerivAt (W.map (smoothKZ K n).subtype)
        (c := fun t => ((archCompactRepKZ K n ⟨(isExpLieAlgebra K n).expG (t • X), hX t⟩ v :
          smoothKZ K n) : AdelicGLn.AdelicGL K n → ℂ))
        (fun t => ⟨_, Submodule.subset_span ⟨_, rfl⟩, rfl⟩)
        (hasDerivAt_uActionKZ_ι X v)
    obtain ⟨w, hw, e⟩ := hf
    rwa [show w = Xv from Subtype.ext e] at hw
  obtain ⟨S, ψ, hψ⟩ := exists_linearMap_eval_eq W φ
  have hpi : HasDerivAt (fun t : ℝ => fun x : S => (v : AdelicGLn.AdelicGL K n → ℂ)
      (x * infEmb K n ((isExpLieAlgebra K n).expG (t • X))))
      (fun x : S => ((Xv : smoothKZ K n) : AdelicGLn.AdelicGL K n → ℂ) x) 0 :=
    hasDerivAt_pi.2 fun x => hasDerivAt_uActionKZ_ι X v x
  have hcomp := ((LinearMap.toContinuousLinearMap ψ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hpi
  have e1 : ((LinearMap.toContinuousLinearMap ψ).restrictScalars ℝ)
      (fun x : S => ((Xv : smoothKZ K n) : AdelicGLn.AdelicGL K n → ℂ) x) = φ Xv := by
    rw [hψ _ hmem]
    rfl
  rw [e1] at hcomp
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  exact hψ _ (Submodule.subset_span ⟨_, rfl⟩)
theorem archCompactRepKZ_uActionKZ_ι (k : archCompact K n) (X : archLie K n) (v : smoothKZ K n) :
    archCompactRepKZ K n k
        (uActionKZ K n (UniversalEnvelopingAlgebra.ι ℝ ((isExpLieAlgebra K n).toLie X)) v) =
      uActionKZ K n (UniversalEnvelopingAlgebra.ι ℝ ((isExpLieAlgebra K n).toLie
        ((isExpLieAlgebra K n).Ad (k : archGroup K n) X))) (archCompactRepKZ K n k v) := by
  rw [archCompactRepKZ_uActionKZ, IsExpLieAlgebra.AdU_ι]
  rfl
section GK
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K n) in

def gkModule : (isExpLieAlgebra K n).GKModule (archCompact K n) (smoothKZ K n) where
  ρ :=
    { toFun := fun X => uActionKZ K n (UniversalEnvelopingAlgebra.ι ℝ X)
      map_add' := fun X Y => by rw [map_add, map_add]
      map_smul' := fun r X => by rw [map_smul, map_smul]; rfl
      map_lie' := fun {X Y} => by
        rw [LieHom.map_lie, Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul] }
  σ := archCompactRepKZ K n
  locallyFinite v := finiteDimensional_span_archCompactRepKZ v
  hasContinuousCoeff := hasContinuousCoeff_archCompactRepKZ
  hasDerivAt_coeff X hX φ v := hasDerivAt_archCompactRepKZ X hX φ v
  map_ρ k X v := archCompactRepKZ_uActionKZ_ι k X v
end GK
end AutomorphicForm
end
end GroundTheory.Automorphic


