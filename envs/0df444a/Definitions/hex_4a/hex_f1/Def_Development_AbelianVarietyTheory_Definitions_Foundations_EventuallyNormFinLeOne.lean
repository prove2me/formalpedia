-- Prove2me | Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:25:26.224645+00:00
-- url     : https://prove2.me/theorems/4af124bc-4be7-5bbe-99fb-7f005440fb31
-- title:
--   Eventually Norm Fin Le One
-- statement:
--   Definitions and structural lemmas for Eventually Norm Fin Le One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyNormFinLeOne.lean

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
section Generic
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
def htOf (N : Matrix n n A → ℝ≥0) (g : GL n A) : ℝ≥0 :=
  max 1 (max (N (g : Matrix n n A)) (N ((g⁻¹ : GL n A) : Matrix n n A)))
end Generic
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
section Finite
variable (v : HeightOneSpectrum (𝓞 F))
abbrev FvBar : Type := AlgebraicClosure (Fv F v)
def absBar (x : FvBar F v) : ℝ≥0 := ⟨spectralNorm (Fv F v) (FvBar F v) x, spectralNorm_nonneg x⟩
theorem absBar_mul (x y : FvBar F v) : absBar F v (x * y) = absBar F v x * absBar F v y := by
  let : NontriviallyNormedField (Fv F v) := Valued.toNontriviallyNormedField (Fv F v) (WithZero (Multiplicative ℤ))
  have h := spectralAlgNorm_mul (K := Fv F v) (L := FvBar F v) x y
  exact NNReal.eq h
theorem absBar_add_le (x y : FvBar F v) : absBar F v (x + y) ≤ max (absBar F v x) (absBar F v y) := by
  rw [← NNReal.coe_le_coe, NNReal.coe_max]
  exact isNonarchimedean_spectralNorm x y
theorem absBar_algebraMap (a : Fv F v) : absBar F v (algebraMap (Fv F v) (FvBar F v) a) = ‖a‖₊ := NNReal.eq (spectralNorm_extends a)
theorem absBar_eq_zero {x : FvBar F v} : absBar F v x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have hpos := spectralNorm_zero_lt hx (Algebra.IsAlgebraic.isAlgebraic (R := Fv F v) x)
    rw [← NNReal.coe_eq_zero] at h
    exact hpos.ne' h
  · rintro rfl
    exact NNReal.eq spectralNorm_zero
def valBar : Valuation (FvBar F v) ℝ≥0 where
  toFun := absBar F v
  map_zero' := (absBar_eq_zero F v).2 rfl
  map_one' := by simpa using absBar_algebraMap F v 1
  map_mul' := absBar_mul F v
  map_add_le_max' := absBar_add_le F v
def finEmb (τ : E →ₐ[F] FvBar F v) : Fv F v ⊗[F] E →ₐ[Fv F v] FvBar F v :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) τ fun _ _ => Commute.all _ _
@[simp] theorem finEmb_tmul (τ : E →ₐ[F] FvBar F v) (a : Fv F v) (x : E) :
    finEmb F v τ (a ⊗ₜ[F] x) = algebraMap (Fv F v) (FvBar F v) a * τ x := rfl
def absFin (y : Fv F v ⊗[F] E) : ℝ≥0 :=
  Finset.univ.sup fun τ : E →ₐ[F] FvBar F v => absBar F v (finEmb F v τ y)
theorem absFin_le_iff {y : Fv F v ⊗[F] E} {c : ℝ≥0} :
    absFin F v y ≤ c ↔ ∀ τ : E →ₐ[F] FvBar F v, absBar F v (finEmb F v τ y) ≤ c := by
  simp [absFin, Finset.sup_le_iff]
@[simp] theorem absFin_zero : absFin F v (0 : Fv F v ⊗[F] E) = 0 := le_antisymm ((absFin_le_iff F v).2 fun τ => by
  rw [map_zero, (absBar_eq_zero F v).2 rfl]) (zero_le)
theorem absFin_tmul_one (a : Fv F v) : absFin F v (a ⊗ₜ[F] (1 : E)) = ‖a‖₊ := by
  have : Nonempty (E →ₐ[F] FvBar F v) := ⟨IsAlgClosed.lift⟩
  simp only [absFin, finEmb_tmul, map_one, mul_one, absBar_algebraMap]
  exact Finset.sup_const Finset.univ_nonempty _
@[simp] theorem absFin_one : absFin F v (1 : Fv F v ⊗[F] E) = 1 := by
  rw [Algebra.TensorProduct.one_def, absFin_tmul_one, nnnorm_one]
def normFin {m n : Type} [Fintype m] [Fintype n] (y : Matrix m n (Fv F v ⊗[F] E)) : ℝ≥0 :=
  Finset.univ.sup fun p : m × n => absFin F v (y p.1 p.2)
def htFin {n : Type} [Fintype n] [DecidableEq n] (g : GL n (Fv F v ⊗[F] E)) : ℝ≥0 := htOf (normFin F v) g
end Finite
section Infinite
variable {F} (E) in

abbrev EmbOver (w : InfinitePlace F) : Type := {τ : E →+* ℂ // τ.comp (algebraMap F E) = w.embedding}
variable (w : InfinitePlace F)
instance nonempty_embOver : Nonempty (EmbOver E w) := by
  letI : Algebra F ℂ := w.embedding.toAlgebra
  let τ : E →ₐ[F] ℂ := IsAlgClosed.lift
  exact ⟨⟨τ, RingHom.ext τ.commutes⟩⟩
variable {F w}
def infEmb (τ : EmbOver E w) : w.Completion ⊗[F] E →+* ℂ :=
  letI : Algebra F ℂ := w.embedding.toAlgebra
  (Algebra.TensorProduct.productMap
    ({ InfinitePlace.Completion.extensionEmbedding w with
        commutes' := fun a => InfinitePlace.Completion.extensionEmbedding_coe w ((WithAbs.equiv w.1).symm a) } :
      w.Completion →ₐ[F] ℂ)
    ({ τ.1 with commutes' := fun a => RingHom.congr_fun τ.2 a } : E →ₐ[F] ℂ)).toRingHom
def opNorm {n : Type} [Fintype n] [DecidableEq n] (y : Matrix n n ℂ) : ℝ≥0 :=
  ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) y‖₊
variable (F w)
open Classical in

def normInf {n : Type} [Fintype n] [DecidableEq n] (y : Matrix n n (w.Completion ⊗[F] E)) : ℝ≥0 :=
  Finset.univ.sup fun τ : EmbOver E w => opNorm (y.map (infEmb τ))
def htInf {n : Type} [Fintype n] [DecidableEq n] (g : GL n (w.Completion ⊗[F] E)) : ℝ≥0 := htOf (normInf F w) g
end Infinite
section Global
def evFin (v : HeightOneSpectrum (𝓞 F)) : AF F →ₐ[F] Fv F v := (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F v).comp (sndA F)
def evInf (w : InfinitePlace F) : AF F →ₐ[F] w.Completion := (GlobalTheory.AutFunCompare.evW w).comp (fstA F)
variable (E) in

def compFin (v : HeightOneSpectrum (𝓞 F)) : AF F ⊗[F] E →+* Fv F v ⊗[F] E :=
  (Algebra.TensorProduct.map (evFin F v) (AlgHom.id F E)).toRingHom
variable (E) in

def compInf (w : InfinitePlace F) : AF F ⊗[F] E →+* w.Completion ⊗[F] E :=
  (Algebra.TensorProduct.map (evInf F w) (AlgHom.id F E)).toRingHom
variable {n : Type} [Fintype n] [DecidableEq n]
def heightGL (g : GL n (AF F ⊗[F] E)) : ℝ≥0 :=
  (∏ w, htInf F w (bc (compInf F E w) g)) * ∏ᶠ v, htFin F v (bc (compFin F E v) g)
end Global
end GlobalTheory.AdelicU
end


