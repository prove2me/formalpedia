-- Prove2me | Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T19:40:04.099075+00:00
-- url     : https://prove2.me/theorems/8c8661f6-f2c5-5310-ae97-938e4fbc0638
-- title:
--   Linear Independent Smul Of Ne Zero
-- statement:
--   Definitions and structural lemmas for Linear Independent Smul Of Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Theorems.hex_c5.hex_70.Thm_Formalism_CyclotomicNorms_PrismSpan_comm
import Theorems.hex_3e.hex_34.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_succ_succ
import Theorems.hex_22.hex_fd.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_succ_zero
import Theorems.hex_4a.hex_bf.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_zero_succ
import Theorems.hex_b2.hex_3c.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_zero_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_succ_succ
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_succ_zero
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_zero_succ
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_zero_zero
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
namespace Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
section GT
open Formalism.CyclotomicNorms (vl)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
end GT
section Cons
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn)
open scoped TensorProduct
variable {D : Formalism.BasicNotions.D7} {N : Formalism.BasicNotions.NData D.R D.host D.what₂}
  {X : Formalism.BasicNotions.NTw D.R D.host D.what₂ D.LL0 N} {Y : Formalism.BasicNotions.NExp D.R D.host D.what₂ D.LL0 N X}
end Cons
section Open
open Formalism.MainNotions.BlochKatoReduction.Gen (SetHyp PsiOk partAT partC partD)
variable (D : Formalism.BasicNotions.D7) (bkP : Formalism.MainNotions.BlochKatoReduction.BK D) (N0 : D.ntw.Tw → ℕ)
def AdmR : Prop :=
  adm1 D bkP N0 ∧ adm2 D bkP N0 ∧ adm6 D ∧ adm7 D ∧ adm8 D N0 ∧ adm9 D ∧ adm10 D ∧ adm11 D ∧ adm12 D ∧
    adm13 D
def CurveIdealTorusProperties : Prop :=
  ∀ i, D.ntw.NonzeroIndexPlace i → SetHyp (Formalism.MainNotions.BlochKatoReduction.pin bkP) i → ∀ eps' : ℝ, 0 < eps' → ∀ F : RFam D.nexp i,
    (∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool, RHyp D.nexp i F j b) →
    ∀ A0 : Finset (Formalism.BasicNotions.PlE D.host),
    ∃ (Q : Finset (Formalism.BasicNotions.PlE D.host)) (k' : ℕ) (ψ' : D.ntw.RCG i Q →* (D.ntw.Ok i k')ˣ),
      PsiOk i A0 Q k' ψ' ∧ partAT (Formalism.MainNotions.BlochKatoReduction.pin bkP) i Q k' ψ' eps' ∧
      partBR D.nexp i F Q k' ψ' eps' ∧ partC N0 i Q k' ψ' eps' ∧ partD i Q k' ψ' eps'
end Open
section Lattice
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO TwOK T3 IsLatIn sIdx specU)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
open scoped TensorProduct
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
def FrobEx (N : NData D.R D.host D.what₂) : Prop :=
  ∀ P : PlE D.host, ∃ σ : G D.host.E N.Om, IsFrob (N.plOm.1 P) (normV P) σ
def AdmQ (i : X.Tw) (Q : Finset (PlE D.host)) (M : ℕ) : Prop :=
  (∀ P ∈ Q, IsSplitPl D.host P) ∧ Disjoint Q (X.S0 i) ∧ ConjCl Q ∧ DelOn Y i Q M ∧ Formalism.MainNotions.IntegralHeckeForms.ClsQ (D := D) Q
structure Pack (i : X.Tw) (j : ℕ) (b : Bool) where
  B : Submodule (X.O i) (Y.Fm i j b)
  A : Module.End (X.O i) (Y.Fm i j b)
  S : Finset (Y.Dat i j b)
  c : ℕ
  fg : B.FG
  hkB : ∀ k P, HkIdx i k P → B.map (hkO Y i j b k P) ≤ B
  comm : ∀ k P, HkIdx i k P → A ∘ₗ hkO Y i j b k P = hkO Y i j b k P ∘ₗ A
  li : LinearIndependent (X.O i) (fun a : ↥S => A (Y.th i j b a))
  spn : Submodule.span (FractionRing (X.O i)) ((fun a => A (Y.th i j b a)) '' ↑S) =
    Submodule.span (FractionRing (X.O i)) (B : Set (Y.Fm i j b))
  t2 : ∀ Q M, AdmQ Y i Q M → ∀ a ∈ S, Disjoint Q (Y.lev i j b a) →
    ((X.l i : X.O i) ^ c) • (A.rTensor (LamO X i Q M)) (Y.thU i j b Q M a) ∈
      LinearMap.range (B.subtype.rTensor (LamO X i Q M))
  t3 : T3 Y i j b B
variable {Y} {i : X.Tw} {j : ℕ} {b : Bool} (p : Pack Y i j b)
def Pack.Th : Submodule (X.O i) (Y.Fm i j b) :=
  Submodule.span (X.O i) ((fun a => p.A (Y.th i j b a)) '' ↑p.S)
def Pack.y (Q : Finset (PlE D.host)) (M k : ℕ)
    (χ : Multiplicative (DelQM D.host (X.l i) Q M) →* (X.Ok i k)ˣ) (a : Y.Dat i j b) :
    X.Ok i k ⊗[X.O i] Y.Fm i j b :=
  (p.A.baseChange (X.Ok i k)) (specU Y i j b Q M k χ (Y.thU i j b Q M a))
def Pack.Yl (Q : Finset (PlE D.host)) (M k : ℕ)
    (χ : Multiplicative (DelQM D.host (X.l i) Q M) →* (X.Ok i k)ˣ) :
    Submodule (X.Ok i k) (X.Ok i k ⊗[X.O i] Y.Fm i j b) :=
  Submodule.span (X.Ok i k) (p.y Q M k χ '' ↑p.S)
def Pack.VKk (k : ℕ) : Submodule (X.Ok i k) (X.Ok i k ⊗[X.O i] Y.Fm i j b) :=
  ((Submodule.span (FractionRing (X.O i)) (p.B : Set (Y.Fm i j b))).restrictScalars (X.O i)).baseChange
    (X.Ok i k)
def Pack.v : ℝ := sIdx (X.l i) p.B p.Th + (p.c : ℝ) * p.S.card
def Pack.Main : Prop :=
  ∃ f : ∀ Q M, LamO X i Q M, 0 ≤ p.v ∧
    (∀ A0 : Finset (PlE D.host), (∀ a ∈ p.S, Y.lev i j b a ⊆ A0) → Good Y i A0 f p.v) ∧
    ∀ (Q : Finset (PlE D.host)) (M k : ℕ) (χ : Multiplicative (DelQM D.host (X.l i) Q M) →* (X.Ok i k)ˣ),
      evA i Q M k χ (f Q M) ≠ 0 →
      IsLatIn (p.Yl Q M k χ) (p.VKk k) ∧
      sIdx (X.l i) (p.B.baseChange (X.Ok i k)) (p.Yl Q M k χ) =
        nval (X.Ok i k) (X.l i) (evA i Q M k χ (f Q M)) - (p.c : ℝ) * p.S.card
end Lattice
section Asm0
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO TwOK T3 IsLatIn sIdx specU)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
open scoped TensorProduct
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} {Y : NExp D.R D.host D.what₂ D.LL0 N X}
theorem admissible_empty_places (i : X.Tw) (M : ℕ) : AdmQ Y i ∅ M :=
  ⟨by simp, by simp, fun P hP => by simp at hP, fun P hP => by simp at hP, fun P hP => by simp at hP⟩
end Asm0
section Chain
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO)
open scoped TensorProduct
variable {D : Formalism.BasicNotions.D7}
variable {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (Y : NExp D.R D.host D.what₂ D.LL0 N X)
variable {Y}
end Chain
section CrdAll
open scoped TensorProduct
section Coord
variable {O Fm : Type} [CommRing O] [AddCommGroup Fm] [Module O Fm]
def IntIn (B : Submodule O Fm) (Λ : Type) [CommRing Λ] [Algebra O Λ] (w : Fm ⊗[O] Λ) : Prop :=
  w ∈ LinearMap.range (B.subtype.rTensor Λ)
variable {B : Submodule O Fm} {d : ℕ} (β : Module.Basis (Fin d) O B)
  (Λ : Type) [CommRing Λ] [Algebra O Λ]
def crdB : (B ⊗[O] Λ) →ₗ[O] (Fin d → Λ) :=
  LinearMap.pi fun t => (TensorProduct.lid O Λ).toLinearMap ∘ₗ (β.coord t).rTensor Λ
open Classical in

def crd (w : Fm ⊗[O] Λ) : Fin d → Λ :=
  if h : IntIn B Λ w then crdB β Λ h.choose else 0
variable {Λ}
theorem IntIn.add {w w' : Fm ⊗[O] Λ} (h : IntIn B Λ w) (h' : IntIn B Λ w') : IntIn B Λ (w + w') :=
  Submodule.add_mem _ h h'
theorem IntIn.smul (c : O) {w : Fm ⊗[O] Λ} (h : IntIn B Λ w) : IntIn B Λ (c • w) :=
  Submodule.smul_mem _ c h
theorem IntIn.zero : IntIn B Λ (0 : Fm ⊗[O] Λ) := Submodule.zero_mem _
def matB (T : Module.End O Fm) (hT : B.map T ≤ B) : Matrix (Fin d) (Fin d) O :=
  LinearMap.toMatrix β β (T.restrict fun x hx => hT ⟨x, hx, rfl⟩)
end Coord
section Free
open Formalism.IrreducibleCountingLemmas.TW (relLen)
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
variable {R W : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [AddCommGroup W] [Module R W]
variable {d : ℕ} {e : Fin d → W}
def vecOf (e : Fin d → W) (Mx : Matrix (Fin d) (Fin d) R) (a : Fin d) : W := ∑ t, Mx t a • e t
end Free
section BaseCh
variable {O Fm : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup Fm] [Module O Fm]
  {B : Submodule O Fm} {d : ℕ} (β : Module.Basis (Fin d) O B)
  (R' : Type) [CommRing R'] [IsDomain R'] [Algebra O R']
end BaseCh
section Det
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
variable {O Fm : Type} [CommRing O] [AddCommGroup Fm] [Module O Fm]
  {B : Submodule O Fm} {d : ℕ} (β : Module.Basis (Fin d) O B)
def mxOf (Λ : Type) [CommRing Λ] [Algebra O Λ] (w : Fin d → Fm ⊗[O] Λ) : Matrix (Fin d) (Fin d) Λ :=
  Matrix.of fun t a => crd β Λ (w a) t
variable {Λ : Type} [CommRing Λ] [Algebra O Λ] [Module.Flat O Λ]
end Det
section Det2
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
variable {O Fm : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup Fm] [Module O Fm]
  {B : Submodule O Fm} {d : ℕ} (β : Module.Basis (Fin d) O B)
def mxB (x : Fin d → Fm) (hx : ∀ a, x a ∈ B) : Matrix (Fin d) (Fin d) O :=
  Matrix.of fun t a => β.repr ⟨x a, hx a⟩ t
end Det2
end CrdAll
section Alg
open Polynomial
def Pmat {O Λ : Type} [CommRing O] [CommRing Λ] [Algebra O Λ] {d : ℕ} (r : ℕ) (c : ℕ → O)
    (T : ℕ → Matrix (Fin d) (Fin d) O) (u : Λ) : Matrix (Fin d) (Fin d) Λ :=
  1 + ∑ k ∈ Finset.Icc 1 r, (algebraMap O Λ (c k) * u ^ k) • (T k).map (algebraMap O Λ)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAlgClosed (IsLocalRing.ResidueField O)]
end Alg
section Asm1
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO TwOK T3 IsLatIn sIdx specU)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
open scoped TensorProduct
open Classical
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} {Y : NExp D.R D.host D.what₂ D.LL0 N X}
  {i : X.Tw} {j : ℕ} {b : Bool} (p : Pack Y i j b)
def Pack.w (Q : Finset (PlE D.host)) (M : ℕ) (a : Y.Dat i j b) : Y.Fm i j b ⊗[X.O i] LamO X i Q M :=
  ((X.l i : X.O i) ^ p.c) • (p.A.rTensor (LamO X i Q M)) (Y.thU i j b Q M a)
def Pack.IntQ (Q : Finset (PlE D.host)) (M : ℕ) : Prop :=
  ∀ a ∈ p.S, IntIn p.B (LamO X i Q M) (p.w Q M a)
def Pack.Tk (_p : Pack Y i j b) (P : PlE D.host) (k : ℕ) : Module.End (X.O i) (Y.Fm i j b) :=
  if HkIdx i k P then hkO Y i j b k P else 0
theorem Pack.Tk_stable (P : PlE D.host) (k : ℕ) : p.B.map (p.Tk P k) ≤ p.B := by
  unfold Pack.Tk
  split_ifs with h
  · exact p.hkB k P h
  · rintro _ ⟨x, _, rfl⟩
    simp
def ck (X : NTw D.R D.host D.what₂ D.LL0 N) (i : X.Tw) (P : PlE D.host) (k : ℕ) : X.O i :=
  (-1 : X.O i) ^ k * ((normV P : ℕ) : X.O i) ^ (k * (k - 1) / 2)
variable {n : ℕ} (β : Module.Basis (Fin n) (X.O i) p.B)
def Pack.Pm (Λ : Type) [CommRing Λ] [Algebra (X.O i) Λ] (P : PlE D.host) (u : Λ) : Matrix (Fin n) (Fin n) Λ :=
  Pmat D.R.r (ck X i P) (fun k => matB β (p.Tk P k) (p.Tk_stable P k)) u
abbrev Op (N : NData D.R D.host D.what₂) : Type := PlE D.host × ℤ × G D.host.E N.Om
def gam (Y : NExp D.R D.host D.what₂ D.LL0 N X) (i : X.Tw) (Q : Finset (PlE D.host)) (M : ℕ) (o : Op N) :
    DelQM D.host (X.l i) Q M :=
  o.2.1 • Multiplicative.toAdd (Y.delU i Q M o.2.2)
variable (es : Fin n ≃ ↥p.S)
def Pack.f (Q : Finset (PlE D.host)) (M : ℕ) : LamO X i Q M :=
  if p.IntQ Q M then (mxOf β (LamO X i Q M) fun a' => p.w Q M (es a')).det else 0
end Asm1
section K4
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO TwOK T3 IsLatIn sIdx specU)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
open scoped TensorProduct
open Classical
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} {Y : NExp D.R D.host D.what₂ D.LL0 N X}
  {i : X.Tw} {j : ℕ} {b : Bool} (p : Pack Y i j b)
variable {n : ℕ} (β : Module.Basis (Fin n) (X.O i) p.B)
end K4
section Asm2
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO TwOK T3 IsLatIn sIdx specU)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
open scoped TensorProduct
open Classical
theorem mem_of_intIn_tmul_one {O Fm Λ : Type} [CommRing O] [AddCommGroup Fm] [Module O Fm] [CommRing Λ]
    [Algebra O Λ] {B : Submodule O Fm} (φ : Λ →ₐ[O] O) {x : Fm} (h : IntIn B Λ (x ⊗ₜ[O] (1 : Λ))) : x ∈ B := by
  obtain ⟨W, hW⟩ := h
  let ρ : Fm ⊗[O] Λ →ₗ[O] Fm := (TensorProduct.rid O Fm).toLinearMap ∘ₗ φ.toLinearMap.lTensor Fm
  have h1 : ρ (x ⊗ₜ[O] (1 : Λ)) = x := by simp [ρ]
  have h2 : ∀ W : B ⊗[O] Λ, ρ (B.subtype.rTensor Λ W) ∈ B := by
    intro W
    induction W using TensorProduct.induction_on with
    | zero => simp
    | tmul y lam =>
      have : ρ (B.subtype.rTensor Λ (y ⊗ₜ lam)) = φ lam • (y : Fm) := by simp [ρ]
      rw [this]
      exact B.smul_mem _ y.2
    | add a b ha hb => rw [map_add, map_add]; exact B.add_mem ha hb
  rw [← h1, ← hW]
  exact h2 W
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} {Y : NExp D.R D.host D.what₂ D.LL0 N X}
  {i : X.Tw} {j : ℕ} {b : Bool} (p : Pack Y i j b)
variable {n : ℕ} (β : Module.Basis (Fin n) (X.O i) p.B) (es : Fin n ≃ ↥p.S)
def Pack.x (a : Y.Dat i j b) : Y.Fm i j b := ((X.l i : X.O i) ^ p.c) • p.A (Y.th i j b a)
theorem Pack.w_empty (h12 : AugmentationCompatibility Y) (hi : X.NonzeroIndexPlace i) (hj : j ∈ Finset.Icc 1 D.R.m) (M : ℕ) (a : Y.Dat i j b) :
    p.w ∅ M a = p.x a ⊗ₜ[X.O i] (1 : LamO X i ∅ M) := by
  unfold Pack.w Pack.x
  rw [((h12 i hi M).2 j hj b).1 a, LinearMap.rTensor_tmul, TensorProduct.smul_tmul']
theorem Pack.x_mem (h12 : AugmentationCompatibility Y) (hi : X.NonzeroIndexPlace i) (hj : j ∈ Finset.Icc 1 D.R.m) (a : Y.Dat i j b) (ha : a ∈ p.S) : p.x a ∈ p.B := by
  refine mem_of_intIn_tmul_one (augA i ∅ 0) ?_
  rw [← p.w_empty h12 hi hj]
  exact p.t2 ∅ 0 (admissible_empty_places i 0) a ha (Finset.disjoint_empty_left _)
end Asm2
section Asm3
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO TwOK T3 IsLatIn sIdx specU)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
open scoped TensorProduct
open Classical
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} {Y : NExp D.R D.host D.what₂ D.LL0 N X}
  {i : X.Tw} {j : ℕ} {b : Bool} (p : Pack Y i j b) {n : ℕ} (β : Module.Basis (Fin n) (X.O i) p.B)
  (es : Fin n ≃ ↥p.S)
end Asm3
section Fin
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO TwOK T3 IsLatIn sIdx specU)
open Formalism.MainNotions.BlochKatoReduction.Gen (psiAt nval SetHyp PsiOk partA partAT partC partD)
open scoped TensorProduct
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} {Y : NExp D.R D.host D.what₂ D.LL0 N X}
abbrev JB (D : Formalism.BasicNotions.D7) : Type := ↥(Finset.Icc 1 D.R.m) × Bool
def packR {i : X.Tw} (F : RFam Y i) (j : ℕ) (b : Bool) (h : RHyp Y i F j b) : Pack Y i j b where
  B := F.B j b
  A := F.A j b
  S := F.S j b
  c := h.2.2.2.2.2.2.2.2.1.choose
  fg := h.1
  hkB := h.2.1
  comm := h.2.2.2.1
  li := h.2.2.2.2.2.1
  spn := by
    rw [← Submodule.span_span_of_tower (X.O i) (FractionRing (X.O i)), h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1]
    rfl
  t2 := fun Q M hQ a ha hd => h.2.2.2.2.2.2.2.2.1.choose_spec Q M hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2.1 a ha hd
  t3 := h.2.2.2.2.2.2.2.2.2.1
def packAB {i : X.Tw} (F : Formalism.MainNotions.IntegralHeckeForms.RFam Y i) (j : ℕ) (b : Bool) (h : Formalism.MainNotions.IntegralHeckeForms.ABHyp Y i F j b) :
    Pack Y i j b where
  B := F.B j b
  A := F.A j b
  S := F.S j b
  c := h.2.2.2.2.2.2.2.2.2.2.1.choose
  fg := h.2.2.2.1.1
  hkB := h.2.2.2.2.2.1
  comm := h.2.2.2.2.2.2.2.2.2.1
  li := h.2.2.2.2.2.2.1
  spn := h.2.2.2.2.2.2.2.1
  t2 := by
    intro Q M hQ a ha hd
    obtain ⟨w, hw⟩ := h.2.2.2.2.2.2.2.2.2.2.1.choose_spec Q M hQ.1 hQ.2.2.2.2 hQ.2.1 a ha hd
    let A' : ↥(F.Ball j b) →ₗ[X.O i] ↥(F.B j b) :=
      ((F.A j b).domRestrict (F.Ball j b)).codRestrict (F.B j b)
        (fun x => h.2.2.2.2.1 ⟨x, x.2, rfl⟩)
    refine ⟨A'.rTensor _ w, ?_⟩
    rw [← map_smul, ← hw, ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply]
    rfl
  t3 := h.2.2.2.2.2.2.2.2.2.2.2
end Fin
section Asm4
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} {Y : NExp D.R D.host D.what₂ D.LL0 N X}
  {i : X.Tw} {j : ℕ} {b : Bool} (p : Pack Y i j b)
end Asm4
section FrobAll
section Frob
open Polynomial
end Frob
section Frob2
open Polynomial
variable {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω] (A : ValuationSubring Ω)
end Frob2
section Frob3
open Polynomial Pointwise
variable {R F Ω : Type} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  [Field Ω] [Algebra F Ω] [Algebra R Ω] [IsScalarTower R F Ω]
@[reducible] def actB (R F Ω : Type) [CommRing R] [Field F] [Algebra R F] [Field Ω] [Algebra F Ω] [Algebra R Ω]
    [IsScalarTower R F Ω] : MulSemiringAction (Ω ≃ₐ[F] Ω) (integralClosure R Ω) where
  smul g b := ⟨g b, (b.2 : IsIntegral R (b : Ω)).map (g.toAlgHom.restrictScalars R)⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl
  smul_zero g := Subtype.ext (map_zero g)
  smul_add g _ _ := Subtype.ext (map_add g _ _)
  smul_one g := Subtype.ext (map_one g)
  smul_mul g _ _ := Subtype.ext (map_mul g _ _)
end Frob3
section Frob4
open Polynomial Pointwise
variable {R F Ω : Type} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  [Field Ω] [Algebra F Ω] [Algebra R Ω] [IsScalarTower R F Ω]
end Frob4
section Frob5
open NumberField IsDedekindDomain
end Frob5
end FrobAll
section Final
open Formalism.BasicNotions
end Final
end Formalism.MainNotions.LatticeVariant
end


