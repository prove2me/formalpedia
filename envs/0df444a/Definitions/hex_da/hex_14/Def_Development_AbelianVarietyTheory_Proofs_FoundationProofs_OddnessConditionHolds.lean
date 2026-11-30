-- Prove2me | Definitions.hex_da.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddnessConditionHolds
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddnessConditionHolds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T23:25:52.342338+00:00
-- url     : https://prove2.me/theorems/da141d10-e289-5d07-9235-1e40f7b152fc
-- title:
--   Oddness Condition Holds
-- statement:
--   Definitions and structural lemmas for Oddness Condition Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OddnessConditionHolds.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmFiniteAdeleIntegralSeparatedComplete
import Definitions.hex_41.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationVacuumSignInertPlacesStatement
import Definitions.hex_f6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitaryStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorConjHeisenbergMovedLatticeStatement
import Definitions.hex_5a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeAgreeOfTrivialAtPrimeStatement
import Definitions.hex_c5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OneSubSmulPeirceCut
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_62.hex_12.Thm_GlobalTheory_NbVec_IntE_add
import Theorems.hex_c3.hex_e3.Thm_GlobalTheory_NormSum_VacMove_zeroAt_mul
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.PeirceDecompositionCut.peirceProjection_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
namespace GlobalTheory.VacuumScalar
section Groups
variable {G : Type} [AddCommGroup G]
def Nr (q : ℕ) (B C : AddSubgroup G) : Prop := ∀ x ∈ B, ∃ m : ℕ, Nat.Coprime m q ∧ m • x ∈ C
end Groups
section Cut
variable {R : Type} [CommRing R]
def cut {A : Type} [Ring A] [Algebra R A] (e : R) (he : e * e = e) : A →* A := GlobalTheory.PeirceDecompositionCut.peirceCut A e he
theorem cut_apply {A : Type} [Ring A] [Algebra R A] (e : R) (he : e * e = e) (a : A) :
    cut e he a = e • a + (1 - e) • 1 := rfl
theorem compl_idem {e : R} (he : e * e = e) : (1 - e) * (1 - e) = 1 - e := by
  linear_combination he
theorem cut_unitary {n : Type} [Fintype n] [DecidableEq n] (σ : R →+* R) (e : R) (he : e * e = e) (hs : σ e = e)
    (M : Matrix n n R) (h : (M.map σ).transpose * M = 1) :
    ((cut e he M).map σ).transpose * cut e he M = 1 := by
  have h := congrArg (cut e he) h
  rw [map_mul, map_one] at h
  refine Eq.trans ?_ h
  congr 1
  ext i j
  simp [cut_apply, hs, Matrix.one_apply, eq_comm, apply_ite σ]
end Cut
section Theta
variable {D : D7} {T : Tor D} {N N' : ℕ}
def Wl (T : Tor D) (x : VC D N N') : Module.End ℂ (VC D N N' → ℂ) where
  toFun := Wd D T x
  map_add' F G := by funext z; simp only [Wd, U, Pi.add_apply]; ring
  map_smul' a F := by funext z; simp only [Wd, U, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
theorem Wl_apply (x : VC D N N') (F : VC D N N' → ℂ) : Wl T x F = Wd D T x F := rfl
end Theta
section Scalar
end Scalar
section Adeles
open GlobalTheory.NormSum.VacMove
variable {D : D7}
def vanish (D : D7) (q : ℕ) (hq : q.Prime) : Ideal (AE D) where
  carrier := {x | ZeroAt D q x}
  zero_mem' := fun k => ⟨1, one_pos, by simp, 0, zero_mem _, by simp⟩
  add_mem' := by
    intro x y hx hy k
    obtain ⟨m, hm, hc, s, hs, h⟩ := hx k
    obtain ⟨m', hm', hc', s', hs', h'⟩ := hy k
    refine ⟨m * m', Nat.mul_pos hm hm', Nat.Coprime.mul_left hc hc', m' * s + m * s',
      add_mem (mul_mem (natCast_mem _ _) hs) (mul_mem (natCast_mem _ _) hs'), ?_⟩
    push_cast
    linear_combination (m' : AE D) * h + (m : AE D) * h'
  smul_mem' := fun c x hx => by
    have := zeroAt_mul D hq hx c
    rwa [mul_comm] at this
def cutG {N : ℕ} (e : AE D) (he : e * e = e) (hs : sgA D e = e) (g : GA D N) : GA D N :=
  ⟨Units.map (cut e he) (g : GL (Fin N) (AE D)),
    (PtsMem.mem_GA D _).2 (cut_unitary (sgA D) e he hs _ ((PtsMem.mem_GA D _).1 g.2))⟩
theorem compl_fixed {e : AE D} (hs : sgA D e = e) : sgA D (1 - e) = 1 - e := by rw [map_sub, map_one, hs]
end Adeles
section Core
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ}
def TTs (T : Tor D) (N N' : ℕ) : Submodule ℂ (VC D N N' → ℂ) where
  carrier := TT D T N N'
  zero_mem' := ⟨differentiable_const 0, 1, one_pos, fun x _ => map_zero (Wl T _)⟩
  add_mem' := by
    rintro F G ⟨hF, m, hm, h⟩ ⟨hG, m', hm', h'⟩
    refine ⟨hF.add hG, m * m', Nat.mul_pos hm hm', fun x hx => ?_⟩
    have a := h _ (AddSubgroup.nsmul_mem _ hx m')
    have b := h' _ (AddSubgroup.nsmul_mem _ hx m)
    rw [smul_smul] at a b
    rw [mul_comm] at b
    rw [← Wl_apply, map_add, Wl_apply, Wl_apply, a, b]
  smul_mem' := by
    rintro c F ⟨hF, m, hm, h⟩
    refine ⟨hF.const_smul c, m, hm, fun x hx => ?_⟩
    rw [← Wl_apply, map_smul, Wl_apply, h x hx]
def OmL {e0 : VC D N N' → ℂ} (W : WeilO D cc δ N N' e0) (g : GA D N) (g' : GA D N') :
    TTs (tor0 D cc δ) N N' →ₗ[ℂ] (VC D N N' → ℂ) where
  toFun F := W.Om g g' F
  map_add' F G := W.add g g' F F.2 G G.2
  map_smul' a F := W.smul g g' a F F.2
end Core
section Main
open GlobalTheory.NormSum.VacMove
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ}
def UnitAt {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (c : ℂ) : Prop := c ∈ Qbar ∧ ‖lamC lam c‖ = 1
end Main
end GlobalTheory.VacuumScalar


