-- Prove2me | Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T05:54:45.255729+00:00
-- url     : https://prove2.me/theorems/f471bb5f-a95a-425b-8003-eedba9b8c76c
-- title:
--   Finite Intertwining
-- statement:
--   Definitions and structural lemmas for Finite Intertwining, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/FiniteIntertwining.lean

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_74.hex_95.Thm_Formalism_BasicNotions_factSqActMul
import Theorems.hex_51.hex_5f.Thm_Formalism_BasicNotions_factSqStable
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis
import Theorems.hex_d2.hex_c4.Thm_Formalism_GradedWeylDivisibility_sSIdxFinite
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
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
open MvPolynomial Formalism.BasicNotions
open Formalism.MainNotions.PrimeDegreeVariant (embGL Interlace)
open scoped DirectSum
noncomputable section
namespace GlobalTheory.Branching
def sqRep (R : Type) [CommRing R] (N : ℕ) (lam : DomWeight N) :
    Representation R (GL (Fin N) R) (nablaSq R N lam) where
  toFun g :=
    { toFun := fun f => ⟨sqAct R N lam g f, (factSqStable R N lam g).1 f f.2⟩
      map_add' := fun f f' => Subtype.ext (by simp [sqAct])
      map_smul' := fun c f => Subtype.ext (by simp [sqAct, smul_comm c]) }
  map_one' := by
    ext1 f
    apply Subtype.ext
    have h : Formalism.GradedWeylDivisibility.rowAct R (n := N) (1 : Matrix (Fin N) (Fin N) R) = AlgHom.id R _ := by
      apply MvPolynomial.algHom_ext
      intro v
      simp only [Formalism.GradedWeylDivisibility.rowAct, aeval_X, Matrix.one_apply, AlgHom.id_apply]
      rw [Finset.sum_eq_single v.1]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    simp [sqAct, detPow, h]
  map_mul' g g' := by
    ext1 f
    apply Subtype.ext
    exact (factSqActMul R N lam g g' f).1
@[simp] theorem sqRep_coe (R : Type) [CommRing R] (N : ℕ) (lam : DomWeight N) (g : GL (Fin N) R)
    (f : nablaSq R N lam) :
    (sqRep R N lam g f : MvPolynomial (Fin N × Fin N) R) = sqAct R N lam g f := rfl
instance finite_nablaSq (K : Type) [Field K] (N : ℕ) (lam : DomWeight N) :
    FiniteDimensional K (nablaSq K N lam) := by
  obtain ⟨b, ⟨-, hb, -⟩, -⟩ := Formalism.GradedWeylDivisibility.sSBasis K N N lam.natW
  have : Finite (Formalism.GradedWeylDivisibility.ssIdx N N lam.natW) := (Formalism.GradedWeylDivisibility.sSIdxFinite N N _).to_subtype
  unfold nablaSq
  rw [← hb]
  exact FiniteDimensional.span_of_finite K (Set.finite_range b)
instance nontrivial_nablaSq (K : Type) [Field K] (N : ℕ) (lam : DomWeight N) :
    Nontrivial (nablaSq K N lam) := by
  have ha : Antitone lam.natW := fun i j hij => by
    have := lam.anti hij
    simp only [DomWeight.natW]
    omega
  refine ⟨⟨⟨_, Formalism.GradedWeylDivisibility.hwMem K N N le_rfl _ ha⟩, 0, fun h => ?_⟩⟩
  exact Formalism.GradedWeylDivisibility.hwNe K N N le_rfl lam.natW (congrArg Subtype.val h)
def unitaryIncl (n : ℕ) : Matrix.unitaryGroup (Fin n) ℂ →* GL (Fin n) ℂ := Unitary.toUnits
@[simp] theorem unitaryIncl_coe (n : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ) :
    (unitaryIncl n u : Matrix (Fin n) (Fin n) ℂ) = u := rfl
abbrev Below {n N : ℕ} (h : n + 1 = N) (lam : DomWeight N) : Type :=
  {mu : DomWeight n // Interlace h lam mu}
instance finite_below {n N : ℕ} (h : n + 1 = N) (lam : DomWeight N) : Finite (Below h lam) := by
  let F : Below h lam → ∀ i : Fin n,
      Finset.Icc (lam.w ⟨i.1 + 1, by omega⟩) (lam.w ⟨i.1, by omega⟩) :=
    fun mu i => ⟨mu.1.w i, Finset.mem_Icc.2 ⟨(mu.2 i).2, (mu.2 i).1⟩⟩
  refine Finite.of_injective F fun mu nu e => ?_
  obtain ⟨⟨w, hw⟩, h1⟩ := mu
  obtain ⟨⟨w', hw'⟩, h2⟩ := nu
  have : w = w' := funext fun i => congrArg Subtype.val (congrFun e i)
  subst this
  rfl
section Along
variable {H : Type} [Group H] {n N : ℕ} (ι : H →* GL (Fin n) ℂ) (h : n + 1 = N)
def smallRep (mu : DomWeight n) : Representation ℂ H (nablaSq ℂ n mu) := (sqRep ℂ n mu).comp ι
def resRep (lam : DomWeight N) : Representation ℂ H (nablaSq ℂ N lam) :=
  (sqRep ℂ N lam).comp ((embGL ℂ n N h).comp ι)
def sumRep (lam : DomWeight N) : Representation ℂ H (⨁ mu : Below h lam, nablaSq ℂ n mu.1) :=
  Representation.directSum fun mu : Below h lam => smallRep ι mu.1
def mult (lam : DomWeight N) (mu : DomWeight n) : ℕ :=
  Module.finrank ℂ ((smallRep ι mu).IntertwiningMap (resRep ι h lam))
instance finite_intertwining (lam : DomWeight N) (mu : DomWeight n) :
    FiniteDimensional ℂ ((smallRep ι mu).IntertwiningMap (resRep ι h lam)) := by
  let L : (smallRep ι mu).IntertwiningMap (resRep ι h lam) →ₗ[ℂ] (nablaSq ℂ n mu →ₗ[ℂ] nablaSq ℂ N lam) :=
    { toFun := fun f => f.toLinearMap, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective L fun _ _ e => Representation.IntertwiningMap.ext e
def BranchesAlong (lam : DomWeight N) : Prop :=
  Nonempty ((sumRep ι h lam).Equiv (resRep ι h lam)) ∧
    ∀ mu : DomWeight n, (Interlace h lam mu → mult ι h lam mu = 1) ∧ (¬ Interlace h lam mu → mult ι h lam mu = 0)
end Along
end GlobalTheory.Branching
namespace GlobalTheory.Published
open GlobalTheory.Branching
def WeylBranching : Prop :=
  ∀ (n N : ℕ) (h : n + 1 = N), 1 ≤ n → ∀ lam : DomWeight N,
    BranchesAlong (MonoidHom.id (GL (Fin n) ℂ)) h lam ∧ BranchesAlong (unitaryIncl n) h lam
end GlobalTheory.Published


