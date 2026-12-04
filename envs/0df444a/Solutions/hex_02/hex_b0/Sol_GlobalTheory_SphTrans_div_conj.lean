-- Prove2me | solution 1 for GlobalTheory.SphTrans.div_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:11:16.016655+00:00
-- url     : https://prove2.me/submissions/67465f34-93f7-47f2-a6ea-ae8fd7fe835f

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_5c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentPreservesLatticeHat
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_b6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchingLatticesMatchesSphericalOps
import Theorems.hex_81.hex_d8.Thm_GlobalTheory_HeckeTrans_conj_eq
import Theorems.hex_18.hex_06.Thm_GlobalTheory_HeckeTrans_lat_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
open GlobalTheory GlobalTheory.SphTrans
open GlobalTheory.HeckeTrans
variable {R : Type} [CommRing R] {m n : ℕ}
namespace GlobalTheory.SphTrans
theorem _root_.solution (hr : m = n) {e f : R} {J : Matrix (Fin m) (Fin n) R} {J' : Matrix (Fin n) (Fin m) R}
    {M : Matrix (Fin n) (Fin n) R} {M' : Matrix (Fin m) (Fin m) R} {L : AddSubgroup (Fin n → R)} {L' : AddSubgroup (Fin m → R)}
    (S : AddSubgroup R) (c : ℕ → R) (hef : e * f = e) (h1 : J * J' = 1) (hc : M' * J = J * M)
    (hL : ∀ y, f • y ∈ L ↔ f • J.mulVec y ∈ L') (loc : ∀ y ∈ L, f • y ∈ L) (loc' : ∀ y ∈ L', f • y ∈ L')
    (h : ∃ B : Matrix (Fin n) (Fin n) R, (∀ z : Fin n → R, (∀ i, z i ∈ S) → e • B.mulVec z ∈ L) ∧
      (∀ y ∈ L, ∃ z : Fin n → R, (∀ i, z i ∈ S) ∧ e • y = e • B.mulVec z) ∧
      (∀ y ∈ L, ∃ z : Fin n → R, (∀ i, z i ∈ S) ∧ e • M.mulVec y = e • B.mulVec fun i => c i.1 * z i) ∧
      ∀ z : Fin n → R, (∀ i, z i ∈ S) → ∃ y ∈ L, e • M.mulVec y = e • B.mulVec fun i => c i.1 * z i) :
    ∃ B : Matrix (Fin m) (Fin m) R, (∀ z : Fin m → R, (∀ i, z i ∈ S) → e • B.mulVec z ∈ L') ∧
      (∀ y ∈ L', ∃ z : Fin m → R, (∀ i, z i ∈ S) ∧ e • y = e • B.mulVec z) ∧
      (∀ y ∈ L', ∃ z : Fin m → R, (∀ i, z i ∈ S) ∧ e • M'.mulVec y = e • B.mulVec fun i => c i.1 * z i) ∧
      ∀ z : Fin m → R, (∀ i, z i ∈ S) → ∃ y ∈ L', e • M'.mulVec y = e • B.mulVec fun i => c i.1 * z i := by
  subst hr
  obtain ⟨B, a1, a2, a3, a4⟩ := h
  have hfe : f * e = e := by rw [mul_comm, hef]
  refine ⟨J * B, fun z hz => ?_, fun y hy => ?_, fun y hy => ?_, fun z hz => ?_⟩
  · have := (hL (e • B.mulVec z)).1 (loc _ (a1 z hz))
    rwa [Matrix.mulVec_smul, smul_smul, hfe, Matrix.mulVec_mulVec] at this
  · obtain ⟨z, hz, e2⟩ := a2 _ ((lat_inv h1 hL y).1 (loc' y hy))
    refine ⟨z, hz, ?_⟩
    have := congrArg J.mulVec e2
    rwa [smul_smul, hef, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1,
      Matrix.one_mulVec] at this
  · obtain ⟨z, hz, e2⟩ := a3 _ ((lat_inv h1 hL y).1 (loc' y hy))
    refine ⟨z, hz, ?_⟩
    have := congrArg J.mulVec e2
    rwa [Matrix.mulVec_smul M, smul_smul, hef, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← conj_eq h1 hc] at this
  · obtain ⟨y, hy, e2⟩ := a4 z hz
    refine ⟨_, (hL y).1 (loc y hy), ?_⟩
    have := congrArg J.mulVec e2
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hc] at this
    rw [Matrix.mulVec_smul, smul_smul, hef, Matrix.mulVec_mulVec]
    exact this
end GlobalTheory.SphTrans
