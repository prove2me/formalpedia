-- Prove2me | Definitions.hex_4c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerChainMatricesWithNormBounds
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerChainMatricesWithNormBounds
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:09:16.13526+00:00
-- url     : https://prove2.me/theorems/4c4625c0-f33b-5fa1-ba93-fd3e6362cc8d
-- title:
--   Ker Chain Matrices With Norm Bounds
-- statement:
--   Definitions and structural lemmas for Ker Chain Matrices With Norm Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerChainMatricesWithNormBounds.lean

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_9f.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCbData
import Definitions.hex_80.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpNormAtPairingSqLeOfValueBoundStatement
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
noncomputable section
namespace GlobalTheory.DefRowsChain
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
def bund (Dc : DefCols Df) (u : Dc.Mem) (Q : KerChain K) (nF : ℕ → ℕ) (XF : ∀ i, InfinitePlace K → Matrix (Fin (nF i)) (Fin (nF i)) ℂ)
    (nS : ℕ) (XS : InfinitePlace K → Matrix (Fin nS) (Fin nS) ℂ) : ℕ → Σ n : ℕ, (InfinitePlace K → Matrix (Fin n) (Fin n) ℂ)
  | 0 => ⟨Dc.a u, Dc.Xc u⟩
  | k + 1 => if k + 1 ≤ Q.n then ⟨nF (k + 1), XF (k + 1)⟩ else ⟨nS, XS⟩
omit [NumberField K] [StarRing K] in

theorem normAt_of_eq (p : Σ n : ℕ, (InfinitePlace K → Matrix (Fin n) (Fin n) ℂ)) (n : ℕ)
    (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ) (hp : p = ⟨n, X⟩) (hc : n = p.1) (v : InfinitePlace K) (x : Fin p.1 → K) :
    Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin p.1)) p.2 v x = Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin n)) X v (x ∘ Fin.cast hc) := by
  subst hp
  rfl
omit [NumberField K] [StarRing K] in
theorem unit_of_eq (p : Σ n : ℕ, (InfinitePlace K → Matrix (Fin n) (Fin n) ℂ)) (n : ℕ)
    (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ) (hp : p = ⟨n, X⟩) (v : InfinitePlace K) (hX : IsUnit (X v).det) :
    IsUnit (p.2 v).det := by
  subst hp
  exact hX
section
variable (Dc : DefCols Df) (u : Dc.Mem) (Q : KerChain K) (f0 : (Fin (Dc.a u) → K) →ₗ[K] (Q.F 0).Forms)
  (nF : ℕ → ℕ) (eF : ∀ i, (Fin (nF i) → K) ≃ₗ[K] (Q.F i).Forms) (XF : ∀ i, InfinitePlace K → Matrix (Fin (nF i)) (Fin (nF i)) ℂ)
  (nS : ℕ) (eS : (Fin nS → K) ≃ₗ[K] Q.S₁.EqFun) (XS : InfinitePlace K → Matrix (Fin nS) (Fin nS) ℂ)
theorem bund_succ_le (k : ℕ) (h : k + 1 ≤ Q.n) : bund Dc u Q nF XF nS XS (k + 1) = ⟨nF (k + 1), XF (k + 1)⟩ := by
  simp [bund, h]
theorem bund_succ_gt (k : ℕ) (h : ¬ k + 1 ≤ Q.n) : bund Dc u Q nF XF nS XS (k + 1) = ⟨nS, XS⟩ := by
  simp [bund, h]
def eN (k : ℕ) (h : k + 1 ≤ Q.n) : (Fin (bund Dc u Q nF XF nS XS (k + 1)).1 → K) ≃ₗ[K] (Q.F (k + 1)).Forms :=
  (LinearEquiv.funCongrLeft K K (finCongr (congrArg Sigma.fst (bund_succ_le Dc u Q nF XF nS XS k h)).symm)).trans (eF (k + 1))
def eL (k : ℕ) (h : ¬ k + 1 ≤ Q.n) : (Fin (bund Dc u Q nF XF nS XS (k + 1)).1 → K) ≃ₗ[K] Q.S₁.EqFun :=
  (LinearEquiv.funCongrLeft K K (finCongr (congrArg Sigma.fst (bund_succ_gt Dc u Q nF XF nS XS k h)).symm)).trans eS
def coFN : ∀ i, i ≤ Q.n → (Fin (bund Dc u Q nF XF nS XS i).1 → K) →ₗ[K] (Q.F i).Forms
  | 0, _ => f0
  | k + 1, h => (eN Dc u Q nF eF XF nS XS k h).toLinearMap
def KjN : ∀ j : Fin (Q.n + 1), Matrix (Fin (bund Dc u Q nF XF nS XS (j.val + 1)).1) (Fin (bund Dc u Q nF XF nS XS j.val).1) K :=
  Fin.lastCases (motive := fun j : Fin (Q.n + 1) =>
      Matrix (Fin (bund Dc u Q nF XF nS XS (j.val + 1)).1) (Fin (bund Dc u Q nF XF nS XS j.val).1) K)
    (LinearMap.toMatrix' ((eL Dc u Q nF XF nS eS XS Q.n (by omega)).symm.toLinearMap ∘ₗ Q.cpl ∘ₗ
      coFN Dc u Q f0 nF eF XF nS XS Q.n le_rfl))
    (fun i => LinearMap.toMatrix' ((eN Dc u Q nF eF XF nS XS i.val i.isLt).symm.toLinearMap ∘ₗ Q.step i.val ∘ₗ
      coFN Dc u Q f0 nF eF XF nS XS i.val i.isLt.le))
end
end GlobalTheory.DefRowsChain
namespace GlobalTheory.DefRowsChain
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
  (Dc : DefCols Df) (u : Dc.Mem) (Q : KerChain K) (f0 : (Fin (Dc.a u) → K) →ₗ[K] (Q.F 0).Forms)
  (nF : ℕ → ℕ) (eF : ∀ i, (Fin (nF i) → K) ≃ₗ[K] (Q.F i).Forms) (XF : ∀ i, InfinitePlace K → Matrix (Fin (nF i)) (Fin (nF i)) ℂ)
  (nS : ℕ) (eS : (Fin nS → K) ≃ₗ[K] Q.S₁.EqFun) (XS : InfinitePlace K → Matrix (Fin nS) (Fin nS) ℂ)
theorem kerF_N (j : ℕ) (h : j < Q.n) (x : Fin (bund Dc u Q nF XF nS XS j).1 → K) :
    coFN Dc u Q f0 nF eF XF nS XS (j + 1) h ((KjN Dc u Q f0 nF eF XF nS eS XS ⟨j, by omega⟩).mulVec x) =
      Q.step j (coFN Dc u Q f0 nF eF XF nS XS j h.le x) := by
  show coFN Dc u Q f0 nF eF XF nS XS (j + 1) h ((KjN Dc u Q f0 nF eF XF nS eS XS (Fin.castSucc ⟨j, h⟩)).mulVec x) = _
  rw [KjN, Fin.lastCases_castSucc, LinearMap.toMatrix'_mulVec]
  simp [coFN]
theorem kerC_N (x : Fin (bund Dc u Q nF XF nS XS Q.n).1 → K) :
    eL Dc u Q nF XF nS eS XS Q.n (by omega) ((KjN Dc u Q f0 nF eF XF nS eS XS ⟨Q.n, by omega⟩).mulVec x) =
      Q.cpl (coFN Dc u Q f0 nF eF XF nS XS Q.n le_rfl x) := by
  show eL Dc u Q nF XF nS eS XS Q.n (by omega) ((KjN Dc u Q f0 nF eF XF nS eS XS (Fin.last Q.n)).mulVec x) = _
  rw [KjN, Fin.lastCases_last, LinearMap.toMatrix'_mulVec]
  simp
omit [NumberField K] [StarRing K] in
theorem chainMat_zero {m : ℕ} {c : Fin (m + 1) → ℕ} (Kj : ∀ j : Fin m, Matrix (Fin (c j.succ)) (Fin (c j.castSucc)) K) :
    Formalism.DivisionValues.chainMat Kj 0 = 1 := by
  simp [Formalism.DivisionValues.chainMat]
omit [NumberField K] [StarRing K] in
theorem chainMat_succ {m : ℕ} {c : Fin (m + 1) → ℕ} (Kj : ∀ j : Fin m, Matrix (Fin (c j.succ)) (Fin (c j.castSucc)) K)
    (j : Fin m) : Formalism.DivisionValues.chainMat Kj j.succ = Kj j * Formalism.DivisionValues.chainMat Kj j.castSucc := by
  simp [Formalism.DivisionValues.chainMat, Fin.induction_succ]
abbrev cF : Fin (Q.n + 2) → ℕ := fun j => (bund Dc u Q nF XF nS XS j.val).1
theorem chain_le_N : ∀ i (h : i ≤ Q.n) (x : Fin (cF Dc u Q nF XF nS XS 0) → K),
    coFN Dc u Q f0 nF eF XF nS XS i h
      ((Formalism.DivisionValues.chainMat (c := cF Dc u Q nF XF nS XS)
        (KjN Dc u Q f0 nF eF XF nS eS XS) ⟨i, by omega⟩).mulVec x) = Q.kk.colTo Q.hF i (coFN Dc u Q f0 nF eF XF nS XS 0 (Nat.zero_le _) x)
  | 0, h, x => by
    show coFN Dc u Q f0 nF eF XF nS XS 0 h ((Formalism.DivisionValues.chainMat (c := cF Dc u Q nF XF nS XS)
        (KjN Dc u Q f0 nF eF XF nS eS XS) 0).mulVec x) = coFN Dc u Q f0 nF eF XF nS XS 0 (Nat.zero_le _) x
    rw [chainMat_zero, Matrix.one_mulVec]
  | i + 1, h, x => by
    have hi : i < Q.n + 1 := by omega
    have ih := chain_le_N i (by omega) x
    show coFN Dc u Q f0 nF eF XF nS XS (i + 1) h ((Formalism.DivisionValues.chainMat (c := cF Dc u Q nF XF nS XS)
        (KjN Dc u Q f0 nF eF XF nS eS XS) (Fin.succ ⟨i, hi⟩)).mulVec x) = Q.step i (Q.kk.colTo Q.hF i (coFN Dc u Q f0 nF eF XF nS XS 0 (Nat.zero_le _) x))
    rw [chainMat_succ, ← Matrix.mulVec_mulVec, ← ih]
    exact kerF_N Dc u Q f0 nF eF XF nS eS XS i h _
theorem chain_N (x : Fin (cF Dc u Q nF XF nS XS 0) → K) :
    eL Dc u Q nF XF nS eS XS Q.n (by omega)
      ((Formalism.DivisionValues.chainMat (c := cF Dc u Q nF XF nS XS)
        (KjN Dc u Q f0 nF eF XF nS eS XS) (Fin.last (Q.n + 1))).mulVec x) = Q.col (coFN Dc u Q f0 nF eF XF nS XS 0 (Nat.zero_le _) x) := by
  have hi : Q.n < Q.n + 1 := by omega
  show eL Dc u Q nF XF nS eS XS Q.n (by omega)
      ((Formalism.DivisionValues.chainMat (c := cF Dc u Q nF XF nS XS)
        (KjN Dc u Q f0 nF eF XF nS eS XS) (Fin.succ ⟨Q.n, hi⟩)).mulVec x) = Q.cpl (Q.kk.colTo Q.hF Q.n (coFN Dc u Q f0 nF eF XF nS XS 0 (Nat.zero_le _) x))
  rw [chainMat_succ, ← Matrix.mulVec_mulVec, ← chain_le_N Dc u Q f0 nF eF XF nS eS XS Q.n le_rfl x]
  exact kerC_N Dc u Q f0 nF eF XF nS eS XS _
end GlobalTheory.DefRowsChain
namespace GlobalTheory.DefRowsChain
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
  (Dc : DefCols Df) (u : Dc.Mem) (Q : KerChain K) (f0 : (Fin (Dc.a u) → K) →ₗ[K] (Q.F 0).Forms)
  (nF : ℕ → ℕ) (eF : ∀ i, (Fin (nF i) → K) ≃ₗ[K] (Q.F i).Forms) (XF : ∀ i, InfinitePlace K → Matrix (Fin (nF i)) (Fin (nF i)) ℂ)
  (nS : ℕ) (eS : (Fin nS → K) ≃ₗ[K] Q.S₁.EqFun) (XS : InfinitePlace K → Matrix (Fin nS) (Fin nS) ℂ)
theorem unit_N (h1 : ∀ v, IsUnit (Dc.Xc u v).det) (hXu : ∀ i v, IsUnit (XF i v).det) (hSu : ∀ v, IsUnit (XS v).det) :
    ∀ k v, IsUnit ((bund Dc u Q nF XF nS XS k).2 v).det
  | 0, v => h1 v
  | k + 1, v => by
    by_cases h : k + 1 ≤ Q.n
    · exact unit_of_eq _ _ _ (bund_succ_le Dc u Q nF XF nS XS k h) v (hXu _ v)
    · exact unit_of_eq _ _ _ (bund_succ_gt Dc u Q nF XF nS XS k h) v (hSu v)
theorem metF_N (h2 : ∀ v x, ((Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin (Dc.a u))) (Dc.Xc u) v x ^ 2 : ℝ) : ℂ) =
      famIpAt (Q.F 0) (Q.hF 0) v (f0 x) (f0 x))
    (hXi : ∀ i v x, ((Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin (nF i))) (XF i) v x ^ 2 : ℝ) : ℂ) =
      famIpAt (Q.F i) (Q.hF i) v (eF i x) (eF i x)) :
    ∀ i (h : i ≤ Q.n) (v : InfinitePlace K) (x : Fin (bund Dc u Q nF XF nS XS i).1 → K),
      ((Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin (bund Dc u Q nF XF nS XS i).1)) (bund Dc u Q nF XF nS XS i).2 v x ^ 2 : ℝ) : ℂ) =
        famIpAt (Q.F i) (Q.hF i) v (coFN Dc u Q f0 nF eF XF nS XS i h x) (coFN Dc u Q f0 nF eF XF nS XS i h x)
  | 0, _, v, x => h2 v x
  | k + 1, h, v, x => by
    rw [normAt_of_eq _ _ _ (bund_succ_le Dc u Q nF XF nS XS k h) (congrArg Sigma.fst (bund_succ_le Dc u Q nF XF nS XS k h)).symm]
    exact hXi (k + 1) v _
theorem metL_N (hSi : ∀ v x, ((Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin nS)) XS v x ^ 2 : ℝ) : ℂ) = Q.S₁.ipAt Q.hS₁ v (eS x) (eS x))
    (k : ℕ) (h : ¬ k + 1 ≤ Q.n) (v : InfinitePlace K) (x : Fin (bund Dc u Q nF XF nS XS (k + 1)).1 → K) :
    ((Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin (bund Dc u Q nF XF nS XS (k + 1)).1)) (bund Dc u Q nF XF nS XS (k + 1)).2 v x ^ 2 : ℝ) : ℂ) =
      Q.S₁.ipAt Q.hS₁ v (eL Dc u Q nF XF nS eS XS k h x) (eL Dc u Q nF XF nS eS XS k h x) := by
  rw [normAt_of_eq _ _ _ (bund_succ_gt Dc u Q nF XF nS XS k h) (congrArg Sigma.fst (bund_succ_gt Dc u Q nF XF nS XS k h)).symm]
  exact hSi v _
end GlobalTheory.DefRowsChain
namespace GlobalTheory.DefRowsChain
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
def chainOf (Dc : DefCols Df) (u : Dc.Mem) (Q : KerChain K) (f0 : (Fin (Dc.a u) → K) →ₗ[K] (Q.F 0).Forms)
    (g : Q.S₁.EqFun →ₗ[K] Module.Dual K (Fin (Df.nV Bs.μ0) → K)) (no : Bs.J → ℕ)
    (nF : ℕ → ℕ) (eF : ∀ i, (Fin (nF i) → K) ≃ₗ[K] (Q.F i).Forms) (XF : ∀ i, InfinitePlace K → Matrix (Fin (nF i)) (Fin (nF i)) ℂ)
    (nS : ℕ) (eS : (Fin nS → K) ≃ₗ[K] Q.S₁.EqFun) (XS : InfinitePlace K → Matrix (Fin nS) (Fin nS) ℂ)
    (h1 : ∀ v, IsUnit (Dc.Xc u v).det) (hXu : ∀ i v, IsUnit (XF i v).det) (hSu : ∀ v, IsUnit (XS v).det)
    (h5 : ∀ φ F, Dc.Pt u Bs.μ0 φ F = g (Q.col (f0 φ)) F) : ColChain Dc u where
  mm := Q.n + 1
  lf l := ⟨min (no l) Q.n, by omega⟩
  c := cF Dc u Q nF XF nS XS
  c0 := rfl
  X i := (bund Dc u Q nF XF nS XS i.val).2
  X_unit i v := unit_N Dc u Q nF XF nS XS h1 hXu hSu i.val v
  X_zero _ _ _ := rfl
  Kj := KjN Dc u Q f0 nF eF XF nS eS XS
  PtL := g ∘ₗ (eL Dc u Q nF XF nS eS XS Q.n (by omega)).toLinearMap
  fact φ F := by
    rw [h5]
    show g (Q.col (coFN Dc u Q f0 nF eF XF nS XS 0 (Nat.zero_le _) φ)) F = _
    rw [← chain_N Dc u Q f0 nF eF XF nS eS XS φ]
    rfl
def tieOf (Dc : DefCols Df) (u : Dc.Mem) (Q : KerChain K) (f0 : (Fin (Dc.a u) → K) →ₗ[K] (Q.F 0).Forms)
    (g : Q.S₁.EqFun →ₗ[K] Module.Dual K (Fin (Df.nV Bs.μ0) → K)) (no : Bs.J → ℕ)
    (nF : ℕ → ℕ) (eF : ∀ i, (Fin (nF i) → K) ≃ₗ[K] (Q.F i).Forms) (XF : ∀ i, InfinitePlace K → Matrix (Fin (nF i)) (Fin (nF i)) ℂ)
    (nS : ℕ) (eS : (Fin nS → K) ≃ₗ[K] Q.S₁.EqFun) (XS : InfinitePlace K → Matrix (Fin nS) (Fin nS) ℂ)
    (h1 : ∀ v, IsUnit (Dc.Xc u v).det) (hXu : ∀ i v, IsUnit (XF i v).det) (hSu : ∀ v, IsUnit (XS v).det)
    (h5 : ∀ φ F, Dc.Pt u Bs.μ0 φ F = g (Q.col (f0 φ)) F)
    (h2 : ∀ v x, ((Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin (Dc.a u))) (Dc.Xc u) v x ^ 2 : ℝ) : ℂ) =
      famIpAt (Q.F 0) (Q.hF 0) v (f0 x) (f0 x))
    (hXi : ∀ i v x, ((Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin (nF i))) (XF i) v x ^ 2 : ℝ) : ℂ) =
      famIpAt (Q.F i) (Q.hF i) v (eF i x) (eF i x))
    (hSi : ∀ v x, ((Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin nS)) XS v x ^ 2 : ℝ) : ℂ) = Q.S₁.ipAt Q.hS₁ v (eS x) (eS x)) :
    ChainTie (chainOf Dc u Q f0 g no nF eF XF nS eS XS h1 hXu hSu h5) Q where
  hmm := rfl
  coF := coFN Dc u Q f0 nF eF XF nS XS
  coL := (eL Dc u Q nF XF nS eS XS Q.n (by omega)).toLinearMap
  metF := metF_N Dc u Q f0 nF eF XF nS XS h2 hXi
  metL := metL_N Dc u Q nF XF nS eS XS hSi Q.n (by omega)
  kerF := kerF_N Dc u Q f0 nF eF XF nS eS XS
  kerC := kerC_N Dc u Q f0 nF eF XF nS eS XS
end GlobalTheory.DefRowsChain
namespace GlobalTheory.DefRowsChain
def tOf {K : Type} [Field K] [NumberField K] [StarRing K] {J Pl : Type} [Fintype J] [Fintype Pl] [DecidableEq Pl] {R : RecNums J Pl}
    (hn : HtNums R (InfinitePlace K)) (n : ℕ) (no : J → ℕ) (j : Fin (n + 1)) (v : InfinitePlace K) : ℝ :=
  ∑ l ∈ Finset.univ.filter (fun l => (⟨min (no l) n, by omega⟩ : Fin (n + 1)) = j), hn.sz l v
end GlobalTheory.DefRowsChain


