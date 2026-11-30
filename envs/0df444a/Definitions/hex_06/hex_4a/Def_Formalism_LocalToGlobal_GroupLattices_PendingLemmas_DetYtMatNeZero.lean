-- Prove2me | Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
-- name    : Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T06:42:33.518577+00:00
-- url     : https://prove2.me/theorems/064a41a2-1610-5dea-a884-87aa8b981024
-- title:
--   Det Yt Mat Ne Zero
-- statement:
--   Definitions and structural lemmas for Det Yt Mat Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/DetYtMatNeZero.lean

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
namespace Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
theorem rankJ (j : ℕ) : (X.Fl.Pj j).m + 1 = NN X.G.P.m X.Fl.t j := by
  cases j with
  | zero => simp [Fills.Pj, NN]
  | succ j =>
    show X.G.P.m + (j + 1) * (X.Fl.t + 1) + 1 = NN X.G.P.m X.Fl.t (j + 1)
    unfold NN
    ring
theorem NN_le (j : ℕ) : NN X.G.P.m X.t j ≤ NN X.G.P.m X.t (j + 1) := by
  unfold NN
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ j)) _
abbrev YI (j : ℕ) : Type :=
  Σ v : X.Pl, Fin (X.G.P.n' v) × (Fin (NN X.G.P.m X.t j) × Fin (NN X.G.P.m X.t j))
def idxJ : (j : ℕ) →
    (Σ v : Fin (X.Fl.Pj j).nV, Fin ((X.Fl.Pj j).n' v) × (Fin ((X.Fl.Pj j).m + 1) × Fin ((X.Fl.Pj j).m + 1))) → YI X j
  | 0, x => ⟨x.1, (x.2.1, (Fin.cast (rankJ X 0) x.2.2.1, Fin.cast (rankJ X 0) x.2.2.2))⟩
  | j + 1, x => ⟨x.1, (x.2.1, (Fin.cast (rankJ X (j + 1)) x.2.2.1, Fin.cast (rankJ X (j + 1)) x.2.2.2))⟩
def idxS (j : ℕ) (x : YI X (j + 1)) :
    (Σ v : Fin (X.Fl.Pj (j + 1)).nV,
      Fin ((X.Fl.Pj (j + 1)).n' v) × (Fin ((X.Fl.Pj (j + 1)).m + 1) × Fin ((X.Fl.Pj (j + 1)).m + 1))) :=
  ⟨x.1, (x.2.1, (Fin.cast (rankJ X (j + 1)).symm x.2.2.1, Fin.cast (rankJ X (j + 1)).symm x.2.2.2))⟩
variable (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
abbrev DA (j : ℕ) : Type := MvPolynomial (X.ZA j) (XspC (X.Pj (j + 1)) Kc)
def dMat (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    Matrix (Fin (NN X.G.P.m X.t j)) (Fin (NN X.G.P.m X.t (j + 1))) (DA X Kc j) :=
  fun a b => MvPolynomial.X (⟨v, (s, a, b)⟩ : X.ZA j)
def yMat (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) (DA X Kc j) :=
  fun b t => MvPolynomial.C (MvPolynomial.X (idxS X j ⟨v, (s, (b, t))⟩))
def dyMat (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    Matrix (Fin (NN X.G.P.m X.t j)) (Fin (NN X.G.P.m X.t j)) (DA X Kc j) :=
  (dMat X Kc j v s * yMat X Kc j v s).submatrix id (Fin.castLE (NN_le X j))
def shiftI (j : ℕ) (t : Fin (NN X.G.P.m X.t j)) : Fin (NN X.G.P.m X.t (j + 1)) :=
  ⟨NN X.G.P.m X.t (j + 1) - NN X.G.P.m X.t j + t.val, by have := NN_le X j; have := t.isLt; omega⟩
def YtMat (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    Matrix (Fin (NN X.G.P.m X.t j)) (Fin (NN X.G.P.m X.t j)) (DA X Kc j) :=
  (yMat X Kc j v s).adjugate.submatrix (shiftI X j) id * (dMat X Kc j v s).transpose
def ySub (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    Matrix (Fin (NN X.G.P.m X.t j)) (Fin (NN X.G.P.m X.t j)) (DA X Kc j) :=
  if IsOddPos s then (YtMat X Kc j v s).adjugate else dyMat X Kc j v s
def subD (j : ℕ) : (X.Pj j).Xsp →ₐ[X.G.Kf] DA X Kc j :=
  MvPolynomial.aeval fun x => ySub X Kc j (idxJ X j x).1 (idxJ X j x).2.1 (idxJ X j x).2.2.1 (idxJ X j x).2.2.2
def cMu (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) : ℤ := X.nuv v (j + 1) s 1
def szMu (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) : ℤ := ∑ i ∈ Icc 1 (NN X.G.P.m X.t (j + 1)), X.nuv v (j + 1) s i
def exY (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) : ℤ := cMu X j v s - szMu X j v s
def exT (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) : ℤ :=
  cMu X j v s - (NN X.G.P.m X.t j : ℤ) * cMu X j v s + szMu X j v s
def numD (j : ℕ) : DA X Kc j :=
  ∏ v : X.Pl, ∏ s : Fin (X.G.P.n' v),
    if IsOddPos s then (yMat X Kc j v s).det ^ (exY X j v s).toNat * (YtMat X Kc j v s).det ^ (exT X j v s).toNat
    else (dyMat X Kc j v s).det ^ (X.nuv v (j + 1) s (NN X.G.P.m X.t j)).toNat
def denD (j : ℕ) : DA X Kc j :=
  ∏ v : X.Pl, ∏ s : Fin (X.G.P.n' v),
    if IsOddPos s then (yMat X Kc j v s).det ^ (-exY X j v s).toNat * (YtMat X Kc j v s).det ^ (-exT X j v s).toNat
    else 1
open Classical in

def divD (j : ℕ) : DA X Kc j →ₗ[X.G.Kf] DA X Kc j :=
  if h : Function.Injective (LinearMap.mulLeft X.G.Kf (denD X Kc j)) then
    Classical.choose (LinearMap.exists_leftInverse_of_injective (LinearMap.mulLeft X.G.Kf (denD X Kc j))
      (LinearMap.ker_eq_bot.2 h))
  else 0
def polDel (j : ℕ) : (X.Pj j).Xsp →ₗ[X.G.Kf] DA X Kc j :=
  (divD X Kc j).comp ((LinearMap.mulRight X.G.Kf (numD X Kc j)).comp (subD X Kc j).toLinearMap)
def GoodDeg (j : ℕ) (n : X.ZA j →₀ ℕ) : Prop :=
  ∀ (v : X.Pl) (s : Fin (X.G.P.n' v)),
    ((∑ a, ∑ b, n ⟨v, (s, a, b)⟩ : ℕ) : ℤ) = ∑ i ∈ Icc 1 (NN X.G.P.m X.t (j + 1)), X.nuv v (j + 1) s i
open Classical in

def derAt (j : ℕ) (n : X.ZA j →₀ ℕ) (f : MvPowerSeries (X.ZA j) Kc) : Kc :=
  if GoodDeg X j n then (∏ x ∈ n.support, ((n x).factorial : Kc)) * MvPowerSeries.coeff n f else 0
theorem derAt_add (j : ℕ) (n : X.ZA j →₀ ℕ) (f f' : MvPowerSeries (X.ZA j) Kc) :
    derAt X Kc j n (f + f') = derAt X Kc j n f + derAt X Kc j n f' := by
  unfold derAt
  split_ifs <;> simp [mul_add]
theorem derAt_smul (j : ℕ) (n : X.ZA j →₀ ℕ) (c : X.G.Kf) (f : MvPowerSeries (X.ZA j) Kc) :
    derAt X Kc j n (c • f) = c • derAt X Kc j n f := by
  unfold derAt
  split_ifs
  · rw [show MvPowerSeries.coeff n (c • f) = c • MvPowerSeries.coeff n f from rfl, mul_smul_comm]
  · rw [smul_zero]
def pairD (j : ℕ) (P : DA X Kc j) (f : MvPowerSeries (X.ZA j) Kc) : XspC (X.Pj (j + 1)) Kc :=
  ∑ n ∈ P.support, derAt X Kc j n f • MvPolynomial.coeff n P
theorem pairD_eq (j : ℕ) (P : DA X Kc j) (f : MvPowerSeries (X.ZA j) Kc) (S : Finset (X.ZA j →₀ ℕ))
    (hS : P.support ⊆ S) : pairD X Kc j P f = ∑ n ∈ S, derAt X Kc j n f • MvPolynomial.coeff n P := by
  unfold pairD
  refine Finset.sum_subset hS fun n _ hn => ?_
  simp only [MvPolynomial.mem_support_iff, not_not] at hn
  rw [hn, smul_zero]
theorem pairD_add_left (j : ℕ) (P P' : DA X Kc j) (f : MvPowerSeries (X.ZA j) Kc) :
    pairD X Kc j (P + P') f = pairD X Kc j P f + pairD X Kc j P' f := by
  rw [pairD_eq X Kc j (P + P') f (P.support ∪ P'.support) MvPolynomial.support_add,
    pairD_eq X Kc j P f (P.support ∪ P'.support) (fun x hx => Finset.mem_union_left _ hx),
    pairD_eq X Kc j P' f (P.support ∪ P'.support) (fun x hx => Finset.mem_union_right _ hx),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MvPolynomial.coeff_add, smul_add]
theorem pairD_smul_left (j : ℕ) (c : X.G.Kf) (P : DA X Kc j) (f : MvPowerSeries (X.ZA j) Kc) :
    pairD X Kc j (c • P) f = c • pairD X Kc j P f := by
  rw [pairD_eq X Kc j (c • P) f P.support MvPolynomial.support_smul]
  unfold pairD
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MvPolynomial.coeff_smul, smul_comm]
theorem pairD_add_right (j : ℕ) (P : DA X Kc j) (f f' : MvPowerSeries (X.ZA j) Kc) :
    pairD X Kc j P (f + f') = pairD X Kc j P f + pairD X Kc j P f' := by
  unfold pairD
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [derAt_add, add_smul]
theorem pairD_smul_right (j : ℕ) (c : X.G.Kf) (P : DA X Kc j) (f : MvPowerSeries (X.ZA j) Kc) :
    pairD X Kc j P (c • f) = c • pairD X Kc j P f := by
  unfold pairD
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [derAt_smul, smul_assoc]
def delF (j : ℕ) : (X.Pj j).Xsp →ₗ[X.G.Kf] MvPowerSeries (X.ZA j) Kc →ₗ[X.G.Kf] XspC (X.Pj (j + 1)) Kc :=
  LinearMap.mk₂ X.G.Kf (fun G f => pairD X Kc j (polDel X Kc j G) f)
    (fun G G' f => by rw [map_add, pairD_add_left])
    (fun c G f => by rw [map_smul, pairD_smul_left])
    (fun G f f' => pairD_add_right X Kc j _ f f')
    (fun c G f => pairD_smul_right X Kc j c _ f)
section NonZero
open Classical in

def evPt (j : ℕ) : DA X Kc j →+* Kc :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.eval fun i : (Σ v : Fin (X.Pj (j + 1)).nV, Fin ((X.Pj (j + 1)).n' v) ×
      (Fin ((X.Pj (j + 1)).m + 1) × Fin ((X.Pj (j + 1)).m + 1))) => if i.2.2.1 = i.2.2.2 then (1 : Kc) else 0)
    (fun z : X.ZA j => if z.2.2.2 = shiftI X j z.2.2.1 then (1 : Kc) else 0)
end NonZero
end Formalism.L2.G.Pend


