-- Prove2me | Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
-- name    : Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:37:27.064476+00:00
-- url     : https://prove2.me/theorems/47d857f7-8b71-5acf-96b1-8b6bbe2bbdd8
-- title:
--   Succ Mul Succ Sub One Div Succ
-- statement:
--   Definitions and structural lemmas for Succ Mul Succ Sub One Div Succ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4a.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmLin_apply
import Theorems.hex_64.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TminusLin_apply
import Theorems.hex_8f.hex_d5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLinF_apply
import Theorems.hex_4f.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLin_apply
import Theorems.hex_ab.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtuLin_apply
import Theorems.hex_ae.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ZopLin_apply
import Theorems.hex_27.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ecalLin_apply
import Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yvLin_apply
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
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TmLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtuLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ZopLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ecalLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.yvLin_apply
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
noncomputable section
namespace Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
section Apolar
open MvPolynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S]
def facS (S : Type) [CommRing S] (n : σ →₀ ℕ) : S := ∏ x ∈ n.support, ((n x).factorial : S)
def ap (P F : MvPolynomial σ S) : S := ∑ n ∈ P.support, facS S n * coeff n F * coeff n P
theorem ap_eq (P F : MvPolynomial σ S) (T : Finset (σ →₀ ℕ)) (h : P.support ⊆ T) :
    ap P F = ∑ n ∈ T, facS S n * coeff n F * coeff n P :=
  Finset.sum_subset h fun n _ hn => by rw [notMem_support_iff.1 hn, mul_zero]
theorem ap_add_left (P Q F : MvPolynomial σ S) : ap (P + Q) F = ap P F + ap Q F := by
  rw [ap_eq (P + Q) F (P.support ∪ Q.support) support_add, ap_eq P F (P.support ∪ Q.support) Finset.subset_union_left,
    ap_eq Q F (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_add, mul_add]
theorem ap_zero_left (F : MvPolynomial σ S) : ap 0 F = 0 := by simp [ap]
def apHom (F : MvPolynomial σ S) : MvPolynomial σ S →+ S where
  toFun P := ap P F
  map_zero' := ap_zero_left F
  map_add' P Q := ap_add_left P Q F
variable (L : σ → σ → S)
def linP (x : σ) : MvPolynomial σ S := ∑ y, C (L x y) * X y
def linT (y : σ) : MvPolynomial σ S := ∑ x, C (L x y) * X x
end Apolar
section Series
open MvPolynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S] {K : Type} [Field K] [Algebra K S]
variable (Lk : σ → σ → K)
def linS (x : σ) : MvPowerSeries σ K := ∑ y, MvPowerSeries.C (Lk x y) * MvPowerSeries.X y
def pr (Gd : (σ →₀ ℕ) → Prop) [DecidablePred Gd] (Q : MvPolynomial σ S) (f : MvPowerSeries σ K) : S :=
  ∑ n ∈ Q.support, (if Gd n then facS K n * MvPowerSeries.coeff n f else 0) • coeff n Q
end Series
section Conc
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
  (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))
def cf (v : X.Pl) (s : Fin (X.G.P.n' v)) : Matrix (Fin (NN X.G.P.m X.t j)) (Fin (NN X.G.P.m X.t j)) Kc :=
  if IsOddPos s then mAt X Kc j v s ((B v)⁻¹ : GL _ _) else (mAt X Kc j v s (B v)).transpose
def LkB (z z' : X.ZA j) : Kc :=
  ∑ a', if z' = (⟨z.1, (z.2.1, a', z.2.2.2)⟩ : X.ZA j) then cf X Kc j B z.1 z.2.1 z.2.2.1 a' else 0
def lamF (y : X.ZA j) : DA X Kc j :=
  ∑ a, MvPolynomial.C (algebraMap Kc (XspC (X.Pj (j + 1)) Kc) (cf X Kc j B y.1 y.2.1 a y.2.2.1)) *
    MvPolynomial.X (⟨y.1, (y.2.1, a, y.2.2.2)⟩ : X.ZA j)
def lamB : DA X Kc j →ₐ[XspC (X.Pj (j + 1)) Kc] DA X Kc j := MvPolynomial.aeval (lamF X Kc j B)
end Conc
section Filter
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
  (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))
def wB (v : X.Pl) (s : Fin (X.G.P.n' v)) (z : X.ZA j) : ℕ :=
  if (⟨z.1, z.2.1⟩ : Σ v : X.Pl, Fin (X.G.P.n' v)) = ⟨v, s⟩ then 1 else 0
end Filter
section Mat
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
  (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))
def cD : Kc →+* DA X Kc j := (MvPolynomial.C).comp (algebraMap Kc (XspC (X.Pj (j + 1)) Kc))
end Mat
section Tau
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
  (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))
def ec (v : X.Pl) (s : Fin (X.G.P.n' v)) : Kc := (cf X Kc j (fun v => (B v)⁻¹) v s).det
def n1 : Kc := ∏ v : X.Pl, ∏ s : Fin (X.G.P.n' v),
  if IsOddPos s then ec X Kc j B v s ^ (exT X j v s).toNat
  else ec X Kc j B v s ^ (X.nuv v (j + 1) s (NN X.G.P.m X.t j)).toNat
def d1 : Kc := ∏ v : X.Pl, ∏ s : Fin (X.G.P.n' v),
  if IsOddPos s then ec X Kc j B v s ^ (-exT X j v s).toNat else 1
end Tau
section Core
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
  (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))
end Core
section Final
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
def blkJ (j : ℕ)
    (x : Σ v : Fin (X.Fl.Pj j).nV, Fin ((X.Fl.Pj j).n' v) × (Fin ((X.Fl.Pj j).m + 1) × Fin ((X.Fl.Pj j).m + 1))) :
    Σ v : X.Pl, Fin (X.G.P.n' v) := ⟨(idxJ X j x).1, (idxJ X j x).2.1⟩
def OddDeg (j : ℕ) (G : (X.Pj j).Xsp) : Prop :=
  ∀ m ∈ G.support, ∀ b : (Σ v : X.Pl, Fin (X.G.P.n' v)), IsOddPos b.2 →
    ((∑ x ∈ univ.filter (fun x => blkJ X j x = b), m x : ℕ) : ℤ) =
      (NN X.G.P.m X.t j : ℤ) * cMu X j b.1 b.2 - szMu X j b.1 b.2
def s1 (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)) : Kc :=
  ∏ b : (Σ v : X.Pl, Fin (X.G.P.n' v)),
    if IsOddPos b.2 then ec X Kc j B b.1 b.2 ^ (-((NN X.G.P.m X.t j : ℤ) * cMu X j b.1 b.2 - szMu X j b.1 b.2)) else 1
def s0 (j : ℕ) (A : ∀ v : Fin (X.Pj j).nV, GL (Fin ((X.Pj j).m + 1)) ((X.Pj j).Qq v)) : X.G.Kf :=
  ∏ v, ∏ s : Fin ((X.Pj j).n' v), ((X.Pj j).gPos v s (A v : Matrix _ _ _)).det ^
    (-(lamAt ((X.Pj j).lam0 v) s (Fin.last (X.Pj j).m)))
def cB (j : ℕ) (A : ∀ v : Fin (X.Pj j).nV, GL (Fin ((X.Pj j).m + 1)) ((X.Pj j).Qq v)) : Kc :=
  algebraMap X.G.Kf Kc (s0 X j A) * s1 X Kc j (glAt X j A) * d1 X Kc j (glAt X j A) * (n1 X Kc j (glAt X j A))⁻¹
end Final
section Scalar
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
def eJ : (j : ℕ) → (v : X.Pl) → Fin (X.G.P.n' v) → ℤ
  | 0, v, s => lamAt (X.G.P.lam0 v) s (Fin.last _)
  | j + 1, v, s => lamAt ((X.Fl.Pj (j + 1)).lam0 v) s (Fin.last _)
def NumE : Prop := ∀ (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)), ¬ IsOddPos s →
  0 ≤ X.nuv v (j + 1) s (NN X.G.P.m X.t j) ∧ X.nuv v (j + 1) s (NN X.G.P.m X.t j) = eJ X j v s + X.w v (j + 1) s
def NumO : Prop := ∀ (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)), IsOddPos s →
  cMu X j v s = X.w v (j + 1) s - eJ X j v s
def DelEquivH : Prop :=
  ∀ (j : ℕ) (A : ∀ v : Fin (X.Pj j).nV, GL (Fin ((X.Pj j).m + 1)) ((X.Pj j).Qq v)) (G : (X.Pj j).Xsp)
    (f : MvPowerSeries (X.ZA j) Kc), GoodG X Kc j G → OddDeg X j G →
    GoodG X Kc j ((X.Pj j).natAct A G) ∧
    delF X Kc j ((X.Pj j).natAct A G) (SA X Kc j (glAt X j A) f) = cA X Kc j (glAt X j A) • delF X Kc j G f
end Scalar
section Numbers
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
end Numbers
end Formalism.L2.G.Pend


