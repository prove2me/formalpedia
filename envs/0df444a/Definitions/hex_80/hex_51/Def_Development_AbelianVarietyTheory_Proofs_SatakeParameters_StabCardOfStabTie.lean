-- Prove2me | Definitions.hex_80.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabCardOfStabTie
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabCardOfStabTie
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:38:48.532382+00:00
-- url     : https://prove2.me/theorems/80511c80-63ae-5e41-a738-22468b9ad325
-- title:
--   Stab Card Of Stab Tie
-- statement:
--   Definitions and structural lemmas for Stab Card Of Stab Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StabCardOfStabTie.lean

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_a8.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AmbientLatticeAvoidance
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_49.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecorationLiftStdLatticeReductionStatement
import Definitions.hex_8d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrimeStatement
import Definitions.hex_43.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimesStatement
import Definitions.hex_a4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReductionStatement
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOneStatement
import Definitions.hex_7f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOneStatement
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOneStatement
import Definitions.hex_76.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZeroStatement
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeInterior
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeInterior
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeFinal
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b8.hex_2c.Thm_GlobalTheory_T_decoration_lift_std_lattice_reduction
import Theorems.hex_63.hex_90.Thm_GlobalTheory_TopStep_intAt_neg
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
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WeightedChainData
noncomputable section
namespace GlobalTheory.KFormsCmp
section Cong
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]
def congSub (M : AddSubgroup V) (c : E) : Subgroup (V ≃ₗ[E] V) where
  carrier := {k | (∀ x, k x ∈ M ↔ x ∈ M) ∧ ∀ x ∈ M, c⁻¹ • (k x - x) ∈ M}
  one_mem' := ⟨fun _ => Iff.rfl, fun x _ => by simp⟩
  mul_mem' := fun {a b} ha hb => ⟨fun x => (ha.1 (b x)).trans (hb.1 x), fun x hx => by
    have e : c⁻¹ • ((a * b) x - x) = a (c⁻¹ • (b x - x)) + c⁻¹ • (a x - x) := by
      rw [map_smul, map_sub, ← smul_add]
      congr 1
      show a (b x) - x = _
      abel
    rw [e]
    exact add_mem ((ha.1 _).2 (hb.2 x hx)) (ha.2 x hx)⟩
  inv_mem' := fun {a} ha => ⟨fun x => by
      have := ha.1 (a⁻¹ x)
      rw [show a (a⁻¹ x) = x from a.apply_symm_apply x] at this
      exact this.symm, fun x hx => by
      have h1 : a⁻¹ x ∈ M := by
        have := ha.1 (a⁻¹ x)
        rw [show a (a⁻¹ x) = x from a.apply_symm_apply x] at this
        exact this.1 hx
      have h2 := ha.2 _ h1
      rw [show a (a⁻¹ x) = x from a.apply_symm_apply x] at h2
      have e : c⁻¹ • (a⁻¹ x - x) = -(c⁻¹ • (x - a⁻¹ x)) := by rw [← smul_neg, neg_sub]
      rw [e]
      exact neg_mem h2⟩
end Cong
section Red
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {P : HeightOneSpectrum (𝓞 E)}
omit [StarRing E] in
theorem intAt_neg {a : E} (h : IntAt P a) : IntAt P (-a) := by
  have := (IntAt.coe P (-1)).mul h
  simpa using this
theorem lamY_zero (q : ℕ) (ex : ℕ → ℕ) (x : Sp E (n + 0)) : x ∈ LocE.lamY P q n 0 ex ↔ x ∈ stdAt E (n + 0) P := by
  have e : (LinearMap.pi fun l : Fin (n + 0) => ((q : E) ^ LocE.scE n ex l.1)⁻¹ • (LinearMap.proj l : Sp E (n + 0) →ₗ[E] E)) x = x := by
    funext l
    have : l.1 < n := l.2
    simp [LocE.scE, this]
  show (LinearMap.pi fun l : Fin (n + 0) => ((q : E) ^ LocE.scE n ex l.1)⁻¹ • (LinearMap.proj l : Sp E (n + 0) →ₗ[E] E)) x ∈ stdAt E (n + 0) P ↔ _
  rw [e]
end Red
section Primes
variable {X : Fields} {Pr : Primes X} {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
end Primes
section Top
variable {E : Type} [Field E] {a n : ℕ}
def Ext (a : ℕ) (jx : Sp E n ≃ₗ[E] Sp E n) (j : Sp E (a + 0) ≃ₗ[E] Sp E (a + 0)) : Prop :=
  (∀ x, cpy E n (a + 0) (jx x) = j (cpy E n (a + 0) x)) ∧ ∀ x, atNL E n a (jx x) = atNL E n a x
end Top
section Levels
variable {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} (T : ChainData D u μ)
structure Hyp : Prop where
  hX : T.X.Ok
  hP : T.Pr.Ok
  hs : IsSel T.X T.sel
  hg : ∀ k, T.Pr.g k ∈ T.S
  hT : T.Pr.T T.w ∈ T.S
  hL : T.L.Ok T.Ch T.sel T.xi T.cst T.G (D.R.m - 2)
  hTop : T.TopTie
open Classical in

def topM (i : ℕ) (P : T.SB) : AddSubgroup (Sp T.X.E (D.R.N i)) where
  carrier := {y | T.InTopLat i P y}
  zero_mem' := ⟨by rw [map_zero]; exact zero_mem _, by rw [map_zero]; simpa using IntAt.coe P.1 0⟩
  add_mem' := fun hx hy => ⟨by rw [map_add]; exact add_mem hx.1 hy.1, by rw [map_add]; exact hx.2.add hy.2⟩
  neg_mem' := fun hx => ⟨by rw [map_neg]; exact neg_mem hx.1, by rw [map_neg]; exact intAt_neg hx.2⟩
open Classical in

def topK (i : ℕ) (P : T.SB) : Subgroup (T.AutX i) :=
  congSub (topM T i P) (((qOf P.1 : ℕ) : T.X.E) ^ (if P.1 ∈ T.Pr.vGs then 1 else T.depth P))
def LocB (i : ℕ) (b : Option (T.L.β i)) (P : T.SB) (κ : T.AutX i) (v : T.X.K) : Prop :=
  match b with
  | some al => ∃ r : AutY T.X D.R i, (r ∈ Loc.Cbe (Jat (Pr := T.Pr) T.cst.sharp i P.1) (T.L.h i al P) ∧
        ∀ x, r (Loc.inX T.X.E (D.R.N i) (cOf D.R i) x) = Loc.inX T.X.E (D.R.N i) (cOf D.R i) (κ x)) ∧
      v = chiInv T.Ch T.sel T.xi T.cst i P (T.L.h i al P) r
  | none => ∃ (j : T.XP ≃ₗ[T.X.E] T.XP) (jx k : T.AutX i),
      (j ∈ T.Jtop P ∧ (∀ x, jx (cpy T.X.E _ _ x) = cpy T.X.E _ _ (j x)) ∧
        jx (Loc.eN T.X.E (D.R.N i) (D.R.N D.R.m - 1)) = Loc.eN T.X.E (D.R.N i) (D.R.N D.R.m - 1) ∧
        T.InTopCong i P k ∧ κ = jx * k) ∧ v = T.lamM P j
variable {T}
theorem Hyp.stab (H : Hyp T) {P : T.SB} {j : T.XP ≃ₗ[T.X.E] T.XP} (hj : j ∈ T.Jtop P) {jx : T.AutX D.R.m}
    (h : Ext (D.R.N D.R.m - 1) jx j) (x : Sp T.X.E (D.R.N D.R.m)) : jx x ∈ topM T D.R.m P ↔ x ∈ topM T D.R.m P := by
  classical
  show T.InTopLat _ P _ ↔ T.InTopLat _ P _
  unfold ChainData.InTopLat
  rw [h.1, h.2]
  refine and_congr_left fun _ => ?_
  by_cases hw : P.1 ∈ T.Pr.vGs
  · rw [if_pos hw]
    unfold ChainData.Jtop at hj
    rw [if_pos hw] at hj
    split_ifs at hj
    · rw [← lamY_zero (qOf P.1) (fun i => i + 1), ← lamY_zero (qOf P.1) (fun i => i + 1)]
      exact (Subgroup.mem_inf.1 hj).1 _
    · rw [← lamY_zero (qOf P.1) (fun i => i + 1), ← lamY_zero (qOf P.1) (fun i => i + 1)]
      exact (Subgroup.mem_inf.1 hj).1 _
  · rw [if_neg hw]
    have h2 := (H.hTop P hw).2.1
    refine ⟨fun hx => ?_, h2 j hj _⟩
    have := h2 j⁻¹ (inv_mem hj) _ hx
    rwa [show j⁻¹ (j _) = _ from j.symm_apply_apply _] at this
end Levels
section Points
variable {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} (T : ChainData D u μ)
abbrev APt (i : ℕ) : Type := AmbientLatticeAvoidance.Pt (R := D.R) T.sel T.xi T.L T.w i
abbrev inG (w : T.Pr.vGs) : T.SB := by classical exact ⟨w.1, Finset.mem_union_left _ w.2⟩
abbrev inQ (P : QE T.sel (T.xi : Chr T.X.F T.X.E T.X.K)) : T.SB := by classical exact ⟨P.1, Finset.mem_union_right _ P.2⟩
structure Over (i : ℕ) (a : APt T i) (p : T.Lab i) : Prop where
  idx : p.1 = a.2.1
  lat : p.2.1.deco.1.N = a.1.deco.1.N
  fT : p.2.1.deco.1.f = a.1.deco.1.f
  frG : ∀ w : T.Pr.vGs, ∀ x ∈ stdAt T.X.E (D.R.N i) w.1, a.1.deco.1.be w (p.2.1.fr (inG T w) x) = redV w.1 x
  frQ : ∀ P, p.2.1.fr (inQ T P) = a.1.fr P
  cos : i + 1 = D.R.m → p.2.2 = a.2.2
  cos' : i + 1 ≠ D.R.m → a.2.2 = ∅ ∧ p.2.2 = Set.univ
theorem frsF_spec {i : ℕ} (a : ChPt (R := D.R) T.sel T.xi T.w i) (P : T.SB) (x : Sp T.X.E (D.R.N i)) :
    frsF T.sel T.xi a P x ∈ a.deco.1.at P.1 ↔ x ∈ stdAt T.X.E (D.R.N i) P.1 := by
  classical
  unfold frsF
  split_ifs with h
  · exact (GlobalTheory.T.decoration_lift_std_lattice_reduction _ _ _ _ a.deco ⟨P.1, h⟩).1 x
  · exact a.2 ⟨P.1, (Finset.mem_union.mp P.2).resolve_left h⟩ x
open Classical in

def up (i : ℕ) (a : APt T i) : T.Lab i :=
  (a.2.1, ⟨(a.1.deco.res (Finset.empty_subset _), frsF T.sel T.xi a.1), frsF_spec T a.1⟩,
    if i + 1 = D.R.m then a.2.2 else Set.univ)
variable {T}
end Points
section Moves
variable {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} (T : ChainData D u μ)
  (abelian₂ : HeightOneSpectrum (𝓞 T.X.E) → Submodule (𝓞 T.X.E) (Sp T.X.E (AmbientLatticeAvoidance.rkTop D.R)))
  (dep : HeightOneSpectrum (𝓞 T.X.E) → ℕ)
def TopSame : Prop := ∀ P : T.SB, T.lamTop P = abelian₂ P.1 ∧ T.depth P = dep P.1
def LocG (i : ℕ) (b : Option (T.L.β i)) (w : T.Pr.vGs) (h : GL (Fin (D.R.N i)) (𝓞 T.X.E ⧸ w.1.asIdeal)) (z : T.X.K) : Prop :=
  match b with
  | some al => ∃ hh : h ∈ (T.L.levG i al w).H, z = (((T.L.levG i al w).lam ⟨h, hh⟩ : T.X.Kˣ) : T.X.K)
  | none => ∃ κ : T.AutX i,
      AmbientLatticeAvoidance.TopLev T.Ch T.xi (D.R.N i) ((T.Pr.piT T.w : 𝓞 T.X.E) : T.X.E) abelian₂ dep T.cst.sharp w.1 κ z ∧
        ∀ x ∈ stdAt T.X.E (D.R.N i) w.1, redV w.1 (κ x) = h.1.mulVec (redV w.1 x)
def LocQ (i : ℕ) (b : Option (T.L.β i)) (P : QE T.sel (T.xi : Chr T.X.F T.X.E T.X.K)) (c : GLint T.X.E (D.R.N i) P.1)
    (z : T.X.K) : Prop :=
  match b with
  | some al => ∃ hc : c ∈ (T.L.levQ i al P).H, z = (((T.L.levQ i al P).lam ⟨c, hc⟩ : T.X.Kˣ) : T.X.K)
  | none => AmbientLatticeAvoidance.TopLev T.Ch T.xi (D.R.N i) ((T.Pr.piT T.w : 𝓞 T.X.E) : T.X.E) abelian₂ dep T.cst.sharp P.1 c.1 z
variable {T abelian₂ dep}
end Moves
section Classes
variable {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} {T : ChainData D u μ}
  {abelian₂ : HeightOneSpectrum (𝓞 T.X.E) → Submodule (𝓞 T.X.E) (Sp T.X.E (AmbientLatticeAvoidance.rkTop D.R))}
  {dep : HeightOneSpectrum (𝓞 T.X.E) → ℕ}
variable (T) in

def RepOver (rep : ∀ i, (D.chTw u μ).cls i → APt T i) : Prop := ∀ i ≤ D.R.m, ∀ c, Over T i (rep i c) (T.rep i c)
variable {rep : ∀ i, (D.chTw u μ).cls i → APt T i}
variable (T abelian₂ dep rep) in

def StabCard : Prop := ∀ i ≤ D.R.m, ∀ c, Nat.card ((D.chTw u μ).stab i c) =
  Nat.card {γ : UF T.X.E (D.R.N i) // ∃ z, AmbientLatticeAvoidance.Mov T.Ch T.sel T.xi T.cst T.L abelian₂ dep γ (rep i c) (rep i c) z}
end Classes
section Kernels
variable {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} {T : ChainData D u μ}
  {rep : ∀ i, (D.chTw u μ).cls i → APt T i}
variable (T rep) in

def RepUp : Prop := ∀ i c, T.rep i c = up T i (rep i c)
variable (T) in

def LatTie : Prop := ∀ i ≤ D.R.m, ∀ c, (T.O.lat i c).1 = T.s.lat (T.rep i c).2.1.deco.1.N
variable (T) in

def ThetaCalc : Prop :=
  ∀ i < D.R.m, T.amb.IndTieD (D.R.N i) (D.R.N (i + 1)) (Sall T.sel T.xi T.w) (cAof T.sel T.xi T.cst * cBof T.sel T.xi T.cst T.w) ∧
    ∀ N N', IsSdLat N → IsSdLat N' →
      0 < volC (a := D.R.N i) (b := D.R.N (i + 1)) T.amb.AA (Sall T.sel T.xi T.w) N N'
variable {abelian₂ : HeightOneSpectrum (𝓞 T.X.E) → Submodule (𝓞 T.X.E) (Sp T.X.E (AmbientLatticeAvoidance.rkTop D.R))}
  {dep : HeightOneSpectrum (𝓞 T.X.E) → ℕ}
def ChainA (T : ChainData D u μ) (Tw : TwForms D)
    (abelian₂ : HeightOneSpectrum (𝓞 T.X.E) → Submodule (𝓞 T.X.E) (Sp T.X.E (AmbientLatticeAvoidance.rkTop D.R)))
    (dep : HeightOneSpectrum (𝓞 T.X.E) → ℕ) (rep : ∀ i, (D.chTw u μ).cls i → APt T i) : Prop :=
  AmbientLatticeAvoidance.TopOk T.sel T.xi T.cst abelian₂ dep ∧
  AmbientLatticeAvoidance.ClsTie T.Ch T.sel T.xi T.cst T.L abelian₂ dep (D.chTw u μ) T.w rep ∧ StabCard T abelian₂ dep rep ∧
  AmbientLatticeAvoidance.FiTie T.s T.Ch T.sel T.xi T.cst T.L abelian₂ dep (D.chTw u μ) T.w rep T.O.frm (Tw.fm u μ) ∧
  AmbientLatticeAvoidance.RhoTie T.s T.Ch T.sel T.xi T.cst T.L (D.chTw u μ) T.w rep (TaylorLogMetric.chiRec D T.idl) ∧
  AmbientLatticeAvoidance.UnfTie T.s T.Ch T.sel T.xi T.cst T.L (D.chTw u μ) T.w rep T.O.frm T.amb T.O.dgen
end Kernels
end GlobalTheory.KFormsCmp


