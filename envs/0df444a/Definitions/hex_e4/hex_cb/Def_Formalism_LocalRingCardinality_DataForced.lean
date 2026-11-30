-- Prove2me | Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
-- name    : Formalism_LocalRingCardinality_DataForced
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T03:25:31.005309+00:00
-- url     : https://prove2.me/theorems/e4cb2ee2-0e11-40d3-82b2-59bebc3b615c
-- title:
--   Data Forced
-- statement:
--   Definitions and structural lemmas for Data Forced, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_39.hex_42.Thm_Formalism_FrobeniusOrbits_mem_Psi_iff
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_ae.Thm_Formalism_HC_Frame_mem_Psi_iff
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
noncomputable section
namespace Formalism.BasicNotions
open Formalism.FrobeniusOrbits Formalism.MainNotions.G
open scoped BigOperators
theorem plGG_mem_Psi (D : D7) (z : Bool × HH D) : plGG D z ∈ D.R.Psi := by
  unfold plGG
  split <;> exact (Formalism.HC.Frame.mem_Psi_iff _).2 rfl
def tauPl (D : D7) (z : Bool × HH D) : D.what₂.Tau := D.eTau.symm ⟨plGG D z, plGG_mem_Psi D z⟩
def wPl (D : D7) (j : ℕ) (z : Bool × HH D) : ℝ := wj D j (tauPl D z)
def posPl (D : D7) (p : ℕ) (z : Bool × HH D) (e : ℕ) : Bool × HH D :=
  (xor z.1 (partner D p z.2 e).1, (partner D p z.2 e).2)
instance nP_neZero (D : D7) (p : ℕ) : NeZero (nP D p) := by
  refine ⟨?_⟩
  unfold nP
  split
  · exact (Nat.mul_pos two_pos (addOrderOf_pos _)).ne'
  · exact (addOrderOf_pos _).ne'
def FOrb (D : D7) (j p : ℕ) (z : Bool × HH D) : ℝ :=
  lpF p (nP D p) (fun s => ((D.R.k : ℝ) - 1) * wPl D j (posPl D p z s.val))
open Classical in

def FInert (D : D7) (j p : ℕ) : ℝ :=
  if IsResidueClassZero D p ∧ hP D p = 0 then ∑ τ : D.what₂.Tau, ((D.R.k : ℝ) - 1) * wj D j τ / ((p : ℝ) ^ 2 - 1)
  else (∑ z : Bool × HH D, FOrb D j p z) / (nP D p : ℝ)
def FRamD (D : D7) (j : ℕ) : ℝ :=
  -(((D.R.k : ℝ) - 1) / 2) * ∑ t : HH D, min (wPl D j (false, t)) (wPl D j (true, t))
def fockDeg (D : D7) (j : ℕ) : ℤ :=
  ∑ τ : D.what₂.Tau, ((∑ a, |D.what₂.kaBig j τ a|) + ∑ a, |D.what₂.kaSmall j τ a|)
def FTypeG (D : D7) (j : ℕ) : ℝ := -((fockDeg D j : ℝ)) / 2
open Classical in

def FvalP {D : D7} (L : SizeData₂ D) (j p : ℕ) : ℝ :=
  if p ∈ L.gTypes then FTypeG D j
  else if D.host.cls p = PrimeClass.ramD then FRamD D j
  else if (IsResidueClassZero D p ∨ IsSg D p) ∧ (p : ℝ) ≤ L.sc.X'' D.R.n then FInert D j p
  else 0
def Fval {D : D7} (L : SizeData₂ D) (j : ℕ) (w : D.what₂.places.Pl) : ℝ := FvalP L j (D.what₂.places.resChar w)
def SizeData₂.FDef {D : D7} (L : SizeData₂ D) : Prop :=
  ∀ j ∈ SizeData₂.lifts D, ∀ w, L.F j w = Fval L j w
theorem cls_ramD {D : D7} {p : ℕ} (h : D.host.cls p = PrimeClass.ramD) : p = D.host.d := by
  unfold Host.cls primeClass at h
  split_ifs at h <;> simp_all
section Cases
variable {D : D7} (L : SizeData₂ D) (j : ℕ) {p : ℕ}
theorem FvalP_above (hX : L.sc.X'' D.R.n < (p : ℝ)) (hg : p ∉ L.gTypes) (hd : p ≠ D.host.d) : FvalP L j p = 0 := by
  unfold FvalP
  rw [if_neg hg, if_neg (fun h => hd (cls_ramD h)), if_neg (fun h => absurd h.2 (not_le.2 hX))]
end Cases
theorem addVal_natCast_nonneg {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) (n : ℕ) : 0 ≤ v (n : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact le_trans (le_min ih (by rw [v.map_one])) (v.map_add _ _)
theorem resChar_conj (D : D7) (w : D.what₂.places.Pl) :
    D.what₂.places.resChar (D.what₂.places.conj w) = D.what₂.places.resChar w := by
  by_contra hne
  set v := D.what₂.places.val (D.what₂.places.conj w) with hv
  set q := D.what₂.places.resChar (D.what₂.places.conj w) with hq
  set p := D.what₂.places.resChar w with hp
  have hqpr : q.Prime := D.what₂.places.resChar_prime _
  have hppr : p.Prime := D.what₂.places.resChar_prime _
  have hvq : 0 < v (q : D.what₂.LL) := by
    rw [hv, hq, D.what₂.places.val_resChar]
    exact_mod_cast D.what₂.places.ramIdx_pos _
  have hvp : 0 < v (p : D.what₂.LL) := by
    rw [hv, D.conj_val, star_natCast, hp, D.what₂.places.val_resChar]
    exact_mod_cast D.what₂.places.ramIdx_pos _
  obtain ⟨c, -, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime ((Nat.coprime_primes hppr hqpr).2 (fun h => hne h.symm)) hqpr.one_lt
  have h1 : ((p * c : ℕ) : D.what₂.LL) - ((q * (p * c / q) : ℕ) : D.what₂.LL) = 1 := by
    have := Nat.div_add_mod (p * c) q
    rw [hc] at this
    rw [sub_eq_iff_eq_add, add_comm]
    exact_mod_cast this.symm
  have h2 : 0 < v ((p * c : ℕ) : D.what₂.LL) := by
    rw [Nat.cast_mul, v.map_mul]
    exact add_pos_of_pos_of_nonneg hvp (addVal_natCast_nonneg v c)
  have h3 : 0 < v ((q * (p * c / q) : ℕ) : D.what₂.LL) := by
    rw [Nat.cast_mul, v.map_mul]
    exact add_pos_of_pos_of_nonneg hvq (addVal_natCast_nonneg v _)
  have h4 := v.map_sub ((p * c : ℕ) : D.what₂.LL) ((q * (p * c / q) : ℕ) : D.what₂.LL)
  rw [h1, v.map_one] at h4
  exact absurd (lt_of_lt_of_le (lt_min h2 h3) h4) (lt_irrefl _)
theorem Fval_conj {D : D7} (L : SizeData₂ D) (j : ℕ) (w : D.what₂.places.Pl) :
    Fval L j (D.what₂.places.conj w) = Fval L j w := by
  unfold Fval
  rw [resChar_conj]
def SizeData₂.withFval {D : D7} (L : SizeData₂ D) (hs : ∀ j w, w ∉ L.supp → Fval L j w = 0)
    (hu : ∀ w, D.what₂.muAt w = D.what₂.mu0 → ∀ j, 1 ≤ j → j ≤ D.R.m → Fval L j w = 0) : SizeData₂ D :=
  { L with
    F := fun j w => Fval L j w
    F_supp := hs
    untwisted := fun w h j h1 h2 => ⟨(L.untwisted w h j h1 h2).1, hu w h j h1 h2⟩
    F_conj := fun j w => Fval_conj L j w
    F_above := fun j _ h1 h2 h3 => FvalP_above L j h1 h2 h3 }
def SizeData₂.FockDegSize {D : D7} (L : SizeData₂ D) (C : ℝ) : Prop :=
  ∀ j ∈ SizeData₂.lifts D, |(fockDeg D j : ℝ) - ∑ τ : D.what₂.Tau, ((D.R.k : ℝ) - 1) * wj D j τ| ≤
    C * (D.R.f : ℝ) * ((D.R.k : ℝ) * L.Sc + (D.R.m : ℝ) * L.etaSz)
def SizeData₂.FRamDSize {D : D7} (L : SizeData₂ D) : Prop :=
  ∀ j ∈ SizeData₂.lifts D, |FRamD D j| ≤ (D.R.f : ℝ) * D.R.k * L.sc.b'
def FInertGe (D : D7) : Prop :=
  ∀ j ∈ SizeData₂.lifts D, ∀ p : ℕ, p.Prime → (IsResidueClassZero D p ∨ IsSg D p) → (∀ τ : D.what₂.Tau, 0 ≤ wj D j τ) →
    ∑ τ : D.what₂.Tau, ((D.R.k : ℝ) - 1) * wj D j τ / ((p : ℝ) ^ 2 - 1) ≤ FInert D j p
end Formalism.BasicNotions
end


