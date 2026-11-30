-- Prove2me | Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T10:48:00.867706+00:00
-- url     : https://prove2.me/theorems/3e087a64-fa98-4daa-92f7-92d5a48327d5
-- title:
--   Exists Refill
-- statement:
--   Definitions and structural lemmas for Exists Refill, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsRefill.lean

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Theorems.hex_4c.hex_99.Thm_Formalism_BasicNotions_Eval_above
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_4f.hex_68.Thm_Formalism_HC_Frame_iota_bijective
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
namespace GlobalTheory.Refill
open Formalism.MainNotions.G
theorem bsH_orb {φ : Formalism.HC.Frame} (h t : φ.A) : ∃ i : ℕ, Arith.bsH h t + i • h = t := by
  classical
  unfold Arith.bsH
  split_ifs with hex
  · exact Nat.find_spec hex
  · exact ⟨0, by simp⟩
theorem bsH_step {φ : Formalism.HC.Frame} (h t : φ.A) : Arith.bsH h (t + h) = Arith.bsH h t := by
  classical
  have hiff : ∀ v : ℕ, (∃ i : ℕ, φ.ofNat v + i • h = t + h) ↔ ∃ i : ℕ, φ.ofNat v + i • h = t := by
    intro v
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i + (addOrderOf h - 1), ?_⟩
      have h1 : (addOrderOf h - 1) • h + h = 0 := by
        rw [← succ_nsmul, Nat.sub_add_cancel (addOrderOf_pos h), addOrderOf_nsmul_eq_zero]
      rw [add_nsmul, ← add_assoc, hi, add_assoc, add_comm h, h1, add_zero]
    · rintro ⟨i, hi⟩
      exact ⟨i + 1, by rw [succ_nsmul, ← add_assoc, hi]⟩
  have hex : ∃ v : ℕ, ∃ i : ℕ, φ.ofNat v + i • h = t := ⟨t.val, 0, by simp⟩
  have hex' : ∃ v : ℕ, ∃ i : ℕ, φ.ofNat v + i • h = t + h := ⟨(t + h).val, 0, by simp⟩
  unfold Arith.bsH
  rw [dif_pos hex, dif_pos hex']
  congr 1
  exact Nat.find_congr' (fun {v} => hiff v)
theorem plGG_inj (D : D7) : Function.Injective (plGG D) := by
  rintro ⟨a, s⟩ ⟨b, t⟩ h
  have h2 : D.R.iota s = D.R.iota t := by
    have := congrArg Prod.snd h
    cases a <;> cases b <;> exact this
  have h3 := D.R.iota_bijective.1 h2
  subst h3
  have h1 := congrArg (fun g => g.1.1) h
  cases a <;> cases b
  · rfl
  · exact absurd h1 (by simp [plGG, Formalism.HC.Frame.tau1, Formalism.HC.Frame.tau2])
  · exact absurd h1 (by simp [plGG, Formalism.HC.Frame.tau1, Formalism.HC.Frame.tau2])
  · rfl
theorem eTau_tauPl (D : D7) (z : Bool × HH D) : (D.eTau (tauPl D z) : D.R.GG) = plGG D z := by
  simp [tauPl]
theorem top_iff (D : D7) (z : Bool × HH D) : plGG D z ∈ D.host.topPlaces ↔ IsTopPl D z := by
  classical
  unfold Host.topPlaces IsTopPl
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, h⟩
    have : (false, t) = z := plGG_inj D h
    subst this
    exact ⟨rfl, ht⟩
  · rintro ⟨h1, h2⟩
    refine ⟨z.2, h2, ?_⟩
    simp [plGG, h1]
theorem thick_iff (D : D7) (z : Bool × HH D) : plGG D z ∈ D.host.thickPlaces ↔ IsThickPl D z := by
  classical
  unfold Host.thickPlaces IsThickPl
  rw [Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, h⟩
    have : (true, D.R.dig s + D.host.u0) = z := plGG_inj D h
    subst this
    exact ⟨rfl, s, hs, rfl⟩
  · rintro ⟨h1, s, h2, h3⟩
    refine ⟨s, h2, ?_⟩
    simp [plGG, h1, h3]
variable {D : D7}
open Classical in

def offC (L : SizeData₂ D) (j : ℕ) (z : Bool × HH D) : ℝ :=
  if j ∈ SizeData₂.lifts D then wPl D j z - (if z.1 = false ∧ z.2 ∈ D.host.TT then (bL L z.2 : ℝ) else 0)
  else if IsTopPl D z then L.sc.b' / L.sc.x else if IsThickPl D z then L.sc.b else L.sc.w'' D.R.n
theorem offC_top (L : SizeData₂ D) (j : ℕ) (z : Bool × HH D) (h : IsTopPl D z) :
    L.sc.b' / L.sc.x ≤ offC L j z ∧ offC L j z ≤ L.sc.b' / L.sc.x + L.etaSz := by
  have he := L.etaSz_pos
  unfold offC
  by_cases hj : j ∈ SizeData₂.lifts D
  · have h' : z.1 = false ∧ z.2 ∈ D.host.TT := h
    rw [if_pos hj, if_pos h']
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    have h3 := L.win_top j h1 h2 (tauPl D z) ⟨z.2, h.2⟩ (by rw [eTau_tauPl]; simp [plGG, h.1])
    unfold wPl bL
    rw [dif_pos h.2]
    constructor <;> linarith [h3.1, h3.2]
  · rw [if_neg hj, if_pos h]
    constructor <;> linarith
theorem offC_thick (L : SizeData₂ D) (j : ℕ) (z : Bool × HH D) (h : IsThickPl D z) :
    L.sc.b ≤ offC L j z ∧ offC L j z ≤ L.sc.b + L.etaSz + 1 := by
  have he := L.etaSz_pos
  have hn : ¬ IsTopPl D z := fun h' => by have := h'.1.symm.trans h.1; simp at this
  unfold offC
  by_cases hj : j ∈ SizeData₂.lifts D
  · have h' : ¬ (z.1 = false ∧ z.2 ∈ D.host.TT) := hn
    rw [if_pos hj, if_neg h', sub_zero]
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    exact L.win_thick j h1 h2 (tauPl D z) (by rw [eTau_tauPl, thick_iff]; exact h)
  · rw [if_neg hj, if_neg hn, if_pos h]
    constructor <;> linarith
theorem offC_thin (L : SizeData₂ D) (j : ℕ) (z : Bool × HH D) (h : IsThinPl D z) :
    L.sc.w'' D.R.n ≤ offC L j z ∧ offC L j z ≤ L.sc.w'' D.R.n + L.etaSz := by
  have he := L.etaSz_pos
  unfold offC
  by_cases hj : j ∈ SizeData₂.lifts D
  · have h' : ¬ (z.1 = false ∧ z.2 ∈ D.host.TT) := h.1
    rw [if_pos hj, if_neg h', sub_zero]
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    refine L.win_thin j h1 h2 (tauPl D z) ?_
    rw [eTau_tauPl]
    exact ⟨plGG_mem_Psi D z, by rw [top_iff]; exact h.1, by rw [thick_iff]; exact h.2⟩
  · rw [if_neg hj, if_neg h.1, if_neg h.2]
    constructor <;> linarith
def inst (L : SizeData₂ D) (K : Consts) (Ce : ℝ) : Inst D L where
  bs := Arith.bsH
  bs_orb := bsH_orb
  bs_step := bsH_step
  off := offC L
  off_top := offC_top L
  off_thin := offC_thin L
  off_thick := offC_thick L
  kapI := fun p n' TT a b => sInf (G.kapISet L K p n' TT a b)
  ep := fun p => ⌈Ce * (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 * Real.logb p L.sc.a⌉₊
theorem one_le_fill {L : SizeData₂ D} (X : Inst D L) (hw : 1 ≤ L.sc.w'' D.R.n) (j : ℕ) (z : Bool × HH D) :
    1 ≤ fill X (bL L) j z := by
  have hx := L.sc.one_lt_alt
  have hx0 : 0 < L.sc.x := by linarith
  have hn : (1 : ℝ) ≤ D.R.n := by
    have : 1 ≤ D.R.n := D.R.ord_pos
    exact_mod_cast this
  have hb : 1 ≤ L.sc.b := Real.one_le_exp (by unfold Scale.L; positivity)
  have hb' : 0 < L.sc.b' := by unfold Scale.b' Scale.a Scale.X'; positivity
  have hw' : L.sc.w'' D.R.n ≤ L.sc.b' / L.sc.x := div_le_div_of_nonneg_left hb'.le hx0 (by nlinarith)
  unfold fill
  by_cases h1 : IsTopPl D z
  · have h' : z.1 = false ∧ z.2 ∈ D.host.TT := h1
    rw [if_pos h']
    unfold bL
    rw [dif_pos h1.2]
    linarith [(X.off_top j z h1).1, L.bT_ge ⟨z.2, h1.2⟩]
  · have h' : ¬ (z.1 = false ∧ z.2 ∈ D.host.TT) := h1
    rw [if_neg h', zero_add]
    by_cases h2 : IsThickPl D z
    · linarith [(X.off_thick j z h2).1]
    · linarith [(X.off_thin j z ⟨h1, h2⟩).1]
theorem VV_empty {L : SizeData₂ D} (X : Inst D L) (K : Consts) (a b : HH D → ℤ) (p : ℕ) (h : ¬ Cand D L K p) :
    VV X K a b p = ∅ := by
  unfold VV
  rw [if_neg (fun h' => h h'.1)]
theorem tau_eq_zero_of_not_candidate {L : SizeData₂ D} (X : Inst D L) (K : Consts) (a b : HH D → ℤ) (p : ℕ) (h : ¬ Cand D L K p) :
    tauP X K a b p = 0 := by
  unfold tauP
  rw [if_pos (VV_empty X K a b p h)]
theorem ioP_eq_zero_of_not_cand {L : SizeData₂ D} (X : Inst D L) (K : Consts) (a b : HH D → ℤ) (p : ℕ) (h : ¬ Cand D L K p) :
    ioP X K a b p = 0 := by
  unfold ioP
  rw [dif_neg (by rw [VV_empty X K a b p h]; simp)]
def Big (L : SizeData₂ D) (S : Finset D.what₂.places.Pl) : Prop :=
  ∀ w, w ∉ S → L.sc.X'' D.R.n < (D.what₂.places.resChar w : ℝ) ∧
    D.what₂.places.resChar w ∉ ({D.host.g 0, D.host.g 1} : Finset ℕ) ∧ D.what₂.places.resChar w ≠ D.host.d ∧
    (∀ u, D.what₂.places.resChar w ≠ (D.mem u).A.T ∧ ¬ D.what₂.places.resChar w ∣ (D.mem u).C.DGam) ∧
    D.what₂.muAt w = D.what₂.mu0
open Classical in

def refill (L : SizeData₂ D) (X : Inst D L) (K : Consts) (Cr : ℝ) (EX : ErrX D) (c : ErrC) (S : Finset D.what₂.places.Pl)
    (hS : Big L S) (hA : HostArith D.host) (hw : 1 ≤ L.sc.w'' D.R.n) (hX : L.sc.X' ≤ L.sc.X'' D.R.n)
    (hu : ∀ w, D.what₂.muAt w = D.what₂.mu0 → ∀ j ∈ SizeData₂.lifts D, Fval L j w = 0) : SizeData₂ D :=
  { L with
    supp := S
    gain := fun j w => if IsResidueClassZero D (D.what₂.places.resChar w) ∨ IsSg D (D.what₂.places.resChar w) then
      gainP X K (aL L) (bL L) (D.what₂.places.resChar w) j else 0
    F := fun j w => Fval L j w
    E := fun u j w => Eval L EX K c u j w
    tau := fun w => tauP X K (aL L) (bL L) (D.what₂.places.resChar w)
    io := fun w => ioP X K (aL L) (bL L) (D.what₂.places.resChar w)
    gain_supp := fun j w h => by
      unfold gainP
      rw [if_pos (Or.inr (hS w h).1), ite_self]
    F_supp := fun j w h => FvalP_above L j (hS w h).1 (hS w h).2.1 (hS w h).2.2.1
    E_supp := fun u j w h => Eval_above L EX K c u j w (hS w h).1 ((hS w h).2.2.2.1 u).1 (hS w h).2.1 (hS w h).2.2.1
      ((hS w h).2.2.2.1 u).2
    tau_supp := fun w h => tau_eq_zero_of_not_candidate X K _ _ _ (fun hc => by linarith [hc.2.1, (hS w h).1])
    io_supp := fun w h => ioP_eq_zero_of_not_cand X K _ _ _ (fun hc => by linarith [hc.2.1, (hS w h).1])
    gain_g := fun j w h => by
      have h1 : D.host.cls (D.what₂.places.resChar w) = .splitK := by
        refine hA.2.2.2 _ ?_
        rcases Finset.mem_insert.1 h with h | h
        · rw [h]; exact D.host.g_level 0
        · rw [Finset.mem_singleton.1 h]; exact D.host.g_level 1
      refine if_neg ?_
      rintro (h2 | h2) <;> exact absurd (h1.symm.trans h2) (by decide)
    untwisted := fun w h j h1 h2 => ⟨(L.untwisted w h j h1 h2).1, hu w h j (Finset.mem_Icc.2 ⟨h1, h2⟩)⟩
    not_inert := fun w h1 h2 => ⟨fun j => if_neg (fun h => h.elim h2 h1), tau_eq_zero_of_not_candidate X K _ _ _ (fun hc => h2 hc.2.2.1),
      ioP_eq_zero_of_not_cand X K _ _ _ (fun hc => h2 hc.2.2.1)⟩
    drop := {p | NoGain X K Cr p ∧ ∀ u, p ≠ (D.mem u).A.T}
    drop_alt := fun u h => h.2 u rfl
    F_conj := fun j w => Fval_conj L j w
    F_above := fun j _ h1 h2 h3 => FvalP_above L j h1 h2 h3
    TTw := fun w => Finset.univ.filter (fun t => (t : HH D) ∈ TTP X K (aL L) (bL L) (D.what₂.places.resChar w))
    TTw_full := fun w h => by
      refine Finset.filter_true_of_mem (fun t _ => ?_)
      unfold TTP
      rw [if_pos h]
      exact t.2
    wPart := fun j t p e => fill X (bL L) j (partner D p t e)
    wPart_ge := fun j t p e => one_le_fill X hw j _ }
end GlobalTheory.Refill
end


