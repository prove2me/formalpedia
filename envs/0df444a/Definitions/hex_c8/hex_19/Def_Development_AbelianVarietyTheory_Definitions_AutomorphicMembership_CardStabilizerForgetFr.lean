-- Prove2me | Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T22:52:38.055013+00:00
-- url     : https://prove2.me/theorems/c819cff1-3a44-5e0e-a890-0c7f07a7bc60
-- title:
--   Card Stabilizer Forget Fr
-- statement:
--   Definitions and structural lemmas for Card Stabilizer Forget Fr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CardStabilizerForgetFr.lean

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_6a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimes
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_39.hex_94.Thm_Formalism_L2_Col_DecoSet_til_val
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
import Theorems.hex_bb.hex_15.Thm_Formalism_L2_Col_piT_notMem_vGs
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_31.hex_62.Thm_GlobalTheory_FrameDeco_exists_deco_of_frames
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_TopStep_isLiftFr_tilH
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
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Lev
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ}
def levRed (P : HeightOneSpectrum (𝓞 E)) (l : Lev (𝓞 E ⧸ P.asIdeal) K n) : LevI E K n P where
  H := l.H.comap (redGL n P)
  lam := l.lam.comp ((redGL n P).subgroupComap l.H)
instance levRed_finiteIndex (P : HeightOneSpectrum (𝓞 E)) (l : Lev (𝓞 E ⧸ P.asIdeal) K n) : (levRed P l).H.FiniteIndex := by
  haveI : Finite (𝓞 E ⧸ P.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ P.ne_bot
  haveI : (redGL (E := E) n P).ker.FiniteIndex := Subgroup.finiteIndex_ker _
  exact Subgroup.finiteIndex_of_le (H := (redGL (E := E) n P).ker) (Subgroup.ker_le_comap _ _)
variable {Q : Finset (HeightOneSpectrum (𝓞 E))}
def levRedFam (Θ : LevFam E K n Q) : LevQFam E K n Q := fun P => levRed P.1 (Θ P)
end Lev
section Forget
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
open Classical in

def frBe (P : HeightOneSpectrum (𝓞 E)) (f : Sp E n ≃ₗ[E] Sp E n) (x : Sp E n) : Fin n → 𝓞 E ⧸ P.asIdeal :=
  if f.symm x ∈ stdAt E n P then redV P (f.symm x) else 0
theorem frBe_off {P : HeightOneSpectrum (𝓞 E)} (f : Sp E n ≃ₗ[E] Sp E n) {x : Sp E n} (hx : f.symm x ∉ stdAt E n P) :
    frBe P f x = 0 := if_neg hx
theorem be_eq_frBe {d : Deco E n ST SG} (hd : d.Ok) {w : SG} {f : Sp E n ≃ₗ[E] Sp E n} (hf : IsLiftFr d w f) :
    d.be w = frBe w.1 f := by
  funext x
  by_cases hx : f.symm x ∈ stdAt E n w.1
  · conv_lhs => rw [← f.apply_symm_apply x, hf.2 _ hx]
    exact (if_pos hx).symm
  · rw [frBe_off f hx]
    refine hd.be_off w x fun h => hx ((hf.1 _).1 ?_)
    rwa [LinearEquiv.apply_symm_apply]
abbrev rightOf (w : uSG SG Q) (h : w.1 ∉ SG) : Q := ⟨w.1, by classical exact (Finset.mem_union.mp w.2).resolve_left h⟩
abbrev inLeft (Q : Finset (HeightOneSpectrum (𝓞 E))) (w : SG) : uSG SG Q := ⟨w.1, by classical exact Finset.mem_union_left _ w.2⟩
abbrev inRight (SG : Finset (HeightOneSpectrum (𝓞 E))) (P : Q) : uSG SG Q := ⟨P.1, by classical exact Finset.mem_union_right _ P.2⟩
open Classical in

def forgetDeco (p : DecoF E n ST SG Q) : Deco E n ST (uSG SG Q) where
  N := p.deco.1.N
  f := p.deco.1.f
  be w := if h : w.1 ∈ SG then p.deco.1.be ⟨w.1, h⟩ else frBe w.1 (p.fr (rightOf w h))
theorem forgetDeco_be_of_mem (p : DecoF E n ST SG Q) (w : uSG SG Q) (h : w.1 ∈ SG) :
    (forgetDeco p).be w = p.deco.1.be ⟨w.1, h⟩ := dif_pos h
theorem forgetDeco_be_of_not (p : DecoF E n ST SG Q) (w : uSG SG Q) (h : w.1 ∉ SG) :
    (forgetDeco p).be w = frBe w.1 (p.fr (rightOf w h)) := dif_neg h
theorem forgetDeco_ok (p : DecoF E n ST SG Q) : (forgetDeco p).Ok := by
  obtain ⟨⟨⟨N, f, be⟩, hd⟩, hN, -, hbe⟩ := GlobalTheory.FrameDeco.exists_deco_of_frames E n ST Q
    (p.deco.res (Finset.empty_subset _)) p.fr p.2
  obtain rfl : N = p.deco.1.N := hN
  have e : ∀ P : Q, frBe P.1 (p.fr P) = be P := fun P => (be_eq_frBe hd ⟨p.2 P, hbe P⟩).symm
  have hp := p.deco.2
  refine ⟨hp.lat, hp.uni, hp.f_add, hp.f_smul, hp.f_off, hp.f_ne, fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_,
    fun w => ?_⟩ <;> by_cases h : w.1 ∈ SG
  · rw [forgetDeco_be_of_mem p w h]; exact hp.be_add ⟨w.1, h⟩
  · rw [forgetDeco_be_of_not p w h, e (rightOf w h)]; exact hd.be_add (rightOf w h)
  · rw [forgetDeco_be_of_mem p w h]; exact hp.be_smul ⟨w.1, h⟩
  · rw [forgetDeco_be_of_not p w h, e (rightOf w h)]; exact hd.be_smul (rightOf w h)
  · rw [forgetDeco_be_of_mem p w h]; exact hp.be_off ⟨w.1, h⟩
  · rw [forgetDeco_be_of_not p w h, e (rightOf w h)]; exact hd.be_off (rightOf w h)
  · rw [forgetDeco_be_of_mem p w h]; exact hp.be_surj ⟨w.1, h⟩
  · rw [forgetDeco_be_of_not p w h, e (rightOf w h)]; exact hd.be_surj (rightOf w h)
  · rw [forgetDeco_be_of_mem p w h]; exact hp.be_ker ⟨w.1, h⟩
  · rw [forgetDeco_be_of_not p w h, e (rightOf w h)]; exact hd.be_ker (rightOf w h)
def forgetFr (p : DecoF E n ST SG Q) : DecoSet E n ST (uSG SG Q) := ⟨forgetDeco p, forgetDeco_ok p⟩
variable (E n SG Q) in
open Classical in

def redGQ : GLG E n SG × GLQ E n Q →* GLG E n (uSG SG Q) where
  toFun a w := if h : w.1 ∈ SG then a.1 ⟨w.1, h⟩ else redGL n w.1 (a.2 (rightOf w h))
  map_one' := by
    funext w
    by_cases h : w.1 ∈ SG <;> simp [h]
  map_mul' a b := by
    funext w
    by_cases h : w.1 ∈ SG <;> simp [h]
theorem redGQ_of_mem (a : GLG E n SG × GLQ E n Q) (w : uSG SG Q) (h : w.1 ∈ SG) :
    redGQ E n SG Q a w = a.1 ⟨w.1, h⟩ := dif_pos h
theorem redGQ_of_not (a : GLG E n SG × GLQ E n Q) (w : uSG SG Q) (h : w.1 ∉ SG) :
    redGQ E n SG Q a w = redGL n w.1 (a.2 (rightOf w h)) := dif_neg h
theorem forgetFr_base [NeZero n] : forgetFr (DecoF.base E n ST SG Q) = DecoSet.base E n ST (uSG SG Q) := by
  apply Subtype.ext
  ext1
  · rfl
  · rfl
  · funext w
    by_cases h : w.1 ∈ SG
    · exact forgetDeco_be_of_mem _ w h
    · exact forgetDeco_be_of_not _ w h
end Forget
section Groups
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (Λ : LevFam X.E X.K n SG) (Θ : LevFam X.E X.K n Q)
theorem redGQ_mem (h : Λ.grp) (c : (levRedFam Θ).grp) (w : uSG SG Q) :
    redGQ X.E n SG Q (h.1, c.1) w ∈ (Λ.glue Θ w).H := by
  by_cases hw : w.1 ∈ SG
  · rw [redGQ_of_mem _ w hw, LevFam.glue_of_mem _ _ w hw]
    exact h.2 ⟨w.1, hw⟩ (Set.mem_univ _)
  · rw [redGQ_of_not _ w hw, LevFam.glue_of_not _ _ w hw]
    exact c.2 (rightOf w hw) (Set.mem_univ _)
def redFG : FrmG Λ (levRedFam Θ) →* FormG (Λ.glue Θ).inv where
  toFun g := (g.1, ⟨redGQ X.E n SG Q (g.2.1.1, g.2.2.1), fun w _ => redGQ_mem Λ Θ g.2.1 g.2.2 w⟩)
  map_one' := Prod.ext rfl (Subtype.ext (map_one (redGQ X.E n SG Q)))
  map_mul' a b := Prod.ext rfl (Subtype.ext (map_mul (redGQ X.E n SG Q) (a.2.1.1, a.2.2.1) (b.2.1.1, b.2.2.1)))
variable (X n ST SG Q) in

def trivPt : DecoF X.E n ST SG Q ≃ PtY ST SG Q (Ys.triv X n) where
  toFun p := ⟨(p, ∅), rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl (Eq.symm p.2))
end Groups
section Til
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
open Classical in

def unitOf (pi : 𝓞 E) : Eˣ := if h : (pi : E) = 0 then 1 else Units.mk0 _ h
omit [StarRing E] in

theorem unitOf_val {pi : 𝓞 E} {P : HeightOneSpectrum (𝓞 E)} (h : pi ∉ P.asIdeal) : (unitOf pi : E) = pi := by
  have h0 : (pi : E) ≠ 0 := fun h0 => h (by
    rw [RingOfIntegers.coe_eq_zero_iff.1 h0]
    exact zero_mem _)
  rw [unitOf, dif_neg h0]
  rfl
open Classical in

def tilFr (pi : 𝓞 E) (p : DecoF E n ∅ SG Q) : DecoF E N ST SG Q :=
  if h : ∀ (P : Q) (x : Sp E N),
      sumE hN (p.fr P) (unitOf pi) x ∈ (DecoSet.tilH (ST := ST) hN pi p.deco).1.at P.1 ↔ x ∈ stdAt E N P.1
  then ⟨(DecoSet.tilH hN pi p.deco, fun P => sumE hN (p.fr P) (unitOf pi)), h⟩
  else @DecoF.base E _ _ _ N ST SG Q ⟨by omega⟩
variable (E Q) in

def extQ : GLQ E n Q →* GLQ E N Q := MonoidHom.pi fun P => (extI hN P.1).comp (Pi.evalMonoidHom _ P)
variable {pi : 𝓞 E} (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal) (hG : ∀ w : SG, pi ∉ w.1.asIdeal) (hQ : ∀ P : Q, pi ∉ P.1.asIdeal)
include hT in

theorem tilH_N_f {SG' : Finset (HeightOneSpectrum (𝓞 E))} (hG : ∀ w : SG, pi ∉ w.1.asIdeal) (hG' : ∀ w : SG', pi ∉ w.1.asIdeal)
    (d : DecoSet E n ∅ SG) (d' : DecoSet E n ∅ SG') (h : d.1.N = d'.1.N) :
    (DecoSet.tilH (ST := ST) hN pi d).1.N = (DecoSet.tilH (ST := ST) hN pi d').1.N ∧
      (DecoSet.tilH (ST := ST) hN pi d).1.f = (DecoSet.tilH (ST := ST) hN pi d').1.f := by
  subst hN
  have e : (DecoSet.tilH (ST := ST) rfl pi d).1 = d.1.til pi := DecoSet.til_val d hT hG
  have e' : (DecoSet.tilH (ST := ST) rfl pi d').1 = d'.1.til pi := DecoSet.til_val d' hT hG'
  rw [e, e']
  obtain ⟨⟨M, f, be⟩, hd⟩ := d
  obtain ⟨⟨M', f', be'⟩, hd'⟩ := d'
  obtain rfl : M = M' := h
  exact ⟨rfl, rfl⟩
include hT hG hQ
theorem tilFr_fits (p : DecoF E n ∅ SG Q) (P : Q) (x : Sp E N) :
    sumE hN (p.fr P) (unitOf pi) x ∈ (DecoSet.tilH (ST := ST) hN pi p.deco).1.at P.1 ↔ x ∈ stdAt E N P.1 := by
  obtain ⟨d, hN', -, hbe⟩ := GlobalTheory.FrameDeco.exists_deco_of_frames E n ∅ Q (p.deco.res (Finset.empty_subset _)) p.fr p.2
  have hd : IsLiftFr d.1 P (p.fr P) := ⟨fun y => by rw [Deco.at, hN']; exact p.2 P y, hbe P⟩
  have h1 := (isLiftFr_tilH hN d hT hQ P hd (unitOf pi) (unitOf_val (hQ P))).1 x
  rwa [Deco.at, (tilH_N_f hN hT hQ hG d p.deco hN').1] at h1
theorem tilFr_eq (p : DecoF E n ∅ SG Q) : tilFr (ST := ST) hN pi p =
    (⟨(DecoSet.tilH hN pi p.deco, fun P => sumE hN (p.fr P) (unitOf pi)), tilFr_fits hN hT hG hQ p⟩ : DecoF E N ST SG Q) :=
  dif_pos (tilFr_fits hN hT hG hQ p)
theorem tilFr_fr (p : DecoF E n ∅ SG Q) (P : Q) : (tilFr (ST := ST) hN pi p).fr P = sumE hN (p.fr P) (unitOf pi) := by
  exact congrArg (fun x => DecoF.fr x P) (tilFr_eq hN hT hG hQ p)
theorem tilFr_fr_last (p : DecoF E n ∅ SG Q) (P : Q) :
    (tilFr (ST := ST) hN pi p).fr P (Pi.single (Br.iL hN) 1) = Pi.single (Br.iL hN) (pi : E) := by
  have h0 : ∀ t : E, prH E hN (Pi.single (Br.iL hN) t) = 0 := fun t => funext fun i => by
    have h : Br.iC hN i ≠ Br.iL hN := fun h => absurd (congrArg Fin.val h) i.2.ne
    rw [prH_apply, Pi.single_eq_of_ne h]
    rfl
  rw [tilFr_fr hN hT hG hQ]
  refine ext_prH hN ?_ ?_
  · rw [prH_sumE, h0, h0, map_zero]
  · rw [sumE_last, unitOf_val (hQ P), Pi.single_eq_same, Pi.single_eq_same, mul_one]
end Til
section XStep
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
variable (R) in

def levQX : LevQFam X.E X.K (R.N R.m - 1) (QE sel (mu : Chr X.F X.E X.K)) :=
  levRedFam (rowTyQ R (mu : Chr X.F X.E X.K) (QE sel (mu : Chr X.F X.E X.K)))
variable (Pr R) in

abbrev XPt : Type := DecoF X.E (R.N R.m - 1) ∅ Pr.vGs (QE sel (mu : Chr X.F X.E X.K))
@[reducible] def stepX (P : LevFam X.E X.K R.r Pr.vGs) : GStep X.E X.K (R.N R.m - 1) :=
  stepY ∅ (Ys.triv X _) Unit (fun _ => rowTyG Ch P) (fun _ => levQX R sel mu) fun _ => True
def toRow : XPt Pr R sel mu → RowPt Pr R sel mu := forgetFr
def tilF (u : Pr.Word) : XPt Pr R sel mu → ChPt (R := R) sel mu u R.m := tilFr (N_m_succ R) (Pr.piT u)
def toRowG (P : LevFam X.E X.K R.r Pr.vGs) : FrmG (rowTyG Ch P) (levQX R sel mu) →* FormG (rowTy Ch sel mu P).inv :=
  redFG (rowTyG Ch P) (rowTyQ R (mu : Chr X.F X.E X.K) (QE sel (mu : Chr X.F X.E X.K)))
variable (P : LevFam X.E X.K R.r Pr.vGs)
section Disj
variable (hd : Disjoint Pr.vGs (QE sel (mu : Chr X.F X.E X.K)))
include hd
end Disj
section TilF
variable (hPr : Pr.Ok) (u : Pr.Word) (hQ : ∀ P : QE sel (mu : Chr X.F X.E X.K), Pr.piT u ∉ P.1.asIdeal)
include hPr hQ
end TilF
instance neZero_rankX (R : Ranks) : NeZero (R.N R.m - 1) := ⟨by
  have h1 := r_le_X' R
  have h2 := R.m_add_three_le_k
  unfold Ranks.r at h1
  omega⟩
example : Nonempty ((stepX Ch sel mu P).D ()) := ⟨trivPt X _ _ _ _ (DecoF.base _ _ _ _ _)⟩
example : toRow sel mu (DecoF.base _ _ _ _ _ : XPt Pr R sel mu) = DecoSet.base _ _ _ _ := forgetFr_base
example (Q : QE sel (mu : Chr X.F X.E X.K)) (k : (levQX R sel mu Q).H) :
    (levQX R sel mu Q).lam k * lamQP (mu : Chr X.F X.E X.K) Q.1 (R.N R.m - 1) R.r (R.m * R.t) ⟨redGL _ Q.1 k.1, k.2⟩ = 1 :=
  inv_mul_cancel _
example (hPr : Pr.Ok) (u : Pr.Word) (hQ : ∀ P : QE sel (mu : Chr X.F X.E X.K), Pr.piT u ∉ P.1.asIdeal) (p : XPt Pr R sel mu)
    (Q : QE sel (mu : Chr X.F X.E X.K)) :
    (tilF sel mu u p).fr Q (Pi.single (Br.iL (N_m_succ R)) 1) = Pi.single (Br.iL (N_m_succ R)) (Pr.piT u : X.E) :=
  tilFr_fr_last _ (conj_piT_notMem hPr u) (piT_notMem_vGs hPr u) hQ p Q
end XStep
end GlobalTheory.Mem.Col2


