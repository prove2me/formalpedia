-- Prove2me | Definitions.hex_a0.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_XiAtPenultimateEqXiCpl1
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_XiAtPenultimateEqXiCpl1
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:42:45.564758+00:00
-- url     : https://prove2.me/theorems/a09f7f2b-30b3-528f-a73e-4c3ad619ca62
-- title:
--   Xi At Penultimate Eq Xi Cpl1
-- statement:
--   Definitions and structural lemmas for Xi At Penultimate Eq Xi Cpl1, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/XiAtPenultimateEqXiCpl1.lean

import Mathlib
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
section Cast
def castSp (E : Type) [Field E] {a b : ℕ} (h : a = b) : Sp E a →ₗ[E] Sp E b := LinearMap.funLeft E E (Fin.cast h.symm)
def castV {ι : Type} {a b b' : ℕ} (h : b = b') (z : VCx ι a b) : VCx ι a b' := fun τ r c => z τ (Fin.cast h.symm r) c
end Cast
section Chain
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
variable {sel mu L} in

def Idx.get {j : ℕ} (b : Idx sel mu L j) (h : j < R.m) : L.β j := b.1.get (b.2.2 h)
variable {sel mu L} in

def Idx.of {j : ℕ} (al : L.β j) (h : j < R.m) : Idx sel mu L j := ⟨some al, iff_of_true rfl h⟩
def Idx.top {j : ℕ} (h : R.m ≤ j) : Idx sel mu L j := ⟨none, iff_of_false (by simp) (by omega)⟩
variable {sel mu L} in

theorem Idx.some_get {j : ℕ} (b : Idx sel mu L j) (h : j < R.m) : some (b.get h) = b.1 := Option.some_get _
variable {sel mu L} in

theorem Idx.get_eq {j : ℕ} {b : Idx sel mu L j} {al : L.β j} (e : b.1 = some al) (h : j < R.m) : b.get h = al :=
  Option.some_injective _ ((b.some_get h).trans e)
variable (R) in

abbrev PtAt (u : Pr.Word) (j : ℕ) : Type :=
  PtY (Pr.vT u) Pr.vGs (QE sel (mu : Chr X.F X.E X.K)) (ysAt R sel mu cst j)
theorem ysAt_ys_of_eq {j : ℕ} (h : j + 1 = R.m) (N : Submodule (𝓞 X.E) (Sp X.E (R.N j))) :
    (ysAt R sel mu cst j).ys N = ybSet sel mu cst N := by
  rw [ysAt, if_pos h]
theorem ysAt_ys_of_ne {j : ℕ} (h : j + 1 ≠ R.m) (N : Submodule (𝓞 X.E) (Sp X.E (R.N j))) :
    (ysAt R sel mu cst j).ys N = {∅} := by
  rw [ysAt, if_neg h]
  rfl
theorem exists_ptAt {u : Pr.Word} {j : ℕ} (q : ChPt (R := R) sel mu u j) : ∃ p : PtAt R sel mu cst u j, p.1.1 = q := by
  by_cases h : j + 1 = R.m
  · obtain ⟨Y, hY⟩ : (ybSet sel mu cst q.deco.1.N).Nonempty := ⟨_, 0, zero_mem _, rfl⟩
    exact ⟨⟨(q, Y), by rw [ysAt_ys_of_eq sel mu cst h]; exact hY⟩, rfl⟩
  · exact ⟨⟨(q, ∅), by rw [ysAt_ys_of_ne sel mu cst h]; rfl⟩, rfl⟩
def tilAt (u : Pr.Word) {j : ℕ} (h : j = R.m) (d : XPt Pr R sel mu) : ChPt (R := R) sel mu u j :=
  tilFr (N_succ_of_eq h) (Pr.piT u) d
def xiOver {u : Pr.Word} (n : ℕ) {j : ℕ} (h : j = R.m) (p : ChPt (R := R) sel mu u (n + 1)) (Y : Set (Sp X.E (R.N (n + 1))))
    (p' : ChPt (R := R) sel mu u j) (x : HomE X.E (R.N (n + 1)) (R.N j)) : X.K :=
  phiT X.K p.deco.1 p'.deco.1 x *
    ∏ P : rowSG Pr sel mu, TopStep.locTop Ch sel mu cst n P
      (castSp X.E (congrArg R.N h) ∘ₗ inFr (frsF sel mu p P) (frsF sel mu p' P) x) ((frsF sel mu p P).symm (repY Y))
def xiLast {u : Pr.Word} : ∀ (i : ℕ), i + 1 = R.m → ChPt (R := R) sel mu u i → Set (Sp X.E (R.N i)) →
    ChPt (R := R) sel mu u (i + 1) → HomE X.E (R.N i) (R.N (i + 1)) → X.K
  | 0, h => absurd R.two_le_m (by omega)
  | n + 1, h => xiOver Ch sel mu cst n h
def xiAt (u : Pr.Word) (i : ℕ) (b : Idx sel mu L i) (b' : Idx sel mu L (i + 1)) (p : PtAt R sel mu cst u i)
    (p' : PtAt R sel mu cst u (i + 1)) : HomE X.E (R.N i) (R.N (i + 1)) → X.K :=
  if h : i + 2 < R.m then XiEntry Ch sel mu cst L i (b.get (by omega)) (b'.get (by omega)) p.1.1 p'.1.1
  else if h : i + 2 = R.m then XiCpl1 Ch sel mu cst L i (b.get (by omega)) p.1.1 p'.1.1 p'.1.2
  else if h : i + 1 = R.m then xiLast Ch sel mu cst i h p.1.1 p.1.2 p'.1.1
  else 0
section Over
variable {u : Pr.Word} (n : ℕ) {j : ℕ} (h : j = R.m) (p : ChPt (R := R) sel mu u (n + 1))
end Over
section Unfold
variable {u : Pr.Word} {i : ℕ} {b : Idx sel mu L i} {b' : Idx sel mu L (i + 1)}
theorem xiAt_entry (h : i + 2 < R.m) {al : L.β i} {be : L.β (i + 1)} (e : b.1 = some al) (e' : b'.1 = some be)
    (p : PtAt R sel mu cst u i) (p' : PtAt R sel mu cst u (i + 1)) :
    xiAt Ch sel mu cst L u i b b' p p' = XiEntry Ch sel mu cst L i al be p.1.1 p'.1.1 := by
  rw [xiAt, dif_pos h, Idx.get_eq e, Idx.get_eq e']
theorem xiAt_penultimate_eq_xiCpl1 (h : i + 2 = R.m) {al : L.β i} (e : b.1 = some al) (p : PtAt R sel mu cst u i)
    (p' : PtAt R sel mu cst u (i + 1)) :
    xiAt Ch sel mu cst L u i b b' p p' = XiCpl1 Ch sel mu cst L i al p.1.1 p'.1.1 p'.1.2 := by
  rw [xiAt, dif_neg (by omega), dif_pos h, Idx.get_eq e]
theorem xiAt_of_le (h : R.m ≤ i) (p : PtAt R sel mu cst u i) (p' : PtAt R sel mu cst u (i + 1)) :
    xiAt Ch sel mu cst L u i b b' p p' = 0 := by
  rw [xiAt, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
end Unfold
section UnfoldLast
variable {u : Pr.Word} {n : ℕ} {b : Idx sel mu L (n + 1)} {b' : Idx sel mu L (n + 1 + 1)} (h : n + 1 + 1 = R.m)
  (p : PtAt R sel mu cst u (n + 1)) (p' : PtAt R sel mu cst u (n + 1 + 1))
theorem xiAt_last : xiAt Ch sel mu cst L u (n + 1) b b' p p' = xiOver Ch sel mu cst n h p.1.1 p.1.2 p'.1.1 := by
  rw [xiAt, dif_neg (by omega), dif_neg (by omega), dif_pos h]
  rfl
end UnfoldLast
theorem phiT_of_xiAt_ne_zero {u : Pr.Word} {i : ℕ}
    {b : Idx sel mu L i} {b' : Idx sel mu L (i + 1)} {p : PtAt R sel mu cst u i} {p' : PtAt R sel mu cst u (i + 1)}
    {x : HomE X.E (R.N i) (R.N (i + 1))} (hx : xiAt Ch sel mu cst L u i b b' p p' x ≠ 0) (P : Pr.vT u) :
    ∀ y ∈ p.1.1.deco.1.at P.1, x y ∈ p'.1.1.deco.1.at P.1 ∧ p'.1.1.deco.1.f P (x y) = p.1.1.deco.1.f P y := by
  have key : phiT X.K p.1.1.deco.1 p'.1.1.deco.1 x ≠ 0 := by
    rcases lt_trichotomy (i + 2) R.m with h | h | h
    · rw [xiAt_entry Ch sel mu cst L h (b.some_get (by omega)).symm (b'.some_get (by omega)).symm] at hx
      exact left_ne_zero_of_mul hx
    · rw [xiAt_penultimate_eq_xiCpl1 Ch sel mu cst L h (b.some_get (by omega)).symm] at hx
      exact left_ne_zero_of_mul hx
    · by_cases h1 : i + 1 = R.m
      · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by have := R.two_le_m; omega⟩
        rw [xiAt_last Ch sel mu cst L h1] at hx
        exact left_ne_zero_of_mul hx
      · rw [xiAt_of_le Ch sel mu cst L (by omega)] at hx
        exact absurd rfl hx
  by_contra hn
  exact key (if_neg fun h => hn (h P))
variable (A : Amb X)
def thOf (u : Pr.Word) {a b : ℕ} (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b))
    (Ξ : HomE X.E a b → X.K) : VCx X.Tau a b → ℂ :=
  thC (X.embC A.σ₀) A.δ A.d A.sc A.AA (Sall sel mu u) N N' (levC sel mu cst u) (fun x => A.σ₀ (Ξ x)) (A.e a b N N')
def thAt (u : Pr.Word) (i : ℕ) (b : Idx sel mu L i) (b' : Idx sel mu L (i + 1)) (p : PtAt R sel mu cst u i)
    (p' : PtAt R sel mu cst u (i + 1)) : VCx X.Tau (R.N i) (R.N (i + 1)) → ℂ :=
  thOf sel mu cst A u p.1.1.deco.1.N p'.1.1.deco.1.N (xiAt Ch sel mu cst L u i b b' p p')
section ThUnfold
variable {u : Pr.Word} {i : ℕ} {b : Idx sel mu L i} {b' : Idx sel mu L (i + 1)}
end ThUnfold
section ThLast
variable {u : Pr.Word} {n : ℕ} {b : Idx sel mu L (n + 1)} {b' : Idx sel mu L (n + 1 + 1)} (h : n + 1 + 1 = R.m)
  (p : PtAt R sel mu cst u (n + 1)) (p' : PtAt R sel mu cst u (n + 1 + 1))
end ThLast
section Ker
variable {u : Pr.Word} {n : ℕ} (T : ChTh W sel mu u n)
end Ker
example (P : LevFam X.E X.K R.r Pr.vGs) (u : Pr.Word) : ChainIn X.E X.K X.Tau R :=
  chainAt sel mu cst L (topLev Ch sel mu cst P) u (fun _ _ _ => 1) (fun _ _ _ => 1) A.cD (thAt Ch sel mu cst L A u)
example (u : Pr.Word) : ∃ (n : ℕ) (h : n + 1 + 1 = R.m) (_ : PtAt R sel mu cst u (n + 1)) (p' : PtAt R sel mu cst u (n + 1 + 1))
    (d : XPt Pr R sel mu), p'.1.1 = tilAt sel mu u h d := by
  have h : R.m - 2 + 1 + 1 = R.m := by have := R.two_le_m; omega
  have : NeZero (R.N (R.m - 2 + 1)) := ⟨by have := R.m_add_three_le_k; unfold Ranks.N; omega⟩
  obtain ⟨p, -⟩ := exists_ptAt (R := R) sel mu cst (u := u) (j := R.m - 2 + 1) (DecoF.base _ _ _ _ _)
  obtain ⟨p', hp'⟩ := exists_ptAt sel mu cst (tilAt sel mu u h (DecoF.base _ _ _ _ _))
  exact ⟨_, h, p, p', _, hp'⟩
example {u : Pr.Word} (P : Pr.vT u) (i : ℕ)
    (b : Idx sel mu L i) (b' : Idx sel mu L (i + 1)) (p : PtAt R sel mu cst u i) (p' : PtAt R sel mu cst u (i + 1)) :
    xiAt Ch sel mu cst L u i b b' p p' 0 = 0 := by
  by_contra hx
  have h := phiT_of_xiAt_ne_zero Ch sel mu cst L hx P
  obtain ⟨y, -, hy⟩ := p.1.1.deco.2.f_ne P
  have h0 := p'.1.1.deco.2.f_add P 0 (zero_mem _) 0 (zero_mem _)
  rw [add_zero, left_eq_add] at h0
  exact hy ((h y (by_contra fun hn => hy (p.1.1.deco.2.f_off P y hn))).2.symm.trans h0)
example [IsEmpty (rowSG Pr sel mu)] {u : Pr.Word} {i : ℕ} (h : i < R.m) (b : Idx sel mu L i) (b' : Idx sel mu L (i + 1))
    (p : PtAt R sel mu cst u i) (p' : PtAt R sel mu cst u (i + 1)) (x : HomE X.E (R.N i) (R.N (i + 1))) :
    xiAt Ch sel mu cst L u i b b' p p' x = phiT X.K p.1.1.deco.1 p'.1.1.deco.1 x := by
  rcases lt_trichotomy (i + 2) R.m with h | h | h
  · rw [xiAt_entry Ch sel mu cst L h (b.some_get (by omega)).symm (b'.some_get (by omega)).symm, XiEntry, Fintype.prod_empty, mul_one]
  · rw [xiAt_penultimate_eq_xiCpl1 Ch sel mu cst L h (b.some_get (by omega)).symm, XiCpl1, Fintype.prod_empty, mul_one]
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by have := R.two_le_m; omega⟩
    rw [xiAt_last Ch sel mu cst L (by omega), xiOver, Fintype.prod_empty, mul_one]
end Chain
end GlobalTheory.Mem.Col2


