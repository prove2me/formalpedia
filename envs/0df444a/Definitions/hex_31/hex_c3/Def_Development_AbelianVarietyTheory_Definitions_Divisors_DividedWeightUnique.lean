-- Prove2me | Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DividedWeightUnique
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_DividedWeightUnique
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T09:58:59.306366+00:00
-- url     : https://prove2.me/theorems/31c374c9-22fe-4298-bdc8-53f80026f31a
-- title:
--   Divided Weight Unique
-- statement:
--   Definitions and structural lemmas for Divided Weight Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DividedWeightUnique.lean

import Mathlib
import Definitions.hex_0d.hex_31.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundOfConditionsWithErrorForFrames
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLimDeg
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.L2.Indef.Tree NumberField
noncomputable section
namespace GlobalTheory.MeanTop
structure Wts (ι : Type) (N : ℕ) where

  kc : ℕ

  p : ℕ

  T : ℕ

  Dd : ℕ

  c0 : ℤ

  h0 : ℤ

  S : ℝ

  eta : ℝ

  b : ℝ

  w : ι → ℝ

  u : ι → Fin N → ℤ

  u1 : ι → Fin N → ℤ
namespace Wts
variable {ι : Type} {N : ℕ} (W : Wts ι N)
def u' : ι → Fin N → ℤ := fun τ i => if (i : ℕ) < W.p then W.u1 τ i else W.u1 τ i + 3 * (N : ℤ)
def g : ℝ := (W.h0 : ℝ) / (4 * W.T)
def IsDiv : Prop :=
  ∀ τ, (∀ a : Fin N, (a : ℕ) + 1 = W.kc → W.u1 τ a = 0) ∧ ∀ a b : Fin N, (b : ℕ) = a + 1 →
    W.u1 τ a - W.u1 τ b =
      (W.u τ a - W.u τ b + if (b : ℕ) = W.p then -W.c0 - (2 * (N : ℤ) - 2) else 2) / ((W.T : ℤ) + W.Dd + 1)
structure Hyp : Prop where
  kc_pos : 1 ≤ W.kc
  kc_lt : W.kc < W.p
  p_lt : W.p < N
  small : N - W.p < W.p
  weightConst_nonneg : 0 ≤ W.c0
  anchor : ∀ τ (a : Fin N), (a : ℕ) + 1 = W.kc → W.u τ a = 0
  h1 : 4 * W.Dd + 4 ≤ W.T
  h2 : 4 * (W.c0 + 2 * N + W.T + W.Dd + 1) ≤ W.h0 ∧ 24 * (N : ℤ) * W.T ≤ W.h0
  h3node : ∀ τ (a : Fin N), W.kc ≤ (a : ℕ) → |(W.u τ a : ℝ) + W.w τ| ≤ W.eta + W.S + N
  h3cloud : ∀ τ (a : Fin N), (a : ℕ) < W.kc → 0 ≤ W.u τ a ∧ (W.u τ a : ℝ) ≤ W.S
  h3w : ∀ τ, 4 * ((W.eta + W.S + N) + W.S + W.c0 + 2 * N) + 20 * N * W.T ≤ W.w τ
  h4 : ∀ τ (a b : Fin N), (b : ℕ) = a + 1 →
    ((b : ℕ) ≠ W.p → ((W.T : ℤ) + W.Dd + 2) * ((W.T : ℤ) + W.Dd + 2 + 2 * N) ≤ W.u τ a - W.u τ b + 2) ∧
    (W.kc ≤ (a : ℕ) → W.h0 - 1 ≤ W.u τ a - W.u τ b) ∧ ((b : ℕ) = W.p → W.h0 ≤ W.u τ a - W.u τ b)
  h5 : ∀ τ a, |(W.u τ a : ℝ)| + W.c0 + 4 * N ≤ 2 * W.b
end Wts
def l1 {ι : Type} [Fintype ι] {N : ℕ} (v : ι → Fin N → ℤ) : ℝ := ∑ τ, ∑ i, |(v τ i : ℝ)|
def ratWt {ι : Type} {N : ℕ} (v : ι → Fin N → ℤ) : ι → Fin N → ℚ := fun τ i => (v τ i : ℚ)
def reWt {ι : Type} {N : ℕ} (v : ι → Fin N → ℤ) : ι → Fin N → ℝ := fun τ i => (v τ i : ℝ)
def vDiff (D : D7) (p : ℕ) : ℝ := (padicValNat p (WeightThresholdDefs.dE D) : ℝ) / (Module.finrank ℚ D.host.E : ℝ)
structure Shifts where

  Pe : Finset ℕ

  e : ℕ → ℝ

  C7 : ℝ

  Pa : ℝ

  Pinf : ℝ

  PPe : ℝ

  XW : ℝ
variable {D : D7} (Y : ShimX D.what₂.Tau) {K : Type} [Field K] [NumberField K] [StarRing K] {P : SlopeBoundParameters}
def bZero (W : Wts D.what₂.Tau Y.N) : ℝ := WeightThresholdDefs.bigB0 Y (reWt W.u') W.g
def totalShift (W : Wts D.what₂.Tau Y.N) (A : Shifts) : ℝ :=
  (∑ p ∈ A.Pe, A.e p * Real.log p) +
    (∑ p ∈ GlobalTheory.FlagAr.setB Y (bZero Y W), (WeightThresholdDefs.cP p + A.C7 * vDiff D p) * (l1 W.u' + A.Pa) * Real.log p) +
    (l1 W.u1 + 6 * A.Pinf) / 2
structure MeanTie (F : SlopeBoundLiftData K P) (W : Wts D.what₂.Tau Y.N) (A : Shifts) (CI : ℝ) : Prop where
  bar : W.p = Y.j
  dim : W.Dd = WeightThresholdDefs.dimY Y
  div : W.IsDiv
  len : F.T = W.T
  size : ∃ e : P.Pl ≃ D.what₂.Tau, ∀ τ, F.ua τ = ∑ i, |(W.u (e τ) i : ℝ)|
  slope : ∃ e : Y.Comp ≃ F.ι, GlobalTheory.IndefiniteRowSideFullHecke.ComponentMean.IsSlope Y (bZero Y W) (reWt W.u') (fun c => F.sl (e c))
  scale : P.b = W.b ∧ P.rd = D.host.rdE ∧ P.Lc = dlogL D 1 ∧ P.f = D.R.f ∧ Fintype.card D.what₂.Tau = D.R.f
  energyConstant_eq : F.E0 = P.f * Y.N * (W.c0 + 4 * Y.N)
  eX : F.X = CI * P.LL0 * l1 W.u'
  ecc : F.cc = totalShift Y W A
  eQ : F.Qcc = A.PPe + A.XW + 104 * P.L * A.Pa + 3 * A.Pinf
def MeanSizes (W : Wts D.what₂.Tau Y.N) (A : Shifts) : Prop :=
  W.Hyp ∧ 4 * (D.R.f : ℝ) * (Y.N : ℝ) ^ 2 ≤ W.b ∧ 32 * (D.R.f : ℝ) * (Y.N : ℝ) ^ 2 ≤ W.h0 ∧
    Y.lev.card ≤ 15 ∧ 0 ≤ A.C7 ∧ A.C7 ≤ 40 ∧ 0 ≤ A.Pa
def SumBound (P : SlopeBoundParameters) {ι : Type} [Fintype ι] {N : ℕ} (W : Wts ι N) (A : Shifts) (Ce C2 : ℝ) : Prop :=
  (W.T : ℝ) * ∑ p ∈ A.Pe, A.e p * Real.log p ≤
    Ce * P.LL0 * (W.T * l1 W.u1) + W.T * (A.PPe + A.XW) + addY C2 P
def Shifts.Proper (A : Shifts) : Prop := ∀ p ∈ A.Pe, p.Prime ∧ 0 ≤ A.e p
structure LiftTie (F : SlopeBoundLiftData K P) (W : Wts D.what₂.Tau Y.N) : Prop where
  dimF : F.DY = W.Dd
  small : F.q' = Y.N - W.p
  diff : F.pq = (W.p : ℝ) - F.q'
  cloud : P.k = (W.kc : ℝ) + 1
  nodes : P.m = (Y.N : ℝ) - W.kc
  rank : P.Nr = Y.N
  width : P.S = W.S ∧ P.η = W.eta
  pos : ∃ e : P.Pl ≃ D.what₂.Tau, ∀ τ, F.w τ = W.w (e τ) ∧ F.ua τ = ∑ i, |(W.u (e τ) i : ℝ)|
end GlobalTheory.MeanTop
namespace GlobalTheory.MeanTop.Inhab
open Filter Topology
def wts (ι : Type) (N kc p T Dd c0 G V : ℕ) (b : ℝ) : Wts ι N where
  kc := kc
  p := p
  T := T
  Dd := Dd
  c0 := c0
  h0 := ((T : ℤ) + Dd + 1) * G - 1
  S := ((T : ℝ) + Dd + 1) * G * N
  eta := 2 * N + c0
  b := b
  w := fun _ => ((T : ℝ) + Dd + 1) * V
  u := fun _ i => (((T : ℤ) + Dd + 1) * G - 1) * ((kc : ℤ) - 1 - (i : ℕ)) -
    (if kc ≤ (i : ℕ) then ((T : ℤ) + Dd + 1) * V else 0) - (if p ≤ (i : ℕ) then 2 * (N : ℤ) + c0 else 0)
  u1 := fun _ i => (G : ℤ) * ((kc : ℤ) - 1 - (i : ℕ)) - (if kc ≤ (i : ℕ) then (V : ℤ) else 0)
example : (wts Unit 3 1 2 16 3 0 7 5 0).u1 () = ![0, -12, -19] ∧ (wts Unit 3 1 2 16 3 0 7 5 0).u' () = ![0, -12, -10] ∧
    (wts Unit 3 1 2 16 3 0 7 5 0).u () = ![0, -239, -384] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [wts, Wts.u']
def page (D : D7) (N kc : ℕ) (x S η : ℝ) : SlopeBoundParameters :=
  { Pl := D.what₂.Tau, fPl := inferInstance, x := x, eps := 1, rd := D.host.rdE, v := D.host.rdE / 2, dN := D.host.d,
    dimNeZero := ⟨D.host.hyp.2.1.ne_zero⟩, χ := chiK D, Z := 0, logOmK := 0, logOm := 0, f := D.R.f, m := (N : ℝ) - kc,
    k := (kc : ℝ) + 1, S := S, η := η, R := 0, PPp := 20 * D.R.f * N ^ 2 * x, PPpp := 0, PP := 0,
    PPT := 5 * ((N : ℝ) - kc), Zpg := 0, nV := 0, Nr := N, g12 := 1 }
def fac {D : D7} (Y : ShimX D.what₂.Tau) (K : Type) [Field K] [NumberField K] [StarRing K] (x : ℝ)
    (W : Wts D.what₂.Tau Y.N) (A : Shifts) (CI : ℝ) (sl : Y.Comp → ℝ) : SlopeBoundLiftData K (page D Y.N W.kc x W.S W.eta) :=
  { w := W.w, w0 := W.w, c1 := fun _ => 0, ua := fun τ => ∑ i, |(W.u τ i : ℝ)|, kap := 1, q' := Y.N - W.p,
    pq := (W.p : ℝ) - (Y.N - W.p : ℕ), ι := Y.Comp, fι := inferInstance, nι := inferInstance, DY := W.Dd, A := 1, cs := 0,
    X := CI * (page D Y.N W.kc x W.S W.eta).LL0 * l1 W.u', cc := totalShift Y W A, E0 := D.R.f * Y.N * (W.c0 + 4 * Y.N),
    Qcc := A.PPe + A.XW + 104 * (page D Y.N W.kc x W.S W.eta).L * A.Pa + 3 * A.Pinf, ρ := 0,
    R1 := 0, R2 := 0, Bn := 1, δ' := 1, h := fun _ => 0, sl := sl, δc := fun _ => 1, dc := fun _ => 1,
    degc := fun _ => 0, PPf := 0, mv := 0, muU := 0, nA := 0, nB := 0, nN := 0, XA := fun _ => 1, XB := fun _ => 1,
    XN := fun _ => 1, LA := ⊥, LB := ⊥, NN := ⊥, Mk := ⊥, φ := 0, e := 0, g := 1, PPh := 0, abelian₂ := 0, δ := 0, o' := 0,
    n2 := 0 }
def shifts : Shifts := { Pe := {2}, e := fun _ => 1, C7 := 40, Pa := 1, Pinf := 1, PPe := Real.log 2, XW := 1 }
def twoFlag (Tau : Type) [Fintype Tau] (N j : ℕ) (hj : 1 ≤ j) (hjN : j < N) : ShimX Tau where
  N := N
  j := j
  j_pos := hj
  j_lt := hjN
  lev := ∅
  lev_prime := by simp
  Comp := Bool
  vol := 2
  chern := (MvPolynomial.aeval (fun _ => (1 : ℝ))).toLinearMap ∘ₗ MvPolynomial.homogeneousComponent (Formalism.DegreeFormula.dimFl Tau N)
  chern_homog P d hd hP := by
    rw [LinearMap.comp_apply, MvPolynomial.homogeneousComponent_of_mem hP, if_neg hd.symm, map_zero]
  arDeg _ _ := 0
  arDeg_homog := by intros; rfl
  arMix _ _ _ := 0
  arMix_HT := by intros; rfl
  arMix_DR := by intros; rfl
  CurveHT _ := Unit
  degHT _ _ _ := 0
  CurveDR _ := Unit
  degDR _ _ _ := 0
  FibComp _ := Unit
  fibInBd _ _ := False
  Pt := Bool
  phiDR _ _ _ := 0
  phiMod _ _ _ := 0
  phiFr _ _ _ := 0
  XC := Bool
  rfn _ := Real.exp 1
  rfn_ge _ := le_rfl
  hLo _ := 1
  hUp _ := 1
  hLo_le _ := ⟨one_pos, le_rfl⟩
  connN _ := 0
  curvN _ := 0
  compOf := id
  normDetInf _ _ := 1
  compPt := id
  normDetT _ _ _ := 1
  normDetH _ _ _ := 1
  htDetT _ _ _ := 0
  ALB := ℝ
  arSelf L := ∑ c : Bool, (((Formalism.DegreeFormula.dimFl Tau N : ℕ) : ℝ) + 1) * ((if c then 1 else 0) + L)
  arSelfC L c := (((Formalism.DegreeFormula.dimFl Tau N : ℕ) : ℝ) + 1) * ((if c then 1 else 0) + L)
  arSelf_sum _ := rfl
  geo _ := ∑ _c : Bool, (1 : ℝ)
  geoC _ _ := 1
  geo_sum _ := rfl
  arVol L := L
  semipos _ := True
  nefFib _ := True
  arNef _ := True
  Mbar _ u s := (s : ℝ) - ∑ τ, ∑ i, |u τ i|
end GlobalTheory.MeanTop.Inhab


