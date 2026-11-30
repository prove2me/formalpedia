-- Prove2me | Definitions.hex_6a.hex_9c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_LiftErrorLocal
-- name    : Formalism_SharpRestriction_Divisibility_LocalNonemptiness_LiftErrorLocal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T08:44:59.915795+00:00
-- url     : https://prove2.me/theorems/6a9c079d-2ae3-4b4e-a60f-4def7c2c3009
-- title:
--   Lift Error Local
-- statement:
--   Definitions and structural lemmas for Lift Error Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/LiftErrorLocal.lean

import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_cb.hex_62.Thm_Formalism_BasicNotions_D7_val_nonneg_iff
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
namespace Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions
def embEC (D : D7) {p : ℕ} (F : ModuliIntegralCharts.CF p) : D.host.E →+* F.C :=
  (IsAlgClosed.lift (R := ℚ) (S := D.host.E) (M := F.C)).toRingHom
def trivialGeoX {D : D7} {r j p : ℕ} (Lc : ModuliIntegralCharts.Loc D r j p) : LiftErrorLocal.GeoX Lc where
  sgE y σ := if σ.2 then (embEC D (Lc.fld y)).comp (D.host.conj.toAlgHom.toRingHom) else embEC D (Lc.fld y)
  sgE_conj _ _ _ := rfl
  nrm _ _ _ _ := 0
  pull _ _ _ := 0
  inQQ _ _ _ _ := False
  Lt _ _ := Empty
  ltFin _ _ := inferInstanceAs (Fintype Empty)
  ltype _ _ l := l.elim
  harm _ _ _ := True
  harm_plus _ _ _ _ := trivial
  harm_minus _ _ _ _ := trivial
  ev _ _ _ _ _ := 0
  evT _ _ _ _ _ _ := 0
  isHT _ _ _ _ _ := False
def trivialRun (D : D7) (B : WeightFamilies.Prov D) (j : ℕ) (ka : WeightFamilies.Wt D j) : LiftErrorLocal.Run D B j where
  S := ⟨0, 0, 0, 0⟩
  ka := ka
  wL := WeightAlgebra.wscalar D j 0 ⟨0, rfl⟩
  wF := WeightAlgebra.wscalar D j 0 ⟨0, rfl⟩
  nP := 0
  nW := 0
  h0 := 0
  n1 := 0
  n2 := 0
  nus _ := 0
theorem val_O_nonneg (D : D7) (w : D.what₂.places.Pl) (y : D.what₂.O) :
    0 ≤ D.what₂.places.val w (D.what₂.OtoLL y) := by
  rw [D.val_nonneg_iff]
  have h : D.what₂.OtoLL y ∈ integralClosure ℤ D.what₂.LL := (mem_integralClosure_iff _ _).2 (D.O_int y)
  have e := (D.plEq w).valuation_of_algebraMap (K := D.what₂.LL) (⟨_, h⟩ : 𝓞 D.what₂.LL)
  exact e.le.trans (HeightOneSpectrum.intValuation_le_one _ _)
def laKIdeal {D : D7} (B : WeightFamilies.Prov D) (w : D.what₂.places.Pl) : Ideal (𝓞 B.KO) where
  carrier := {x | 0 < D.what₂.places.val w (D.what₂.OtoLL (B.eO x))}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact lt_of_lt_of_le (lt_min ha hb) ((D.what₂.places.val w).map_add _ _)
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [smul_eq_mul, map_mul, Set.mem_ofPred_eq, AddValuation.map_mul] at *
    exact hx.trans_le (le_add_of_nonneg_left (val_O_nonneg D w _))
theorem mem_laKIdeal {D : D7} (B : WeightFamilies.Prov D) (w : D.what₂.places.Pl) (x : 𝓞 B.KO) :
    x ∈ laKIdeal B w ↔ 0 < D.what₂.places.val w (D.what₂.OtoLL (B.eO x)) := Iff.rfl
def laKOf {D : D7} (B : WeightFamilies.Prov D) (w : D.what₂.places.Pl) : HeightOneSpectrum (𝓞 B.KO) where
  asIdeal := laKIdeal B w
  isPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ideal.ne_top_iff_one, mem_laKIdeal]
      simp
    · intro x y hxy
      rw [mem_laKIdeal, map_mul, map_mul, AddValuation.map_mul] at hxy
      by_contra h
      rw [not_or, mem_laKIdeal, mem_laKIdeal, not_lt, not_lt] at h
      have hx := le_antisymm h.1 (val_O_nonneg D w (B.eO x))
      have hy := le_antisymm h.2 (val_O_nonneg D w (B.eO y))
      rw [hx, hy] at hxy
      simp at hxy
  ne_bot := by
    intro h
    have hm : ((D.what₂.places.resChar w : ℕ) : 𝓞 B.KO) ∈ laKIdeal B w := by
      rw [mem_laKIdeal, map_natCast, map_natCast, D.what₂.places.val_resChar]
      exact_mod_cast D.what₂.places.ramIdx_pos w
    rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at hm
    exact (D.what₂.places.resChar_prime w).ne_zero hm
theorem laKOf_def {D : D7} (B : WeightFamilies.Prov D) (w : D.what₂.places.Pl) (x : 𝓞 B.KO) :
    x ∈ (laKOf B w).asIdeal ↔ 0 < D.what₂.places.val w (D.what₂.OtoLL (B.eO x)) :=
  mem_laKIdeal B w x
theorem laK_unique {D : D7} (B : WeightFamilies.Prov D) (laK : D.what₂.places.Pl → HeightOneSpectrum (𝓞 B.KO))
    (h : ∀ w (x : 𝓞 B.KO), x ∈ (laK w).asIdeal ↔ 0 < D.what₂.places.val w (D.what₂.OtoLL (B.eO x))) :
    laK = laKOf B := by
  funext w
  exact HeightOneSpectrum.ext (Ideal.ext fun x => (h w x).trans (laKOf_def B w x).symm)
set_option synthInstance.maxHeartbeats 400000 in

structure Core (D : D7) (nch : NChoice D) where
  B : WeightFamilies.Prov D
  P6 : ModuliIntegralCharts.Prov D
  W : WeightAlgebra.Prov D B P6
  sig_le : ∀ d : P6.Dat, min (P6.jj d) (P6.rk d - P6.jj d) ≤ D.R.m
  ka : ∀ j, WeightFamilies.Wt D j
  ka_big : ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ τ i, ((ka j).aP τ i : ℤ) = D.what₂.kaBig j τ i
  ka_small : ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ τ c, ((ka j).aM τ c : ℤ) = -D.what₂.kaSmall j τ (Fin.rev c)
  embK : ∀ (w : LiftErrorLocal.Pl D) (_b : Bool), B.KO →+* FractionRing (D.ntw.O (nch.twI w))
  embK_int : ∀ w b (x : B.KO), 0 ≤ vAdd (laKOf B (LiftErrorLocal.plS nch w b)) x ↔
    embK w b x ∈ (algebraMap (D.ntw.O (nch.twI w)) (FractionRing (D.ntw.O (nch.twI w)))).range
  toFm : ∀ (w : LiftErrorLocal.Pl D) (j : ℕ) (b : Bool), B.Cusp j (ka j) →ₛₗ[embK w b] D.nexp.Fm (nch.twI w) j b
  toFm_li : ∀ w j b, 1 ≤ j → j ≤ D.R.m → ∀ β : Module.Basis (Module.Free.ChooseBasisIndex B.KO (B.Cusp j (ka j))) B.KO
      (B.Cusp j (ka j)),
    LinearIndependent (FractionRing (D.ntw.O (nch.twI w))) (fun a => toFm w j b (β a))
  toFm_sup : ∀ w j b, 1 ≤ j → j ≤ D.R.m → D.nexp.Bsup (nch.twI w) j b =
    Submodule.span (D.ntw.O (nch.twI w)) (toFm w j b '' (B.Mlat j (ka j) : Set (B.Cusp j (ka j))))
def CoreHyp (D : D7) (nch : NChoice D) : Prop := Nonempty (Core D nch)
set_option synthInstance.maxHeartbeats 400000 in

def locOfCore {D : D7} {nch : NChoice D} (C : Core D nch) (cm : ∀ (N : ℕ) (i : Fin 2), ModuliIntegralCharts.Loc D N N (D.host.g i)) :
    LiftErrorLocal.Loc D nch where
  B := C.B
  P6 := C.P6
  W := C.W
  sig_le := C.sig_le
  I := { E := IntegralHeckeForms.ExpDat.all D.nexp, N0 := fun _ => 0, S := fun _ _ _ => ∅ }
  gx _ _ := trivialGeoX _
  cm := cm
  cmx _ _ := trivialGeoX _
  cm_plus _ _ _ _ l := l.elim
  TO := 0
  run j := trivialRun D C.B j (C.ka j)
  ka_big := C.ka_big
  ka_small := C.ka_small
  laK := laKOf C.B
  laK_def := laKOf_def C.B
  embK := C.embK
  embK_int := C.embK_int
  toFm := C.toFm
  toFm_li := C.toFm_li
  toFm_sup := C.toFm_sup
  WWB _ _ _ _ _ := ⊥
set_option synthInstance.maxHeartbeats 400000 in

def coreOfLoc {D : D7} {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) : Core D nch where
  B := X.B
  P6 := X.P6
  W := X.W
  sig_le := X.sig_le
  ka j := (X.run j).ka
  ka_big := X.ka_big
  ka_small := X.ka_small
  embK := X.embK
  embK_int := laK_unique X.B X.laK X.laK_def ▸ X.embK_int
  toFm := X.toFm
  toFm_li := X.toFm_li
  toFm_sup := X.toFm_sup
end Formalism.MainNotions.DIV.Inh
end


