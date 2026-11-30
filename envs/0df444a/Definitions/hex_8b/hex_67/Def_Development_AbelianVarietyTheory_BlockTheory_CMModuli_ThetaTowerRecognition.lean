-- Prove2me | Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
-- name    : Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:39:30.972347+00:00
-- url     : https://prove2.me/theorems/8b673126-39b4-45c2-b759-4b32c09a8c7d
-- title:
--   Theta Tower Recognition
-- statement:
--   Definitions and structural lemmas for Theta Tower Recognition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/ThetaTowerRecognition.lean

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_65.hex_25.Thm_GlobalTheory_Ex_NumD_qEq_equivalence
import Theorems.hex_57.hex_bb.Thm_GlobalTheory_Ex_NumD_qEq_iff
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_63.hex_f9.Thm_GlobalTheory_ThetaAct_sv_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val


set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Ex
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
section Series
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {C : Type} [NormedField C] [Algebra (FractionRing R) C]
  {N : NumD C}
def ThetaSum (ν : NumOf D C N) (m : ℕ) (p : QkPt D C (m ^ 2)) (v : C) : Prop :=
  ∃ q : N.QT (m ^ 2), ν.QPt p q ∧ HasSum (N.txT m q) v
def CoordSum (ν : NumOf D C N) (m : ℕ) (p : QkPt D C (m ^ 2)) (h : GtPtF D C) (v : C) : Prop :=
  ∃ (q : N.QT (m ^ 2)) (hv : N.Gt), ν.QPt p q ∧ ν.Pt h hv ∧ HasSum (N.evT m q hv) v
end Series
def SeriesAt {V : Type} [CommRing V] [IsDomain V] {I : Ideal V} {D : DegData V I}
    {A : PolAV (Spec (CommRingCat.of (FractionRing V)))} {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G]
    (U : Unif I D A G) {C : Type} [NormedField C] [Algebra (FractionRing V) C] {N : NumD C} (ν : NumOf D.toPre C N)
    (m : ℕ) : Prop :=
  ∀ (Ix : Type) (p : Ix → QkPt D.toPre C (m ^ 2)) (x : Ix → (TFK (R := V) C ⟶ A.A)),
    (∀ i, QkToAkU U.toUnifPre C (m ^ 2) (p i) (x i)) →
    (∃ v : Ix → C, (∀ i, ThetaSum ν m (p i) (v i)) ∧ IsThetaPt A m (T := TFK (R := V) C) x fun i => fnOf (v i)) ∧
    ∀ (j : ℕ), 0 < j → ∀ (r : QkPt D.toPre C j) (z : TFK (R := V) C ⟶ A.A), QkToAkU U.toUnifPre C j r z →
      ∃ v : Ix → C, (∀ i, CoordSum ν m (p i) r.g (v i)) ∧ IsCoordPt A m (T := TFK (R := V) C) x z fun i => fnOf (v i)
def SeriesFor (lev : ∀ (V : Type) [CommRing V], ℕ → Prop) : Prop :=
  ∀ (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V], GlobalTheory.LN.CDvr V →
  ∀ (D : DegData V (IsLocalRing.maximalIdeal V)) (A : PolAV (Spec (CommRingCat.of (FractionRing V))))
    (G : Over (Spec (CommRingCat.of V))) [GrpObj G] [IsCommMonObj G] (U : Unif (IsLocalRing.maximalIdeal V) D A G)
    (C : Type) [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [Algebra (FractionRing V) C],
    CExt V (IsLocalRing.maximalIdeal V) C →
  ∀ (N : NumD C) (ν : NumOf D.toPre C N) (m : ℕ), lev V m → SeriesAt U ν m
def ThetaSeriesSt : Prop := SeriesFor fun _ _ m => Odd m
def ThetaSeriesPrimeSt : Prop :=
  SeriesFor fun V _ m => ∃ n k : ℕ, n.Prime ∧ Odd n ∧ IsUnit (n : V) ∧ m = n ^ k
structure TowerIso {C : Type} [Field C] (N N' : NumD C) (n : ℕ) where

  io : ∀ j : ℕ, N.QT ((n ^ j) ^ 2) → N'.QT ((n ^ j) ^ 2)

  eqv : ∀ j p q, N'.QEq (io j p) (io j q) ↔ N.QEq p q

  onto : ∀ j p', ∃ p, N'.QEq (io j p) p'

  mul : ∀ j p q, N'.QEq (io j (p * q)) (io j p * io j q)

  incl : ∀ j (p : N.QT ((n ^ j) ^ 2)) (q : N.QT ((n ^ (j + 1)) ^ 2)) (q' : N'.QT ((n ^ (j + 1)) ^ 2)),
    q.1.1.toAdd = n ^ 2 • p.1.1.toAdd → q.1.2 = p.1.2 →
    q'.1.1.toAdd = n ^ 2 • (io j p).1.1.toAdd → q'.1.2 = (io j p).1.2 → N'.QEq (io (j + 1) q) q'

  wp : ∀ j p q, N'.wp (io j p) (io j q) = N.wp p q
def TowerIso.Proportional {C : Type} [NormedField C] {N N' : NumD C} {n : ℕ} (w : TowerIso N N' n) (c₀ : C) : Prop :=
  ∀ j p, ∃ v, HasSum (N.txT (n ^ j) p) v ∧ HasSum (N'.txT (n ^ j) (w.io j p)) (c₀ * v)
section Rec
variable {V : Type} [CommRing V] [IsDomain V] {D D' : DegPre V} {C : Type} [Field C] [Algebra (FractionRing V) C]
  {N N' : NumD C}
def TowerIso.RationalAt {n : ℕ} (w : TowerIso N N' n) (ν : NumOf D C N) (ν' : NumOf D' C N') (j : ℕ) : Prop :=
  ∀ (σ : C ≃ₐ[FractionRing V] C) (p pσ : QkPt D C ((n ^ j) ^ 2)) (p' pσ' : QkPt D' C ((n ^ j) ^ 2))
    (q qσ : N.QT ((n ^ j) ^ 2)) (q' qσ' : N'.QT ((n ^ j) ^ 2)),
    QkExt (σ : C →+* C) p pσ → QkExt (σ : C →+* C) p' pσ' → ν.QPt p q → ν.QPt pσ qσ → ν'.QPt p' q' → ν'.QPt pσ' qσ' →
    N'.QEq (w.io j q) q' → N'.QEq (w.io j qσ) qσ'
def Carries (e : IsPullDeg (RingHom.id V) D D') {k : ℕ} (p : QkPt D C k) (p' : QkPt D' C k) : Prop :=
  e.xe p'.y = p.y ∧ ∀ χ : D'.X, GenRel (F := C) e.w (p'.g.s χ) (p.g.s (e.xe χ)) 1
def TowerIso.InducedBy {n : ℕ} (w : TowerIso N N' n) (ν : NumOf D C N) (ν' : NumOf D' C N')
    (e : IsPullDeg (RingHom.id V) D D') : Prop :=
  ∀ j (q : N.QT ((n ^ j) ^ 2)), ∃ (p : QkPt D C ((n ^ j) ^ 2)) (p' : QkPt D' C ((n ^ j) ^ 2)) (q' : N'.QT ((n ^ j) ^ 2)),
    ν.QPt p q ∧ ν'.QPt p' q' ∧ Carries e p p' ∧ N'.QEq (w.io j q) q'
end Rec
def RecognitionSt : Prop :=
  ∀ (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V], GlobalTheory.LN.CDvr V →
  ∀ (D D' : DegData V (IsLocalRing.maximalIdeal V)) (n : ℕ), n.Prime → Odd n → IsUnit (n : V) →
  ∀ (C : Type) [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [Algebra (FractionRing V) C],
    CExt V (IsLocalRing.maximalIdeal V) C →
  ∀ (N N' : NumD C) (ν : NumOf D.toPre C N) (ν' : NumOf D'.toPre C N') (w : TowerIso N N' n) (c₀ : C),
    w.Proportional c₀ → (∃ j, 1 ≤ j ∧ w.RationalAt ν ν' j) →
    ∃ e : IsPullDeg (RingHom.id V) D.toPre D'.toPre, w.InducedBy ν ν' e
def SeriesAndRecognition : Prop := ThetaSeriesSt ∧ RecognitionSt
def TowerIso.refl {C : Type} [Field C] (N : NumD C) (n : ℕ) : TowerIso N N n where
  io _ p := p
  eqv _ _ _ := Iff.rfl
  onto _ p := ⟨p, (N.qEq_equivalence _).refl p⟩
  mul _ _ _ := (N.qEq_equivalence _).refl _
  incl _ _ q q' a b c d := by
    have : q = q' := Subtype.ext (Prod.ext (Multiplicative.toAdd.injective (a.trans c.symm)) (b.trans d.symm))
    exact this ▸ (N.qEq_equivalence _).refl _
  wp _ _ _ := rfl
open TateInh in

def tateNeg {C : Type} [Field C] (q : Cˣ) (n : ℕ) : TowerIso (tate q) (tate q) n where
  io _ p := p⁻¹
  eqv _ p r := by
    simp only [NumD.qEq_iff]
    constructor
    · rintro ⟨z, h⟩
      refine ⟨-z, ?_⟩
      have h' := congrArg (·⁻¹) h
      simp only [inv_inv, mul_inv] at h'
      rw [h']
      congr 1
      exact Subtype.ext (Prod.ext (by simp [NumD.qTriv]) (by simp [NumD.qTriv, NumD.io_neg]))
    · rintro ⟨z, h⟩
      refine ⟨-z, ?_⟩
      rw [h, mul_inv]
      congr 1
      exact Subtype.ext (Prod.ext (by simp [NumD.qTriv]) (by simp [NumD.qTriv, NumD.io_neg]))
  onto _ p := ⟨p⁻¹, by rw [inv_inv]; exact (NumD.qEq_equivalence _ _).refl p⟩
  mul _ _ _ := by rw [mul_inv]; exact (NumD.qEq_equivalence _ _).refl _
  incl _ p r r' a b c d := by
    have : r⁻¹ = r' := Subtype.ext (Prod.ext (Multiplicative.toAdd.injective (by
      rw [c]; change -r.1.1.toAdd = _ • -p.1.1.toAdd; rw [a, smul_neg])) (by
      rw [d]; change r.1.2⁻¹ = p.1.2⁻¹; rw [b]))
    exact this ▸ (NumD.qEq_equivalence _ _).refl _
  wp _ p r := by
    have e : ∀ (g : (tate q).Gt) (a : ℤ), sv g⁻¹ (-a) = sv g a := fun g a => by
      have h := sv_add g a (-a)
      rw [add_neg_cancel, show sv g 0 = 1 from g.s_zero] at h
      change 1 / sv g (-a) = _
      rw [h, mul_div_cancel_right]
    rw [tate_wp_eq, tate_wp_eq]
    exact congrArg₂ (· / ·) (e _ _) (e _ _)
end GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
end


