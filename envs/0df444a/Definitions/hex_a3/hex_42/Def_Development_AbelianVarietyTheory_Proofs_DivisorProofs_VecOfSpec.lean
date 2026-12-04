-- Prove2me | Definitions.hex_a3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecOfSpec
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecOfSpec
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:19:52.557811+00:00
-- url     : https://prove2.me/theorems/a342a6a5-7487-5e1a-b910-5fbcfb81260e
-- title:
--   Vec Of Spec
-- statement:
--   Definitions and structural lemmas for Vec Of Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VecOfSpec.lean

import Mathlib
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_05.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianVarietyLineBundleSectionsFinite
import Definitions.hex_c0.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_NonemptyPerfectSectionsComplexOfNoetherian
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_24.hex_30.Thm_GlobalTheory_EndLoc_IsRAct_toOAct_act
import Theorems.hex_2e.hex_dc.Thm_GlobalTheory_EndLoc_IsRAct_toRingAct_act
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ac.hex_d7.Thm_GlobalTheory_HomFixMat_IsPullD_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toOAct_act
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toRingAct_act
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
namespace GlobalTheory.FormsLocus
open GlobalTheory.AbLaw
variable {Rg : Type} [CommRing Rg]
def ringOf {T : Scheme.{0}} {n : ℕ} (g : T ⟶ Sp (MvPolynomial (Fin n) Rg)) :
    MvPolynomial (Fin n) Rg →+* Γ(T, ⊤) :=
  g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) Rg))).inv.hom
def cstT {T : Scheme.{0}} (t : T ⟶ Sp Rg) : Rg →+* Γ(T, ⊤) :=
  t.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of Rg)).inv.hom
def expand (mA mB : ℕ) (F : MvPolynomial (Fin mB) Rg) :
    MvPolynomial (Fin mA) (MvPolynomial (Fin (mA * mB)) Rg) :=
  MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C)
    (fun j => ∑ i, MvPolynomial.C (MvPolynomial.X (finProdFinEquiv (i, j))) * MvPolynomial.X i) F
variable {A₀ : Scheme.{0}} {N : LB A₀} {mA : ℕ}
def monSec (a : Fin mA → LB.Sec N) (d : ℕ) (ν : Fin mA →₀ ℕ) : LB.Sec (GlobalTheory.AbLaw.pw N (d : ℤ)) where
  f := fun q => if ∑ i, ν i = d then ∏ i, ((a i).f q) ^ ν i else 0
  compat := fun (q q' : N.ι) => by
    change (A₀.presheaf.map (homOfLE (inf_le_left : N.U q ⊓ N.U q' ≤ N.U q)).op).hom
        (if ∑ i, ν i = d then ∏ i, ((a i).f q) ^ ν i else 0) =
      ((N.g q q' ^ (d : ℤ) : Γ(A₀, N.U q ⊓ N.U q')ˣ) : Γ(A₀, N.U q ⊓ N.U q')) *
        (A₀.presheaf.map (homOfLE (inf_le_right : N.U q ⊓ N.U q' ≤ N.U q')).op).hom
          (if ∑ i, ν i = d then ∏ i, ((a i).f q') ^ ν i else 0)
    split_ifs with h
    · simp only [map_prod, map_pow]
      simp only [(a _).compat, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h]
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
    · simp only [map_zero, mul_zero]
omit [CommRing Rg] in
theorem idPb {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Sp R) :
    IsPullback (𝟙 X) f f (Spec.map (CommRingCat.ofHom (RingHom.id R))) := by
  rw [CommRingCat.ofHom_id, Spec.map_id]
  exact IsPullback.id_horiz f
variable {X : Scheme.{0}} {M : LB X}
def vecOf {f : X ⟶ Sp Rg} (Q : Perf f M) (s : LB.Sec M) : Fin Q.a → Rg :=
  ((Q.sec Rg (RingHom.id Rg) X (𝟙 X) f (idPb f)).choose.symm (finSecPullId s)).1
variable {mB : ℕ} {f : A₀ ⟶ Sp Rg}
def polys (Q : ∀ d : ℕ, Perf f (GlobalTheory.AbLaw.pw N (d : ℤ))) (a : Fin mA → LB.Sec N) (d : ℕ) (F : MvPolynomial (Fin mB) Rg)
    (k : Fin (Q d).a) : MvPolynomial (Fin (mA * mB)) Rg :=
  ∑ ν ∈ (expand mA mB F).support, (expand mA mB F).coeff ν * MvPolynomial.C (vecOf (Q d) (monSec a d ν) k)
def formIdeal (Q : ∀ d : ℕ, Perf f (GlobalTheory.AbLaw.pw N (d : ℤ))) (a : Fin mA → LB.Sec N) {B₀ : Scheme.{0}} {H : LB B₀}
    (fB : B₀ ⟶ Sp Rg) (b : Fin mB → LB.Sec H) : Ideal (MvPolynomial (Fin (mA * mB)) Rg) :=
  Ideal.span {P | ∃ (d : ℕ) (F : MvPolynomial (Fin mB) Rg) (k : Fin (Q d).a),
    F.IsHomogeneous d ∧ Kills fB b F ∧ P = polys Q a d F k}
end GlobalTheory.FormsLocus


