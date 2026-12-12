-- Prove2me | Definitions.hex_e7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFacts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFacts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:14:53.34196+00:00
-- url     : https://prove2.me/theorems/e76fe006-4871-53a1-b418-9f3daba99a83
-- title:
--   Tens Facts
-- statement:
--   Definitions and structural lemmas for Tens Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensFacts.lean

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_8e.hex_68.Thm_GlobalTheory_EndCalc_Rep_cmp
import Theorems.hex_f4.hex_c1.Thm_GlobalTheory_FrameCmp_Bas_cmp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_7b.hex_64.Thm_GlobalTheory_UT_CoefVal_HV_cmp
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.Mum.TensTor
section Values
variable {F : Type} [Field F] {N N' : NumD F} {r : ℕ}
def GtRelV (W : Matrix (Fin r) (Fin r) ℤ) (φ : N'.A → Fin r → N.A) (e : N'.X → Fin r → N.X) (wv : N'.A → F)
    (v' : N'.Gt) (vs : Fin r → N.Gt) : Prop :=
  (∀ j, φ v'.b j = (vs j).b) ∧ ∀ χ' : N'.X,
    (v'.s χ' : F) * wv (N'.c χ') * wv v'.b =
      ((∏ i, ∏ j, ((vs j).s (e χ' i) * (vs i).s (e χ' j) /
          (N.θ (N.c (e χ' j)) (vs j).b (N.c (e χ' i)) * N.θ (N.c (e χ' j)) (vs j).b (vs i).b *
            N.θ (N.c (e χ' i)) (vs i).b (N.c (e χ' j) * (vs j).b))) ^ W i j : Fˣ) : F) *
        wv (N'.c χ' * v'.b) * wv 1
def QRelV (W : Matrix (Fin r) (Fin r) ℤ) (φ : N'.A → Fin r → N.A) (e : N'.X → Fin r → N.X) (wv : N'.A → F) {k : ℕ}
    (q' : N'.QT k) (qs : Fin r → N.QT k) : Prop :=
  (∀ i, e q'.1.1.toAdd i = (qs i).1.1.toAdd) ∧ GtRelV W φ e wv q'.1.2 (fun j => (qs j).1.2)
end Values
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {r : ℕ} {W : Matrix (Fin r) (Fin r) ℤ}
  {F : Type} [Field F] [Algebra (FractionRing R) F] {N N' : NumD F}
def cmp (T : Tens D D' W) (ν : NumOf D F N) (ν' : NumOf D' F N') (x : N'.A) (j : Fin r) : N.A :=
  ν.eA.symm (ν'.eA x ≫ T.pr j)
def chi (T : Tens D D' W) (ν : NumOf D F N) (ν' : NumOf D' F N') (χ : N'.X) (i : Fin r) : N.X :=
  ν.eX.symm (T.xe (ν'.eX χ) i)
def wv (T : Tens D D' W) (ν : NumOf D F N) (ν' : NumOf D' F N') (x : N'.A) : F :=
  valF (ν'.eA x).left _
    (T.w.s (fun k => ν.J ((ν'.eA x).left ≫ tensφ T.pr k), ν'.J (ν'.eA x).left)).val
def GtRel (T : Tens D D' W) (ν : NumOf D F N) (ν' : NumOf D' F N') (v' : N'.Gt) (vs : Fin r → N.Gt) : Prop :=
  GtRelV W (cmp T ν ν') (chi T ν ν') (wv T ν ν') v' vs
def PtRel (T : Tens D D' W) (ν : NumOf D F N) (ν' : NumOf D' F N') {k : ℕ} (p' : QkPt D' F k)
    (ps : Fin r → QkPt D F k) : Prop :=
  ∃ (q' : N'.QT k) (qs : Fin r → N.QT k), ν'.QPt p' q' ∧ (∀ i, ν.QPt (ps i) (qs i)) ∧
    QRelV W (cmp T ν ν') (chi T ν ν') (wv T ν ν') q' qs
end GlobalTheory.Mum.TensTor
namespace GlobalTheory.Mum.TensTor
section Facts
variable {F : Type} [Field F] {N N' : NumD F} {r : ℕ}
def TensFacts (W : Matrix (Fin r) (Fin r) ℤ) (φ : N'.A → Fin r → N.A) (e : N'.X → Fin r → N.X) (wv : N'.A → F) :
    Prop :=
  (∀ x y j, φ (x * y) j = φ x j * φ y j) ∧ Function.Bijective φ ∧
  (∀ χ χ' i, e (χ + χ') i = e χ i + e χ' i) ∧ Function.Bijective e ∧
  (∀ χ' j, φ (N'.c χ') j = N.c (e χ' j)) ∧ (∀ x, wv x ≠ 0) ∧
  (∀ x y u, (N'.θ x y u : F) * wv (x * y * u) * wv x * wv y * wv u =
    ((∏ i, ∏ j, (N.θ (φ x i * φ x j) (φ y i * φ y j) (φ u i * φ u j) /
        (N.θ (φ x i) (φ y i) (φ u i) * N.θ (φ x j) (φ y j) (φ u j))) ^ W i j : Fˣ) : F) *
      wv (x * y) * wv (x * u) * wv (y * u) * wv 1) ∧
  ∀ χ', (N'.ψ χ' : F) * wv 1 = wv (N'.c χ') * ((∏ i, ∏ j, N.τ (e χ' i) (e χ' j) ^ W i j : Fˣ) : F)
end Facts
end GlobalTheory.Mum.TensTor


