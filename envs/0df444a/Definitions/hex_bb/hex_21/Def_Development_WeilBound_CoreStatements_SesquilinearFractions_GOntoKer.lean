-- Prove2me | Definitions.hex_bb.hex_21.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoKer
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoKer
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T11:26:58.627843+00:00
-- url     : https://prove2.me/theorems/bb21edf8-cc08-5393-915d-6390c639cbdf
-- title:
--   GOnto Ker
-- statement:
--   Definitions and structural lemmas for GOnto Ker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GOntoKer.lean

import Definitions.hex_a1.hex_1e.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoA
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_3f.hex_70.Thm_GlobalTheory_spMap_comp_spMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 100000
noncomputable section
namespace PositivityTheory.Xgf.OntoKer
def trHom {S X : Scheme.{0}} {G : Over S} [GrpObj G] {a b : X ⟶ S} (h : a = b) : (Over.mk a ⟶ G) ≃* (Over.mk b ⟶ G) where
  toFun x := (Over.homMk (𝟙 X) (by simp [h]) : Over.mk b ⟶ Over.mk a) ≫ x
  invFun y := (Over.homMk (𝟙 X) (by simp [h]) : Over.mk a ⟶ Over.mk b) ≫ y
  left_inv x := Over.OverMorphism.ext (by simp)
  right_inv y := Over.OverMorphism.ext (by simp)
  map_mul' x y := MonObj.comp_mul _ x y
section Main
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty} {i : Fin FU.n}
  {Z : ∀ b : Bool, Curve0 H (sgnRt H b)} {P : (FU.Di i).La →+ (Fin g → ℂ)} {hP : IsPeriod (FU.Di i) ty P}
  (X : CMPack Z c FU i hP)
abbrev sC : Sp ℂ ⟶ Sp (𝓞 X.K) := spMap ((algebraMap X.K ℂ).comp (algebraMap (𝓞 X.K) X.K))
abbrev TK : Over (Sp X.K) := Over.mk (spMap (algebraMap X.K ℂ))
theorem hs : (TK X).hom ≫ spMap (algebraMap (𝓞 X.K) X.K) = sC X := GlobalTheory.spMap_comp_spMap _ _
def Φ : (TK X ⟶ X.t.G) →* (Over.mk (sC X) ⟶ X.B.t.G) :=
  (trHom (hs X)).toMonoidHom.comp (pushHom X.m'.cart (TK X))
def Ψ : (TK X ⟶ X.t.G) →* (Over.mk (FU.u i P) ⟶ Xo.univ.t.G) :=
  (trHom X.pt).toMonoidHom.comp (pushHom X.m.cart (TK X))
theorem hw (b : Bool) (w : Fin (Z b).C'.P.g → ℂ) :
    ((Z b).u.ex w).left ≫ X.π b ≫ (X.C b).P.A.hom = sC X := by
  rw [(X.map' b).2.1.2.1.1.w, ← Category.assoc, Over.w ((Z b).u.ex w)]
  simp
def qC (b : Bool) (z : ℂ) : Over.mk (sC X) ⟶ (X.C b).P.A :=
  Over.homMk (((Z b).u.ex (fun _ => (Z b).c * z)).left ≫ X.π b) (by rw [Category.assoc]; exact hw X b _)
def quadRing : Subring ℂ where
  carrier := {z | ∃ m n : ℤ, z = m + n * ((1 + Complex.I * Real.sqrt H.d) / 2)}
  mul_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    have hd := H.d_mod
    obtain ⟨e, he⟩ : ∃ e : ℕ, 1 + H.d = 4 * e := ⟨(1 + H.d) / 4, by omega⟩
    have hs : (Real.sqrt H.d : ℂ) ^ 2 = H.d := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp
    refine ⟨m * m' - n * n' * e, m * n' + m' * n + n * n', ?_⟩
    have he' : (1 : ℂ) + H.d = 4 * e := by exact_mod_cast he
    push_cast
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (n * n' : ℂ) * (Complex.I ^ 2 / 4 * hs + (H.d : ℂ) / 4 * hI - 1 / 4 * he')
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    exact ⟨m + m', n + n', by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    exact ⟨-m, -n, by push_cast; ring⟩
theorem hπ (b : Bool) : IsGrpPullback (Z b).C'.P.A (X.C b).P.A (sC X) (X.π b) := (X.map' b).2.1.2.1
theorem h1 : (𝟙_ (Over (Sp ℂ))).hom ≫ sC X = sC X := by simp
end Main
end PositivityTheory.Xgf.OntoKer
end


