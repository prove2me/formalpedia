-- Prove2me | Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:10:32.045794+00:00
-- url     : https://prove2.me/theorems/ef90af61-580a-5325-ae23-d1f6040d0554
-- title:
--   Is Local Ring Dual
-- statement:
--   Definitions and structural lemmas for Is Local Ring Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsLocalRingDual.lean

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TorusTangent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
section Val
variable {A B : Type} [CommRing A] [CommRing B] {X : Scheme.{0}}
def constU (ρ : A →+* B) (z : Sp B) : Subgroup ((Sp B).presheaf.stalk z)ˣ where
  carrier := {w | ∃ g : Aˣ, w.val = toStkA z (ρ g.val)}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨g, hg⟩ ⟨g', hg'⟩
    exact ⟨g * g', by rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hg, hg']⟩
  inv_mem' := by
    rintro a ⟨g, hg⟩
    refine ⟨g⁻¹, Units.inv_eq_of_mul_eq_one_right ?_⟩
    rw [hg, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
end Val
section Char
variable {R : Type} [CommRing R] [IsDomain R] {D : Out.DegPre R} {T : Over (Spec (CommRingCat.of R))}
def HasVal {X Y : Scheme.{0}} {L : LB X} {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
    (t : LB.Gen (LB.LinComb L φ ε)) (c : Γ(Y, ⊤)ˣ) : Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J), Good L z J → val t r z J = gm r z ⊤ c
end Char
section Dual
variable {A : Type} [CommRing A] [IsDomain A] {D : Out.DegPre A}
def Dlog (ν : Out.GtPt D (epsR A)) (x : D.X) (a : A) : Prop :=
  ∀ j, ⊤ ≤ LB.wchart D.P.L (Out.DegPre.gtφT D (epsR A) ν.b x) j →
    TrivSqZeroExt.snd (valR (A := DualNumber A) (𝟙 _) _ ((ν.s x).s j).val) =
      TrivSqZeroExt.fst (valR (A := DualNumber A) (𝟙 _) _ ((ν.s x).s j).val) * a
variable [IsLocalRing (DualNumber A)]
def oneAdd (a : A) : Γ(Sp (DualNumber A), ⊤)ˣ :=
  Units.map (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).inv.hom.toMonoidHom
    ⟨1 + TrivSqZeroExt.inr a, 1 - TrivSqZeroExt.inr a, by ext <;> simp, by ext <;> simp⟩
end Dual
section BaseChange
variable {A A' : Type} [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A'] {D : Out.DegPre A} {D₁ : Out.DegPre A'}
  {f : A →+* A'}
end BaseChange
end GlobalTheory.TorusTangent


