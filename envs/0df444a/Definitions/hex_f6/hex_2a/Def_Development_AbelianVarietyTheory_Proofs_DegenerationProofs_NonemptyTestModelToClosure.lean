-- Prove2me | Definitions.hex_f6.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyTestModelToClosure
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyTestModelToClosure
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T16:40:02.910983+00:00
-- url     : https://prove2.me/theorems/f62a05a2-fc11-5915-a40f-f32198cf84dd
-- title:
--   Nonempty Test Model To Closure
-- statement:
--   Definitions and structural lemmas for Nonempty Test Model To Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NonemptyTestModelToClosure.lean

import Mathlib
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByOfSpans
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByWeightZeroStatement
import Definitions.hex_65.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFactorClosedImmersionDensePointsStatement
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_1b.hex_40.Thm_ReciprocityTheory_AnForm_R_WData_compat
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul
attribute [local simp] GlobalTheory.restrictPoints_val


set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
namespace GlobalTheory.ZH.TestMap
noncomputable def comb {k : Type} [CommRing k] {X : Scheme.{0}} (p : X ⟶ Sp k) {H : LB X} {J : Type} [Fintype J]
    (s : J → H.Sec) (a : J → k) : H.Sec where
  f l := ∑ j, constFn p (H.U l) (a j) * (s j).f l
  compat l l' := by
    have e : ∀ (U V : X.Opens) (h : V ≤ U) (c : k),
        (X.presheaf.map (homOfLE h).op).hom (constFn p U c) = constFn p V c := fun U V h c =>
      congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))
        (Scheme.Hom.appLE_map p (U := ⊤) (V := U) (fun _ _ => trivial) (homOfLE h).op)
    simp only [map_sum, map_mul, e, Finset.mul_sum, (s _).compat l l']
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real}
section Test
variable {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} (u : ρ.UTest p y₀)
end Test
section Cover
variable {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} (t : ρ.GeoTest p y₀)
end Cover
section Base
variable {M : RatModel o Ω} {U₀ : M.Z.Opens} {EE : M.Lat S.J} (Q : Clos ρ M U₀ EE)
variable {Q} {p : ℕ} [Fact p.Prime] {y : Sp (OO p) ⟶ M.Z} {y₀ : S.R →+* PadicAlgCl p} {t : ρ.GeoTest p y₀}
  (c : Q.Fac y t.u)
end Base
section Main
variable {M : RatModel o Ω} {U₀ : M.Z.Opens} {EE : M.Lat S.J} {Q : Clos ρ M U₀ EE}
  {p : ℕ} [Fact p.Prime] {y : Sp (OO p) ⟶ M.Z} {y₀ : S.R →+* PadicAlgCl p} {t : ρ.GeoTest p y₀}
  (c : Q.Fac y t.u)
noncomputable def genMap : pullback t.u.G.hom (jK t.u.V) ⟶ pullback ρ.P.A.hom Q.u₀ :=
  pullback.lift (t.u.U.gen.hom.left ≫ t.u.φ) (pullback.snd _ _ ≫ c.yK) (by
    have h1 : t.u.φ ≫ ρ.P.A.hom = t.u.A.A.hom ≫ spMap t.u.yK := t.u.cart.1.w
    have h2 : t.u.U.gen.hom.left ≫ t.u.A.A.hom = pullback.snd t.u.G.hom (jK t.u.V) := Over.w _
    rw [Category.assoc, Category.assoc, c.yK_u, h1, ← h2]
    exact (Category.assoc _ _ _).symm)
noncomputable def ptA (a : t.u.PtC) : Sp (PadicAlgCl p) ⟶ pullback ρ.P.A.hom Q.u₀ := a.left ≫ genMap c
end Main
end GlobalTheory.ZH.TestMap


