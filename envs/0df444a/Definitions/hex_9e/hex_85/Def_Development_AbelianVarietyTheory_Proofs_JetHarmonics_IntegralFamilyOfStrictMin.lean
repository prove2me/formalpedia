-- Prove2me | Definitions.hex_9e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFamilyOfStrictMin
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFamilyOfStrictMin
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T07:40:43.453712+00:00
-- url     : https://prove2.me/theorems/9e851c13-0312-599a-8231-8345efb42d36
-- title:
--   Integral Family Of Strict Min
-- statement:
--   Definitions and structural lemmas for Integral Family Of Strict Min, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralFamilyOfStrictMin.lean

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_39.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsFamRep
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Theorems.hex_0e.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_DVR_hasVal_of_ne_zero
import Theorems.hex_4e.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_DVR_hasVal_unique
import Theorems.hex_e3.hex_d9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_ne_zero_of_hasVal
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
namespace FamInt
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
open Classical in

def ordFn (hϖ : Irreducible ϖ) (c : FractionRing V) : WithTop ℚ :=
  if h : c = 0 then ⊤ else (((hasVal_of_ne_zero hϖ h).choose : ℚ) : WithTop ℚ)
theorem ordFn_of_hasVal (hϖ : Irreducible ϖ) {c : FractionRing V} {n : ℤ} (h : HasVal ϖ c n) :
    ordFn hϖ c = ((n : ℚ) : WithTop ℚ) := by
  have h0 := ne_zero_of_hasVal hϖ h
  rw [ordFn, dif_neg h0, hasVal_unique hϖ (hasVal_of_ne_zero hϖ h0).choose_spec h]
theorem ordFn_zero (hϖ : Irreducible ϖ) : ordFn hϖ 0 = ⊤ := by rw [ordFn, dif_pos rfl]
theorem le_ordFn_iff (hϖ : Irreducible ϖ) (c : FractionRing V) (n : ℤ) :
    ((n : ℚ) : WithTop ℚ) ≤ ordFn hϖ c ↔
      ∃ b : V, c = algebraMap V (FractionRing V) ϖ ^ n * algebraMap V (FractionRing V) b := by
  have hπ : algebraMap V (FractionRing V) ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective V (FractionRing V))).mpr hϖ.ne_zero
  constructor
  · intro h
    by_cases hc : c = 0
    · exact ⟨0, by simp [hc]⟩
    obtain ⟨m, hm⟩ := hasVal_of_ne_zero hϖ hc
    rw [ordFn_of_hasVal hϖ hm] at h
    have hnm : n ≤ m := by exact_mod_cast h
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = n + d := ⟨(m - n).toNat, by omega⟩
    obtain ⟨u, hu⟩ := hm
    exact ⟨ϖ ^ d * u, by rw [hu, zpow_add₀ hπ, zpow_natCast, map_mul, map_pow, _root_.mul_assoc]⟩
  · rintro ⟨b, rfl⟩
    by_cases hb : b = 0
    · rw [hb, map_zero, mul_zero, ordFn_zero]; exact le_top
    obtain ⟨d, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hϖ
    rw [ordFn_of_hasVal hϖ (n := n + d) ⟨u, by rw [zpow_add₀ hπ, zpow_natCast, map_mul, map_pow]; ring⟩]
    exact_mod_cast (by omega : n ≤ n + d)
def ordVal (hϖ : Irreducible ϖ) : AddValuation (FractionRing V) (WithTop ℚ) :=
  AddValuation.of (ordFn hϖ) (ordFn_zero hϖ)
    (by rw [ordFn_of_hasVal hϖ (n := 0) ⟨1, by simp⟩]; simp)
    (fun x y => by
      by_cases hx : x = 0
      · rw [hx, zero_add]; exact min_le_right _ _
      by_cases hy : y = 0
      · rw [hy, add_zero]; exact min_le_left _ _
      obtain ⟨n, hn⟩ := hasVal_of_ne_zero hϖ hx
      obtain ⟨m, hm⟩ := hasVal_of_ne_zero hϖ hy
      obtain ⟨a, ha⟩ := (le_ordFn_iff hϖ x (min n m)).1
        (by rw [ordFn_of_hasVal hϖ hn]; exact_mod_cast min_le_left n m)
      obtain ⟨b, hb⟩ := (le_ordFn_iff hϖ y (min n m)).1
        (by rw [ordFn_of_hasVal hϖ hm]; exact_mod_cast min_le_right n m)
      refine le_trans ?_ ((le_ordFn_iff hϖ (x + y) (min n m)).2 ⟨a + b, by rw [map_add, mul_add, ← ha, ← hb]⟩)
      rw [ordFn_of_hasVal hϖ hn, ordFn_of_hasVal hϖ hm]
      exact_mod_cast le_rfl)
    (fun x y => by
      have hπ : algebraMap V (FractionRing V) ϖ ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective V (FractionRing V))).mpr hϖ.ne_zero
      by_cases hx : x = 0
      · rw [hx, MulZeroClass.zero_mul, ordFn_zero, top_add]
      by_cases hy : y = 0
      · rw [hy, mul_zero, ordFn_zero, add_top]
      obtain ⟨n, u, hn⟩ := hasVal_of_ne_zero hϖ hx
      obtain ⟨m, w, hm⟩ := hasVal_of_ne_zero hϖ hy
      rw [ordFn_of_hasVal hϖ ⟨u, hn⟩, ordFn_of_hasVal hϖ ⟨w, hm⟩, ordFn_of_hasVal hϖ (n := n + m)
        ⟨u * w, by rw [hn, hm, zpow_add₀ hπ, Units.val_mul, map_mul]; ring⟩]
      push_cast; rfl)
def secLin {X : Scheme.{0}} {L : LB X} {n : ℕ} (c : Fin n → Γ(X, ⊤)) (t : Fin n → LB.Sec L) : LB.Sec L where
  f := fun j => ∑ i, resTop _ (c i) * (t i).f j
  compat := fun j j' => by
    rw [map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (SecOps.secScale (c i) (t i)).compat j j'
variable {D : DegData V (maximalIdeal V)}
end FamInt
end GlobalTheory


