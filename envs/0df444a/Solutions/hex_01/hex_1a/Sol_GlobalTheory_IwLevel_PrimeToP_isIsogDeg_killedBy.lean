-- Prove2me | solution 1 for GlobalTheory.IwLevel.PrimeToP.isIsogDeg_killedBy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:10:24.826476+00:00
-- url     : https://prove2.me/submissions/7a63bf72-382d-4516-b1e5-b8f1ae7e3a54

import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_ca.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KilledByIdealFiniteEtale
import Definitions.hex_e8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyDegreeOfPointCount
import Definitions.hex_e6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorCardKilledByIdealEqAbsNormPowStatement
import Definitions.hex_cc.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsogenyDegreeKilledByPrimeToPHarrisTaylor
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_d1.hex_5e.Thm_GlobalTheory_T_harrisTaylor_card_killed_by_ideal_eq_absNorm_pow
import Theorems.hex_a5.hex_6e.Thm_GlobalTheory_T_isogeny_degree_of_point_count
import Theorems.hex_9b.hex_4f.Thm_GlobalTheory_T_killed_by_ideal_finite_etale
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IwLevel GlobalTheory.IwLevel.PrimeToP
namespace GlobalTheory.IwLevel.PrimeToP
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (R : Type) [CommRing R] (b : GlobalTheory.UPel.HT.Base D R) (N : ℕ) (S : Scheme.{0}) (s : S ⟶ Sp R) (o : GlobalTheory.UPel.HT.Obj b N s), (∀ c : 𝓞 D.F, c ≠ 0 → GlobalTheory.IwLevel.IsIsogDeg (o.act.act (algebraMap (𝓞 D.F) D.O c)) ((Algebra.norm ℤ c).natAbs ^ (D.m * D.n))) → ∀ (𝔟 : Ideal (𝓞 D.F)), 𝔟 ⊔ Ideal.span {(p : 𝓞 D.F)} = ⊤ → ∀ (K : Over S) (i : K ⟶ o.A), Mono i → (∀ (T : Over S) (x : T ⟶ o.A), GlobalTheory.IwLevel.InSub i x ↔ GlobalTheory.IwLevel.KilledBy (GlobalTheory.IwLevel.htAct o) (𝔟.map (algebraMap (𝓞 D.F) D.O)) x) → GlobalTheory.IwLevel.IsIsogDeg (toUnit K) (Ideal.absNorm 𝔟 ^ (D.m * D.n)) := by
  intro p _ D R _ b N S s o _hdeg 𝔟 h𝔟 K i hi hK
  obtain ⟨K', i', hi', hfin, het, hK'⟩ := GlobalTheory.T.killed_by_ideal_finite_etale p D R b N S s o 𝔟 h𝔟
  have hne : 𝔟 ≠ ⊥ := by
    rintro rfl
    rw [bot_sup_eq] at h𝔟
    have h1 := congrArg Ideal.absNorm h𝔟
    rw [Ideal.absNorm_span_singleton, Ideal.absNorm_top] at h1
    have h2 : Algebra.norm ℤ ((p : ℤ) : 𝓞 D.F) = (p : ℤ) ^ Module.finrank ℤ (𝓞 D.F) := by
      rw [← Algebra.norm_algebraMap]; rfl
    rw [Int.cast_natCast] at h2
    rw [h2, Int.natAbs_pow, Int.natAbs_natCast] at h1
    have hp := (Fact.out : p.Prime).one_lt
    have hr : 0 < Module.finrank ℤ (𝓞 D.F) := Module.finrank_pos
    have := Nat.one_lt_pow hr.ne' hp
    omega
  have hd : 1 ≤ Ideal.absNorm 𝔟 ^ (D.m * D.n) :=
    Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (fun h => hne (Ideal.absNorm_eq_zero_iff.1 h)))
  obtain ⟨u, hu⟩ : GlobalTheory.IwLevel.InSub i' i := (hK' K i).2 ((hK K i).1 ⟨𝟙 _, Category.id_comp _⟩)
  obtain ⟨v, hv⟩ : GlobalTheory.IwLevel.InSub i i' := (hK K' i').2 ((hK' K' i').1 ⟨𝟙 _, Category.id_comp _⟩)
  have : IsIso u := ⟨⟨v, by rw [← cancel_mono i, Category.assoc, hv, hu, Category.id_comp],
    by rw [← cancel_mono i', Category.assoc, hu, hv, Category.id_comp]⟩⟩
  have h3 := GlobalTheory.T.isogeny_degree_of_point_count o.A K' i' hi' hfin het _ hd fun k _ _ t => by
    rw [← GlobalTheory.T.harrisTaylor_card_killed_by_ideal_eq_absNorm_pow p D R b N S s o 𝔟 h𝔟 k t]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun y => hK' _ y)
  have h4 := (GlobalTheory.IwLevel.IsIsogDeg.of_isIso u).comp h3
  rwa [_root_.one_mul, toUnit_unique (u ≫ toUnit K') (toUnit K)] at h4
end GlobalTheory.IwLevel.PrimeToP
