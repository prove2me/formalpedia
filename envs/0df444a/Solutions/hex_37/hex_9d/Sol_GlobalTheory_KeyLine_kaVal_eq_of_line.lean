-- Prove2me | solution 1 for GlobalTheory.KeyLine.kaVal_eq_of_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:51:58.448775+00:00
-- url     : https://prove2.me/submissions/617c9906-b913-4545-ad81-9d7e2062a596

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyViaIsPullback
import Definitions.hex_69.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantBaseChangeStatement
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantFromIntersectionUniqueStatement
import Definitions.hex_26.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtensionStatement
import Definitions.hex_e7.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsUnitKoszulInvariantOfFiniteClosedFibreZerosStatement
import Definitions.hex_a8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusOfVia
import Theorems.hex_91.hex_54.Thm_GlobalTheory_KeyLine_eq_of_line
import Theorems.hex_e8.hex_c8.Thm_GlobalTheory_KeyLine_exists_onLine
import Theorems.hex_3b.hex_ac.Thm_GlobalTheory_KeyLine_onLine_zero
import Theorems.hex_1e.hex_1f.Thm_GlobalTheory_KeyLine_onLine_one
import Theorems.hex_7a.hex_e7.Thm_GlobalTheory_KeyLine_exists_isLinePt
import Theorems.hex_12.hex_65.Thm_GlobalTheory_KeyLine_IsLinePt_g_eq
import Theorems.hex_be.hex_df.Thm_GlobalTheory_KeyLine_IsLinePt_cancel
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_65.hex_60.Thm_GlobalTheory_KeyLine_IsLinePt_via
import Theorems.hex_5a.hex_ca.Thm_GlobalTheory_KeyLine_finZ_of_via_id
import Theorems.hex_a4.hex_54.Thm_GlobalTheory_KeyLine_finite_closedFibre
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_42.hex_00.Thm_GlobalTheory_SqZero_IsAway_cancel
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_8a.hex_fc.Thm_GlobalTheory_T_exists_keyInvariant_after_dvr_extension
import Theorems.hex_1d.hex_9b.Thm_GlobalTheory_T_isUnit_koszulInvariant_of_finite_closedFibre_zeros
import Theorems.hex_1f.hex_75.Thm_GlobalTheory_T_keyInvariantFromIntersection_unique
import Theorems.hex_76.hex_93.Thm_GlobalTheory_T_keyInvariant_baseChange
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open GlobalTheory GlobalTheory.KeyLine
variable {K R R' : Type} [CommRing K] [CommRing R] [CommRing R'] {n : ℕ}
variable {x : KeyIn K} (s₀ s₁ : Fin x.P.g → RR x n)
variable {s₀ s₁} {f : K →+* R} {τ : R} {y : KeyIn R} {s : Fin y.P.g → RR y n} {g : R →+* R'} {y' : KeyIn R'}
  {s' : Fin y'.P.g → RR y' n}
open Polynomial
namespace GlobalTheory.KeyLine
theorem _root_.solution : Out.Laws → ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x' : KeyIn K) (n l l' : ℕ) (al : ℕ → Matrix (Fin 4) (Fin 4) ℤ) (s₀ s₁ : Fin x'.P.g → RR x' n) (κ₀ κ₁ : Kˣ), admitted x'.P.g n l l' al → (∀ (t : K) (s : Fin x'.P.g → RR x' n), (∀ i c, (show Γ(x'.P.A.left, x'.P.L.U c) from (s i).f c) = AbLaw.cst x'.P.A.hom _ (1 - t) * (show Γ(x'.P.A.left, x'.P.L.U c) from (s₀ i).f c) + AbLaw.cst x'.P.A.hom _ t * (show Γ(x'.P.A.left, x'.P.L.U c) from (s₁ i).f c)) → FinZ x' s) → KaVal x' n l l' al s₀ κ₀ → KaVal x' n l l' al s₁ κ₁ → κ₀ = κ₁ := by
  intro hL K _ _ _ x n l l' al s₀ s₁ κ₀ κ₁ hA hfin h₀ h₁
  let V : ∀ (R : Type) [CommRing R], (K[X] →+* R) → Rˣ → Prop := fun R _ ψ κ =>
    ∃ y s, IsLinePt s₀ s₁ (ψ.comp C) (ψ X) y s ∧ KaVal y n l l' al s κ
  have adm : ∀ {R : Type} [CommRing R] {f : K →+* R} {τ : R} {y : KeyIn R} {s : Fin y.P.g → RR y n},
      IsLinePt s₀ s₁ f τ y s → admitted y.P.g n l l' al := fun h => by rw [h.g_eq]; exact hA
  have hev : ∀ a : K, (evalRingHom a).comp C = RingHom.id K := fun a => RingHom.ext fun _ => eval_C
  have hpt : ∀ (a : K) (r : Fin x.P.g → RR x n) (κ : Kˣ), (∀ i, OnLine x a (s₀ i) (s₁ i) (r i)) →
      KaVal x n l l' al r κ → V K (evalRingHom a) κ := by
    intro a r κ hr hκ
    obtain ⟨y, s, hy⟩ := exists_isLinePt s₀ s₁ (RingHom.id K) a
    obtain ⟨φ, w, hg, H, hs⟩ := IsLinePt.via (t := a) hy hr
    refine ⟨y, s, ?_, GlobalTheory.T.keyInvariant_baseChange hL K K x y _ φ w n l l' al hg r s κ hA H hs hκ⟩
    rw [hev, show evalRingHom a X = a from eval_X]
    exact hy
  refine eq_of_line V ?_ ?_ ?_ ?_ (hpt 0 s₀ κ₀ (fun i => onLine_zero x _ _) h₀)
    (hpt 1 s₁ κ₁ (fun i => onLine_one x _ _) h₁)
  · rintro R R' _ _ _ _ _ ψ g κ ⟨y, s, hy, hκ⟩
    obtain ⟨y', s', hy'⟩ := exists_isLinePt s₀ s₁ (g.comp (ψ.comp C)) (g (ψ X))
    obtain ⟨φ, w, hg, H, hs⟩ := hy.cancel hy'
    exact ⟨y', s', hy', GlobalTheory.T.keyInvariant_baseChange hL R R' y y' g φ w n l l' al hg s s' κ (adm hy) H hs hκ⟩
  · rintro L _ ψ κ κ' ⟨y, s, hy, hκ⟩ ⟨y', s', hy', hκ'⟩
    haveI : CharZero L := (RingHom.charZero_iff (ψ.comp C).injective).1 inferInstance
    obtain ⟨φ, w, hg, H, hs⟩ := hy.cancel (g := RingHom.id L) hy'
    exact GlobalTheory.T.keyInvariantFromIntersection_unique hL L y' n l l' al s' _ _ (adm hy')
      (GlobalTheory.T.keyInvariant_baseChange hL L L y y' _ φ w n l l' al hg s s' κ (adm hy) H hs hκ) hκ'
  · rintro O _ _ _ ψ r κ hr ⟨yk, sk, hyk, zk, chk, -, -, -, -, -, -, -, hE, -⟩
    obtain ⟨y, s, hy⟩ := exists_isLinePt s₀ s₁ (ψ.comp C) (ψ X)
    obtain ⟨φ, w, hg, H, hs⟩ := hy.cancel (g := r) hyk
    have hu : IsUnit ((degProd y.P.g n l l' : ℕ) : O) := by
      obtain ⟨-, h₂, h₃, -⟩ := adm hy
      have hne : degProd y.P.g n l l' ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj => by
        have : j * n ≤ y.P.g * n := Nat.mul_le_mul_right n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
        exact Nat.mul_ne_zero (by omega) (by omega)
      have := (Ne.isUnit (Nat.cast_ne_zero.2 hne : ((degProd y.P.g n l l' : ℕ) : K) ≠ 0)).map (ψ.comp C)
      rwa [map_natCast] at this
    obtain ⟨O', _, _, _, j, r', y', φ', w', hg', s', u, hj, -, hr', H', hs', hu'⟩ :=
      GlobalTheory.T.exists_keyInvariant_after_dvr_extension hL O K r y yk φ w n l l' al _ hg s sk zk chk hr (adm hy) hu H hs hE
    exact ⟨O', inferInstance, inferInstance, inferInstance, j, r', u, hj, hr', y', s', hy.trans hg' H' hs', hu'⟩
  · rintro a O _ _ _ ψ r L _ g κ u e hψ hr hgi ⟨yL, sL, hyL, hκ⟩ hu he
    letI : Algebra ℚ O := ((ψ.comp C).comp (algebraMap ℚ K)).toAlgebra
    obtain ⟨y, s, hy⟩ := exists_isLinePt s₀ s₁ (ψ.comp C) (ψ X)
    obtain ⟨φ, w, hg, H, hs⟩ := hy.cancel (g := g) hyL
    obtain ⟨yk, sk, hyk⟩ := exists_isLinePt s₀ s₁ (RingHom.id K) a
    choose t ht using fun i => exists_onLine x a (s₀ i) (s₁ i)
    obtain ⟨φ₀, w₀, hg₀, H₀, hs₀⟩ := IsLinePt.via (t := a) hyk ht
    have hk := finZ_of_via_id hg₀ H₀ hs₀ (hfin a t fun i c => congrFun (ht i) c)
    obtain ⟨φ₁, w₁, hg₁, H₁, hs₁⟩ := hy.cancel (g := r) (y' := yk) (s' := sk) (by
      rw [← RingHom.comp_assoc, hψ, hev, show r (ψ X) = a from (RingHom.congr_fun hψ X).trans eval_X]
      exact hyk)
    exact GlobalTheory.T.isUnit_koszulInvariant_of_finite_closedFibre_zeros hL O L g y yL φ w n l l' al hg s sL κ u e hgi (adm hy) H hs
      (finite_closedFibre hr hg₁ H₁ hs₁ hk) hκ hu he
end GlobalTheory.KeyLine
