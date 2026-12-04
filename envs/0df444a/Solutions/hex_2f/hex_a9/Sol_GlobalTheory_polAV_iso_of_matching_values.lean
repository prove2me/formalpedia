-- Prove2me | solution 1 for GlobalTheory.polAV_iso_of_matching_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:03:32.712602+00:00
-- url     : https://prove2.me/submissions/b575e8b5-6bd5-4161-a516-8c1521f14542

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_MatchCoord_mem_of_le
import Theorems.hex_66.hex_49.Thm_GlobalTheory_MatchCoord_le_of_mem
import Theorems.hex_cd.hex_4a.Thm_GlobalTheory_MatchCoord_isFrameAt_genCoord
import Theorems.hex_e2.hex_c4.Thm_GlobalTheory_MatchCoord_hom_ext_of_separatesSections
import Theorems.hex_c7.hex_bb.Thm_GlobalTheory_MatchCoord_exists_iso_of_frames
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MatchCoord
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleSpan GlobalTheory.ThetaScalar
variable {F : Type} [Field F] {X X' Y : Scheme.{0}} {J : Type*}
variable (P P' : PolAV (Spec (CommRingCat.of F)))
variable {P P'} {x : J → (baseOver (Spec (CommRingCat.of F)) ⟶ P.A)}
  {x' : J → (baseOver (Spec (CommRingCat.of F)) ⟶ P'.A)} {τ : J → P.L.ι → F} {τ' : J → P'.L.ι → F}
namespace GlobalTheory.MatchCoord
namespace _root_.GlobalTheory
theorem _root_.solution (hA : AmpleSt) (P P' : PolAV (Spec (CommRingCat.of F)))
    (x : J → (baseOver (Spec (CommRingCat.of F)) ⟶ P.A)) (x' : J → (baseOver (Spec (CommRingCat.of F)) ⟶ P'.A))
    (j₀ : J) (h₀ : x j₀ = 1) (h₀' : x' j₀ = 1)
    (τ : ∀ j, LB.Gen (P.L.pull (Y := Sp F) (x j).left)) (τ' : ∀ j, LB.Gen (P'.L.pull (Y := Sp F) (x' j).left))
    (hτ : ∀ j, (τ j).IsGen) (hτ' : ∀ j, (τ' j).IsGen) {I K : Type} [Fintype I] [Fintype K]
    (s : I → H0 P.L 4) (s' : I → H0 P'.L 4) (t : K → H0 P.L 5) (t' : K → H0 P'.L 5)
    (hs : ∀ u, InSpan P.A.hom s u) (hs' : ∀ u, InSpan P'.A.hom s' u)
    (ht : ∀ u, InSpan P.A.hom t u) (ht' : ∀ u, InSpan P'.A.hom t' u)
    (vs : ∀ i j, ∃ c : F, HasValueAt (s i) (x j).left (genCoord (τ j)) c ∧
      HasValueAt (s' i) (x' j).left (genCoord (τ' j)) c)
    (vt : ∀ i j, ∃ c : F, HasValueAt (t i) (x j).left (genCoord (τ j)) c ∧
      HasValueAt (t' i) (x' j).left (genCoord (τ' j)) c)
    (dense : SeparatesSections (F := F) P.L fun j => (x j).left)
    (dense' : SeparatesSections (F := F) P'.L fun j => (x' j).left) :
    ∃ β : P.A ≅ P'.A, IsMonHom β.hom ∧ (∀ j, x j ≫ β.hom = x' j) ∧
      (∃ w : LB.Iso P.L (P'.L.pull β.hom.left), w.IsGen ∧ ∀ j, GenRel (F := F) w (τ j) (τ' j) 1) ∧
      ∀ (f : P.A ⟶ P.A) (f' : P'.A ⟶ P'.A) (r : J → J), (∀ j, x j ≫ f = x (r j)) → (∀ j, x' j ≫ f' = x' (r j)) →
        f ≫ β.hom = β.hom ≫ f' := by
  obtain ⟨β, hm, hβ, w, hw, hv⟩ := exists_iso_of_frames hA h₀ h₀' (fun j => isFrameAt_genCoord (hτ j))
    (fun j => isFrameAt_genCoord (hτ' j)) le_rfl rfl s s' t t' hs hs' ht ht' vs vt dense dense'
  refine ⟨β, hm, hβ, ⟨w, hw, fun j => ⟨fun _ => congrArg CommaMorphism.left (hβ j), fun a a' h => ?_⟩⟩,
    fun f f' r hf hf' => hom_ext_of_separatesSections P P' dense fun j => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ b, a = fun _ => b := ⟨a PUnit.unit, rfl⟩
    obtain ⟨a', rfl⟩ : ∃ b, a' = fun _ => b := ⟨a' PUnit.unit, rfl⟩
    have hm := mem_of_le (h PUnit.unit)
    have ha' : ⊤ ≤ (x' j).left ⁻¹ᵁ P'.L.U a' := by
      rw [← hβ]; exact le_of_mem (x := (x j).left ≫ β.hom.left) (mem_pull.1 hm.1)
    have e := hv j a a' (le_of_mem hm.2) ha'
    have n := left_ne_zero_of_mul (e.trans_ne ((isFrameAt_genCoord (hτ' j)).1 a' ha'))
    rw [Fintype.prod_unique, _root_.one_mul, zpow_neg, zpow_one]
    exact (eq_inv_mul_iff_mul_eq₀ n).2 e
  · rw [← Category.assoc, hf, hβ, ← Category.assoc, hβ, hf']
end _root_.GlobalTheory
end GlobalTheory.MatchCoord
