-- Prove2me | solution 1 for GlobalTheory.CM.CMLat.exists_of_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:24:12.023058+00:00
-- url     : https://prove2.me/submissions/ee00dd44-8602-4ddf-93ed-75280eb4a798

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_e1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsIsKroneckerCharOfDiscr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_76.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsCyclotomicExtensionCyclotomicField28
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Theorems.hex_08.hex_60.Thm_GlobalTheory_CM_CMLat_f_injective
import Theorems.hex_4b.hex_85.Thm_GlobalTheory_CM_exists_type_period


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {K : Type} [Field K] [NumberField K]
open GlobalTheory.CM.CMLat
variable {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {Pe : D.La →+ (Fin g → ℂ)} {hP : IsPeriod D ty Pe} {p q : ℕ}
namespace GlobalTheory.CM.CMLat
theorem _root_.solution (D : Datum H) (h : D.p + D.q = 1) :
    ∃ (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Pe : D.La →+ (Fin g → ℂ)) (hP : IsPeriod D ty Pe) (Z : CMLat hP D.p D.q),
      IsTypeFn H D.p D.q ty ∧ Nontrivial D.La ∧ ∀ j, Function.Injective (Z.f j) ∧ Z.hh j = 1 := by
  obtain ⟨g, ty, Pe, hty, hP⟩ := exists_type_period D
  have key : ∀ p q, D.p = p → D.q = q → p + q = 1 → ∃ Z : CMLat hP p q, ∀ j, Z.hh j = 1 := by
    intro p q hp hq hpq
    rw [hp, hq] at hty
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (1 = p ∧ 0 = q) ∨ (0 = p ∧ 1 = q) := by omega
    · exact ⟨ofPositive hp hq hP hty, fun _ => rfl⟩
    · exact ⟨ofNegative hp hq hP hty, fun _ => rfl⟩
  obtain ⟨Z, hZ⟩ := key _ _ rfl rfl h
  exact ⟨g, ty, Pe, hP, Z, hty, Module.nontrivial_of_finrank_pos (R := 𝓞 E) (by rw [D.rank, h]; exact one_pos),
    fun j => ⟨Z.f_injective rfl j, hZ j⟩⟩
end GlobalTheory.CM.CMLat
