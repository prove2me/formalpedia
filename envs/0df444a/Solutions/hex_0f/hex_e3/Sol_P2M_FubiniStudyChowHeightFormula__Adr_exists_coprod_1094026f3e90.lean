-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_exists_coprod_1094026f3e90
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:41:21.016992+00:00
-- url     : https://prove2.me/submissions/f3eae941-1359-469b-8c6c-329168e84adb

import Mathlib
import Definitions.hex_5f.hex_0e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdj
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP
import Theorems.hex_76.hex_35.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_hom_of_le_9c718960a0ca
import Theorems.hex_68.hex_84.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_lift_of_coord_a46bdd1e29d1
import Theorems.hex_93.hex_69.Thm_P2M_FubiniStudyChowHeightFormula__Adr___eq_9b3be96c604b
import Theorems.hex_68.hex_a9.Thm_P2M_FubiniStudyChowHeightFormula__Adr_lift_ext_b32581988a40
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_d6.hex_7e.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Tag_comp_f_52f2fac65e93
import Theorems.hex_a3.hex_86.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Tag_id_f_012b2d1c0ce3
import Theorems.hex_ea.hex_5e.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_adj_e1b711de3831
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] P2M_FubiniStudyChowHeightFormula__Adr_Tag_comp_f_52f2fac65e93
attribute [local simp] P2M_FubiniStudyChowHeightFormula__Adr_Tag_id_f_012b2d1c0ce3



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}} {κ : DividedPowers I} {s : X ⟶ Sp R}
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution (U : Chart s) (S : Thick (dp0 R) s) (hS : InN κ S) (h : ⊤ ≤ S.x ⁻¹ᵁ U.1.1) (n : ℕ)
    (hn : 1 ≤ n) : ∃ (P : Thick (dp0 R) s) (i : S ⟶ P) (j : bas s U.1 ⟶ P), InN κ P ∧ IsLev P.δ n ∧
      ∀ (V : Thick (dp0 R) s), IsLev V.δ n → ∀ (φ : S ⟶ V) (b : bas s U.1 ⟶ V),
        ∃! ψ : P ⟶ V, i ≫ ψ = φ ∧ j ≫ ψ = b := by
  obtain ⟨-, d, t, ht⟩ := U.2
  obtain ⟨fS, hfS⟩ := @exists_hom_of_le R _ X s U.1 S.B₀ S.ring₀ S.x h
  choose zS hzS using fun k : Fin d => S.surj (fS (t (MvPolynomial.X k)))
  obtain ⟨jS, -⟩ := exists_lift_of_coord U.1 t ht S fS hfS zS hzS
  obtain ⟨P, i, y, hP, hlev, hy, huniv⟩ := exists_adj S hS d n hn
  have hbπ : ∀ {T : Thick (dp0 R) s} (a : bas s U.1 ⟶ T) (c : Sec s U.1.1), T.π (a.φ c) = a.φ₀ c :=
    fun a c => (a.comm c).symm
  have hyπ : ∀ k, P.π (y k) = 0 := fun k => (P.ker _).2 (hy k)
  obtain ⟨j, hj⟩ := exists_lift_of_coord U.1 t ht P (jS ≫ i).φ₀ (jS ≫ i).pt
    (fun k => (jS ≫ i).φ (t (MvPolynomial.X k)) + y k)
    (fun k => by
      simp only []
      rw [map_add, hyπ, add_zero, hbπ])
  refine ⟨P, i, j, hP, hlev, fun V hV φ b => ?_⟩
  have hiψ : ∀ (ψ : P ⟶ V), i ≫ ψ = φ → ∀ x, ψ.φ (i.φ x) = φ.φ x := by
    intro ψ e x
    rw [← Thick.comp_φ, e]
  let zV : Fin d → V.B := fun k => b.φ (t (MvPolynomial.X k)) - (jS ≫ φ).φ (t (MvPolynomial.X k))
  have hzV : ∀ k, zV k ∈ V.J := fun k => by
    refine (V.ker _).1 ?_
    simp only [zV, map_sub]
    exact sub_eq_zero.2 (π_eq U.1 b (jS ≫ φ) _)
  obtain ⟨ψ, ⟨hψ1, hψ2⟩, hψu⟩ := huniv V hV φ zV hzV
  refine ⟨ψ, ⟨hψ1, ?_⟩, ?_⟩
  · apply lift_ext U.1 t ht
    intro k
    rw [Thick.comp_φ, hj k, map_add, hψ2]
    simp only [zV]
    rw [Thick.comp_φ jS i, Thick.comp_φ jS φ, hiψ ψ hψ1]
    ring
  · rintro ψ' ⟨h1, h2⟩
    apply hψu
    refine ⟨h1, fun k => ?_⟩
    have e1 : ψ'.φ (j.φ (t (MvPolynomial.X k))) = b.φ (t (MvPolynomial.X k)) := by
      rw [← Thick.comp_φ, h2]
    rw [hj k, map_add, Thick.comp_φ jS i, hiψ ψ' h1] at e1
    simp only [zV]
    rw [Thick.comp_φ jS φ, ← e1]
    ring
end FubiniStudyChowHeightFormula₂.Adr
