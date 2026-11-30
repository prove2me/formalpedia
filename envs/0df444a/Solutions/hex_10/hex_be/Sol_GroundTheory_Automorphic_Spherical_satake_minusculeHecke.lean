-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.satake_minusculeHecke
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:25:22.407462+00:00
-- url     : https://prove2.me/submissions/34c79d85-cf4b-40c4-920f-dce732eaf5ec

import Mathlib
import Definitions.hex_12.hex_e1.Def_GroundTheory_AutomorphicForms_SphericalMinuscule
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
import Theorems.hex_ed.hex_41.Thm_GroundTheory_Automorphic_Spherical_lamS_injective
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_5b.hex_ae.Thm_GroundTheory_Automorphic_Spherical_apply_out
import Theorems.hex_5f.hex_24.Thm_GroundTheory_Automorphic_Spherical_exists_gMat
import Theorems.hex_b0.hex_7f.Thm_GroundTheory_Automorphic_Spherical_gMat_injective
import Theorems.hex_99.hex_73.Thm_GroundTheory_Automorphic_Spherical_gMat_mem_minusculeSet
import Theorems.hex_1f.hex_9d.Thm_GroundTheory_Automorphic_Spherical_iwasawaExponent_gMat
import Theorems.hex_e0.hex_75.Thm_GroundTheory_Automorphic_Spherical_iwasawaExponent_out
import Theorems.hex_91.hex_ed.Thm_GroundTheory_Automorphic_Spherical_satake_eq_sum
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Polynomial
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (k : ℕ) :
    satake μ (minusculeHecke μ k) = (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ) •
      ∑ S ∈ Finset.univ.powersetCard k,
        ((Nat.card (Pairs S → 𝓀[F]) : ℂ) • monomial (lamS S)) := by
  classical
  haveI : Fintype 𝓀[F] := Fintype.ofFinite _
  set Cs : Finset (GL (Fin n) F ⧸ integralGL F n) := (Finset.univ.powersetCard k).biUnion
    fun S => Finset.univ.image fun c : Pairs S → 𝓀[F] => (QuotientGroup.mk (gMat S c) : _)
  have hval : ∀ x, (minusculeHecke μ k : HeckeAlgebra μ) x =
      (minusculeSet F n k).indicator (fun _ => (1 : ℂ)) x := fun x => rfl
  rw [satake_eq_sum _ Cs]
  · congr 1
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hSk := (Finset.mem_powersetCard.1 hS).2
      rw [Finset.sum_image fun c _ c' _ h => gMat_injective S h]
      have : ∀ c : Pairs S → 𝓀[F], AddMonoidAlgebra.single (iwasawaExponent F n
          (QuotientGroup.mk (gMat S c) : GL (Fin n) F ⧸ integralGL F n).out)
          ((minusculeHecke μ k : HeckeAlgebra μ)
            (QuotientGroup.mk (gMat S c) : GL (Fin n) F ⧸ integralGL F n).out) =
          monomial (lamS S) := by
        intro c
        rw [iwasawaExponent_out, iwasawaExponent_gMat, apply_out, hval,
          Set.indicator_of_mem (hSk ▸ gMat_mem_minusculeSet S c)]
      simp only [this, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
      rw [Nat.cast_smul_eq_nsmul]
    · intro S _ S' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨c', -, hc'⟩ := Finset.mem_image.1 hx'
      have := congrArg (fun x : GL (Fin n) F ⧸ integralGL F n => iwasawaExponent F n x.out) hc'
      simp only [iwasawaExponent_out, iwasawaExponent_gMat] at this
      exact hne (lamS_injective this).symm
  · intro x hx
    rw [hval]
    refine Set.indicator_of_notMem (fun hm => hx ?_) _
    obtain ⟨S, hS, c, hc⟩ := exists_gMat hm
    rw [QuotientGroup.out_eq'] at hc
    exact Finset.mem_biUnion.2 ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hS⟩,
      Finset.mem_image.2 ⟨c, Finset.mem_univ _, hc⟩⟩
end GroundTheory.Automorphic.Spherical
