-- Prove2me | solution 1 for GlobalTheory.PolyRealU.poly_infU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:15:11.673579+00:00
-- url     : https://prove2.me/submissions/fc03fbee-599c-419e-b4b2-e276336dbd67

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_ec.hex_b1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoproductAdjoin
import Definitions.hex_dc.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClozelCohomology_ContinuousEntryPairings_UnitaryCoordinateAlgebraDense
import Theorems.hex_7f.hex_ba.Thm_GlobalTheory_PolyRealU_continuous_entry
import Theorems.hex_96.hex_8b.Thm_GlobalTheory_PolyRealU_coord_conj
import Theorems.hex_b8.hex_29.Thm_GlobalTheory_PolyRealU_entry_inv
import Theorems.hex_bd.hex_9d.Thm_GlobalTheory_PolyRealU_eq_of_entry
import Theorems.hex_53.hex_84.Thm_GlobalTheory_PolyRealU_coprod_adjoin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_df.hex_28.Thm_UpperTheory_Reformulated_B_CoproductAdjoin_coprod_adjoin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.PolyRealU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.PolyRealU
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), (∀ p ∈ Algebra.adjoin ℂ {f : infU E n → ℂ | ∃ (τ : E →+* ℂ) (i j : Fin n), f = fun x => (cEmb τ x.1).val i j}, Continuous p) ∧ (∀ p ∈ Algebra.adjoin ℂ {f : infU E n → ℂ | ∃ (τ : E →+* ℂ) (i j : Fin n), f = fun x => (cEmb τ x.1).val i j}, star p ∈ Algebra.adjoin ℂ {f : infU E n → ℂ | ∃ (τ : E →+* ℂ) (i j : Fin n), f = fun x => (cEmb τ x.1).val i j}) ∧ (∀ x y : infU E n, x ≠ y → ∃ p ∈ Algebra.adjoin ℂ {f : infU E n → ℂ | ∃ (τ : E →+* ℂ) (i j : Fin n), f = fun x => (cEmb τ x.1).val i j}, p x ≠ p y) ∧ (∀ p ∈ Algebra.adjoin ℂ {f : infU E n → ℂ | ∃ (τ : E →+* ℂ) (i j : Fin n), f = fun x => (cEmb τ x.1).val i j}, (fun x => p x⁻¹) ∈ Algebra.adjoin ℂ {f : infU E n → ℂ | ∃ (τ : E →+* ℂ) (i j : Fin n), f = fun x => (cEmb τ x.1).val i j}) ∧ ∀ p ∈ Algebra.adjoin ℂ {f : infU E n → ℂ | ∃ (τ : E →+* ℂ) (i j : Fin n), f = fun x => (cEmb τ x.1).val i j}, ∃ (m : ℕ) (a b : Fin m → infU E n → ℂ), (∀ i, a i ∈ Algebra.adjoin ℂ {f : infU E n → ℂ | ∃ (τ : E →+* ℂ) (i j : Fin n), f = fun x => (cEmb τ x.1).val i j} ∧ b i ∈ Algebra.adjoin ℂ {f : infU E n → ℂ | ∃ (τ : E →+* ℂ) (i j : Fin n), f = fun x => (cEmb τ x.1).val i j}) ∧ ∀ x k, p (x * k) = ∑ i, a i x * b i k := by
  intro E _ _ _ n
  have hstar : ∀ (τ : E →+* ℂ) (i j : Fin n), (fun x : infU E n => star ((cEmb τ x.1).val i j)) ∈
      Algebra.adjoin ℂ {f : infU E n → ℂ | ∃ (τ : E →+* ℂ) (i j : Fin n), f = fun x => (cEmb τ x.1).val i j} :=
    fun τ i j => Algebra.subset_adjoin
      ⟨ComplexEmbedding.conjugate τ, i, j, funext fun x => (coord_conj τ _).symm⟩
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun x y hxy => ?_, fun p hp => ?_, coprod_adjoin _ ?_⟩
  · induction hp using Algebra.adjoin_induction with
    | mem p hp =>
      obtain ⟨τ, i, j, rfl⟩ := hp
      exact continuous_entry τ i j
    | algebraMap c => exact continuous_const
    | add p q _ _ hp hq => exact hp.add hq
    | mul p q _ _ hp hq => exact hp.mul hq
  · induction hp using Algebra.adjoin_induction with
    | mem p hp =>
      obtain ⟨τ, i, j, rfl⟩ := hp
      exact hstar τ i j
    | algebraMap c => exact Subalgebra.algebraMap_mem _ (star c)
    | add p q _ _ hp hq => rw [star_add]; exact add_mem hp hq
    | mul p q _ _ hp hq => rw [star_mul]; exact mul_mem hq hp
  · by_contra h
    push Not at h
    exact hxy (eq_of_entry fun τ i j => h _ (Algebra.subset_adjoin ⟨τ, i, j, rfl⟩))
  · induction hp using Algebra.adjoin_induction with
    | mem p hp =>
      obtain ⟨τ, i, j, rfl⟩ := hp
      convert hstar τ j i using 2 with x
      exact entry_inv τ x.1 i j
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add p q _ _ hp hq => exact add_mem hp hq
    | mul p q _ _ hp hq => exact mul_mem hp hq
  · rintro _ ⟨τ, i, j, rfl⟩
    refine ⟨n, fun l x => (cEmb τ x.1).val i l, fun l x => (cEmb τ x.1).val l j,
      fun l => ⟨Algebra.subset_adjoin ⟨τ, i, l, rfl⟩, Algebra.subset_adjoin ⟨τ, l, j, rfl⟩⟩, fun x k => ?_⟩
    change (cEmb τ (x.1 * k.1)).val i j = _
    rw [map_mul, Units.val_mul, Matrix.mul_apply]
end GlobalTheory.PolyRealU
