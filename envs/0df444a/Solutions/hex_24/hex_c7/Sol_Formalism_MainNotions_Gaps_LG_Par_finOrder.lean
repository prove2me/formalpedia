-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.Par.finOrder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:54:10.333736+00:00
-- url     : https://prove2.me/submissions/3f4b41df-0d8d-4fb0-9fbc-afc9837e3b48

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_9c.hex_68.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralIdx
import Definitions.hex_58.hex_5d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralRed
import Definitions.hex_d5.hex_a1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AdelstabL
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_b3.hex_c0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelv
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ec.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapStab
import Theorems.hex_a9.hex_bf.Thm_Formalism_MainNotions_Gaps_LG_loc_int_bound
import Theorems.hex_96.hex_34.Thm_Formalism_MainNotions_Gaps_LG_exists_place
import Theorems.hex_60.hex_20.Thm_Formalism_MainNotions_Gaps_LG_Par_U_le_stab
import Theorems.hex_bc.hex_7e.Thm_Formalism_MainNotions_Gaps_LG_Par_LbV_int
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e8.hex_7d.Thm_Formalism_UG_P_UG_inclusion_injective
import Theorems.hex_00.hex_68.Thm_Formalism_UG_P_adelstab_core
import Theorems.hex_5c.hex_34.Thm_Formalism_UG_P_adelstab_incl_C
import Theorems.hex_8d.hex_a0.Thm_Formalism_UG_P_afsplit_prV_inclE
import Theorems.hex_fc.hex_e2.Thm_Formalism_UG_P_afsplit_prV_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.UG.P Formalism.BasicNotions Formalism.FrobeniusOrbits
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
open Formalism.MainNotions.Gaps.LG.Par
variable {k : ℕ} (P : Par F E k)
namespace Formalism.MainNotions.Gaps.LG.Par
theorem _root_.solution (hτ : ∀ τ : E →+* ℂ, τ.comp (P.σ : E →+* E) = (starRingEnd ℂ).comp τ)
    (hH : IsHerm (P.σ : E →+* E) P.J) (hdet : IsUnit P.J.det) (hdef : IsTotDef P.σ P.J)
    (hIw : P.IwLe) (c₁ : 𝓞 F) (hc₁ : c₁ ≠ 0)
    (hc : ∀ j, (Pi.single j (algebraMap (𝓞 F) E c₁) : Fin k → E) ∈ P.Lb)
    (hInt : ∀ x ∈ P.Lb, ∀ i, x i ∈ intOE E)
    (S : P.Splits) (y : GL (Fin k) 𝒜) (hy : y ∈ P.GA) (γ : GL (Fin k) E)
    (hγ : γ ∈ UJ (P.σ : E →+* E) P.J)
    (hmem : bc ιA γ ∈ (P.U S).map (MulAut.conj y).toMonoidHom) : IsOfFinOrder γ := by
  obtain ⟨c₂, hc₂, hb⟩ := loc_int_bound F E
  have hfin := adelstab_core P.σ P.J hτ hH hdet hdef P.Lad (P.U S) (P.U_le_stab hIw S) c₁ c₂ hc₁ hc₂
    (by
      intro x hx v
      have e : (fun i => prV (E := E) v (levelafC E c₁ * x i)) =
          ∑ j, (⟨prV (E := E) v (x j), afsplit_prV_int v _ (hx j)⟩ : intV E v) •
            (fun i => inclE (F := F) (v.adicCompletion F)
              ((Pi.single j (algebraMap (𝓞 F) E c₁) : Fin k → E) i)) := by
        ext i
        rw [Finset.sum_apply, Finset.sum_eq_single i]
        · rw [map_mul, ← adelstab_incl_C, afsplit_prV_inclE, Pi.smul_apply, Pi.single_eq_same, Subring.smul_def,
            smul_eq_mul, mul_comm]
        · intro j _ hj
          rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hj), map_zero, smul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      show (fun i => prV (E := E) v (levelafC E c₁ * x i)) ∈ P.LbV v
      rw [e]
      exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hc j, rfl⟩))
    (by
      intro x hx i
      exact hb _ fun w => P.LbV_int hInt w _ (hx w) i)
    ⟨y, hy⟩
  obtain ⟨u, hu, hconj⟩ := hmem
  have hu_eq : bc ιA γ = y * u * y⁻¹ := by rw [← hconj]; rfl
  have hGA : bc ιA γ ∈ P.GA := by
    rw [hu_eq]; exact mul_mem (mul_mem hy hu.1) (inv_mem hy)
  have hnt : Nontrivial 𝔸 := by
    obtain ⟨v, -⟩ := exists_place F 2 Nat.prime_two
    exact (evalV F v).toRingHom.domain_nontrivial
  rw [← (UG_inclusion_injective F E (Fin k) 𝔸 hnt).isOfFinOrder_iff]
  by_contra hno
  have hinj := injective_pow_iff_not_isOfFinOrder.2 hno
  let f : ℕ → stabAt ((ratPts P.σ P.J 𝔸).subgroupOf (UPts P.σ P.J 𝔸))
      ((P.U S).subgroupOf (UPts P.σ P.J 𝔸)) ⟨y, hy⟩ := fun n =>
    ⟨⟨⟨bc ιA γ ^ n, pow_mem hGA n⟩, by
      rw [Subgroup.mem_subgroupOf]
      exact pow_mem (⟨γ, hγ, rfl⟩ : bc ιA γ ∈ ratPts P.σ P.J 𝔸) n⟩, by
      show _ ∈ (P.U S).subgroupOf (UPts P.σ P.J 𝔸)
      rw [Subgroup.mem_subgroupOf]
      show y⁻¹ * bc ιA γ ^ n * y ∈ P.U S
      have : y⁻¹ * bc ιA γ ^ n * y = u ^ n := by rw [hu_eq, conj_pow]; group
      rw [this]
      exact pow_mem hu n⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply hinj
    exact congrArg (fun z => ((z.1.1 : UPts P.σ P.J 𝔸) : GL (Fin k) 𝒜)) hab
  have hN : Finite ℕ := Finite.of_injective f hf
  exact not_finite ℕ
end Formalism.MainNotions.Gaps.LG.Par
