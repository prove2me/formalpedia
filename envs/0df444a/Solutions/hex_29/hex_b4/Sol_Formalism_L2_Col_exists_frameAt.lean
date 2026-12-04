-- Prove2me | solution 1 for Formalism.L2.Col.exists_frameAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:49:50.202159+00:00
-- url     : https://prove2.me/submissions/5cbf7adb-e38c-42eb-ab18-4eb10a5dbd4a

import Mathlib
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c0.hex_d7.Def_Formalism_LocalToGlobal_Columns_Inputs
import Definitions.hex_e3.hex_ba.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DimensionMassJointBound
import Definitions.hex_df.hex_fe.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_OneAddInvPowLeExpOne
import Definitions.hex_cf.hex_07.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FactorialProductRearrangement
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Theorems.hex_96.hex_b7.Thm_Formalism_L2_Col_exists_mul_sub_one_mem
import Theorems.hex_84.hex_5b.Thm_Formalism_L2_Col_mem_smul_of_smul_mem
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7b.hex_67.Thm_Formalism_L2_Col_atW_finite
import Theorems.hex_7e.hex_c0.Thm_Formalism_L2_Col_atW_free
import Theorems.hex_e2.hex_5d.Thm_Formalism_L2_Col_atW_restrictScalars
import Theorems.hex_5a.hex_08.Thm_Formalism_L2_Col_finrank_atW
import Theorems.hex_90.hex_97.Thm_Formalism_L2_Col_le_atW
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
namespace Formalism.L2.Col
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) (N : Submodule (𝓞 K) V) (hfg : N.FG)
    (hspan : Submodule.span K (N : Set V) = ⊤) {n : ℕ} (hn : finrank K V = n) :
    ∃ β : V → (Fin n → 𝓞 K ⧸ w.asIdeal), FrameAt w N β := by
  classical
  have := atW_finite w hfg
  have := atW_free w hfg
  have hr : finrank (Ow w) (atW w N) = n := by rw [finrank_atW w hfg, hspan, finrank_top, hn]
  let b : Basis (Fin n) (Ow w) (atW w N) := Module.finBasisOfFinrankEq _ _ hr
  have hunit : ∀ y : w.asIdeal.primeCompl, IsUnit (Ideal.Quotient.mk w.asIdeal (y : 𝓞 K)) := by
    intro y
    obtain ⟨t, ht⟩ := exists_mul_sub_one_mem w y.2
    refine isUnit_iff_exists_inv'.mpr ⟨Ideal.Quotient.mk w.asIdeal t, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk w.asIdeal)]
    exact Ideal.Quotient.eq.mpr ht
  let ρ : Ow w →+* 𝓞 K ⧸ w.asIdeal :=
    IsLocalization.lift (M := w.asIdeal.primeCompl) (g := Ideal.Quotient.mk w.asIdeal) hunit
  have hρ : ∀ a : 𝓞 K, ρ (algebraMap (𝓞 K) (Ow w) a) = Ideal.Quotient.mk w.asIdeal a :=
    fun a => IsLocalization.lift_eq hunit a
  have hmem : ∀ x : V, x ∈ localization₂ w.asIdeal N ↔ x ∈ atW w N := by
    intro x
    rw [← atW_restrictScalars, Submodule.restrictScalars_mem]
  let β : V → (Fin n → 𝓞 K ⧸ w.asIdeal) := fun x =>
    if hx : x ∈ atW w N then fun i => ρ (b.repr ⟨x, hx⟩ i) else 0
  have hβ : ∀ (x : V) (hx : x ∈ atW w N), β x = fun i => ρ (b.repr ⟨x, hx⟩ i) := fun x hx => dif_pos hx
  have hsmul : ∀ (a : 𝓞 K), ∀ x ∈ localization₂ w.asIdeal N, β (a • x) = Ideal.Quotient.mk w.asIdeal a • β x := by
    intro a x hx
    have hx' := (hmem x).1 hx
    have hax : a • x ∈ atW w N := (hmem _).1 (Submodule.smul_mem _ a hx)
    rw [hβ _ hax, hβ _ hx']
    funext i
    have e : (⟨a • x, hax⟩ : atW w N) = algebraMap (𝓞 K) (Ow w) a • (⟨x, hx'⟩ : atW w N) :=
      Subtype.ext (algebraMap_smul (Ow w) a x).symm
    rw [e, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, hρ]
    rfl
  refine ⟨β, ⟨?_, hsmul, ?_, ?_, ?_⟩⟩
  · intro x hx y hy
    have hx' := (hmem x).1 hx
    have hy' := (hmem y).1 hy
    rw [hβ _ ((atW w N).add_mem hx' hy'), hβ _ hx', hβ _ hy']
    funext i
    have e : (⟨x + y, (atW w N).add_mem hx' hy'⟩ : atW w N) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
    rw [e, map_add, Finsupp.add_apply, map_add]
    rfl
  · intro x hx
    exact dif_neg fun h => hx ((hmem x).2 h)
  · intro c
    choose a ha using fun i => Ideal.Quotient.mk_surjective (c i)
    let x' : atW w N := ∑ i, algebraMap (𝓞 K) (Ow w) (a i) • b i
    have h1 : β (x' : V) = c := by
      rw [hβ _ x'.2]
      funext i
      have : b.repr ⟨(x' : V), x'.2⟩ = b.repr x' := rfl
      rw [this, b.repr_sum_self, hρ, ha]
    obtain ⟨s, hs, hsx⟩ := mem_atW_iff.1 x'.2
    obtain ⟨t, ht⟩ := exists_mul_sub_one_mem w hs
    refine ⟨(t * s) • (x' : V), ?_, ?_⟩
    · rw [mul_smul]
      exact N.smul_mem t hsx
    · rw [hsmul _ _ ((hmem _).2 x'.2), h1]
      have : Ideal.Quotient.mk w.asIdeal (t * s) = 1 := by
        rw [← map_one (Ideal.Quotient.mk w.asIdeal)]
        exact Ideal.Quotient.eq.mpr ht
      rw [this, one_smul]
  · intro x hx h0
    have hx' : x ∈ atW w N := le_atW w N hx
    rw [hβ _ hx'] at h0
    have hterm : ∀ i, ((b.repr ⟨x, hx'⟩ i • b i : atW w N) : V) ∈ localization₂ w.asIdeal (w.asIdeal • N) := by
      intro i
      obtain ⟨a, s, has⟩ := IsLocalization.exists_mk'_eq w.asIdeal.primeCompl (b.repr ⟨x, hx'⟩ i)
      have ha : a ∈ w.asIdeal := by
        have h1 : ρ (b.repr ⟨x, hx'⟩ i) = 0 := congrFun h0 i
        have h2 : b.repr ⟨x, hx'⟩ i * algebraMap (𝓞 K) (Ow w) (s : 𝓞 K) = algebraMap (𝓞 K) (Ow w) a := by
          rw [← has]; exact IsLocalization.mk'_spec _ _ _
        have h3 := congrArg ρ h2
        rw [map_mul, h1, zero_mul, hρ] at h3
        exact Ideal.Quotient.eq_zero_iff_mem.mp h3.symm
      obtain ⟨t, ht, htb⟩ := mem_atW_iff.1 (b i).2
      refine ⟨(s : 𝓞 K) * t, fun h => (w.isPrime.mem_or_mem h).elim s.2 ht, ?_⟩
      rw [Submodule.coe_smul, ← has, mul_smul, smul_comm t, mk'_smul]
      exact Submodule.smul_mem_smul ha htb
    have hsum : x ∈ localization₂ w.asIdeal (w.asIdeal • N) := by
      have h1 : x = ((∑ i, b.repr ⟨x, hx'⟩ i • b i : atW w N) : V) := by rw [b.sum_repr]
      rw [h1, Submodule.coe_sum]
      exact Submodule.sum_mem _ fun i _ => hterm i
    obtain ⟨s, hs, hsx⟩ := hsum
    exact mem_smul_of_smul_mem w hs hx hsx
end Formalism.L2.Col
