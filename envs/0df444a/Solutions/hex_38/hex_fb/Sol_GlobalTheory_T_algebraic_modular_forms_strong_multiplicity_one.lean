-- Prove2me | solution 1 for GlobalTheory.T.algebraic_modular_forms_strong_multiplicity_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:53:31.437381+00:00
-- url     : https://prove2.me/submissions/6e275bec-d1d8-44aa-9fbb-c0f7d8e68e49

import Mathlib
import Definitions.hex_20.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraicModularFormsStrongMultiplicityOne
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_30.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraicModularFormsStrongMultiplicityOneStatement
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Theorems.hex_6c.hex_66.Thm_GlobalTheory_HeckeRecon_finite_cosets
import Theorems.hex_cb.hex_4d.Thm_GlobalTheory_HeckeRecon_heckeD_add
import Theorems.hex_df.hex_4e.Thm_GlobalTheory_HeckeRecon_heckeD_one
import Theorems.hex_81.hex_fc.Thm_GlobalTheory_HeckeRecon_heckeD_smul
import Theorems.hex_6b.hex_a9.Thm_GlobalTheory_HeckeRecon_heckeD_zero
import Theorems.hex_96.hex_9a.Thm_GlobalTheory_HeckeRecon_rt_one
import Theorems.hex_40.hex_08.Thm_GlobalTheory_HeckeRecon_rt_rt
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_InertSph_commute_of_trivOutside
import Theorems.hex_38.hex_5e.Thm_GlobalTheory_InertUmax_mem_Umax_of_trivOutside_of_loc_integral
import Theorems.hex_c4.hex_f8.Thm_GlobalTheory_SatInd_CosetFin_finite_inert_support
import Theorems.hex_5e.hex_4a.Thm_GlobalTheory_SatInd_CosetFin_trivOutside_mul
import Theorems.hex_f5.hex_eb.Thm_GlobalTheory_SatInd_DCoset_finite_dcoset
import Theorems.hex_76.hex_0c.Thm_GlobalTheory_T_algebraicModularForms_heckeModules_iso_all_places
import Theorems.hex_d1.hex_01.Thm_GlobalTheory_T_doubleCosetOperator_translate_deeper_level_eq_smul
import Theorems.hex_d9.hex_0f.Thm_GlobalTheory_T_equivariant_iso_of_translationStable_graph
import Theorems.hex_aa.hex_43.Thm_GlobalTheory_T_exists_deeper_congruence_conj_into_congruence
import Theorems.hex_8d.hex_06.Thm_GlobalTheory_T_exists_trivOutside_inertDatum_local_eq
import Theorems.hex_b0.hex_28.Thm_GlobalTheory_T_finiteAdelicUnitary_eq_mul_trivOutside_place_and_at_place
import Theorems.hex_14.hex_ec.Thm_GlobalTheory_T_inertDatum_local_injective_on_trivOutside
import Theorems.hex_be.hex_dc.Thm_GlobalTheory_T_inertDatum_local_mem_unitaryGroup_antidiagonal
import Theorems.hex_81.hex_00.Thm_GlobalTheory_T_inertDatum_local_stdLatticeStabilizer_mem_maxCompact
import Theorems.hex_b1.hex_1f.Thm_GlobalTheory_T_inertDoubleCosetOperator_eq_inertHeckeOperator
import Theorems.hex_b6.hex_5e.Thm_GlobalTheory_T_inertHeckeOperator_level_independent
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.HeckeRecon
theorem recon : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a b : NG.AlgWt L n) (S₁ : Submodule ℂ (GAf L n → a.W)) (S₂ : Submodule ℂ (GAf L n → b.W)), NG.IsIrrRep a.ρ S₁ → NG.IsIrrRep b.ρ S₂ → ∀ N : ℕ, 0 < N → ∀ φ : (GAf L n → a.W) →ₗ[ℂ] (GAf L n → b.W), (∀ f ∈ S₁, (∀ κ, NG.Cong L n N κ → NG.rt L n κ f = f) → φ f ∈ S₂ ∧ ∀ κ, NG.Cong L n N κ → NG.rt L n κ (φ f) = φ f) → (∃ f ∈ S₁, (∀ κ, NG.Cong L n N κ → NG.rt L n κ f = f) ∧ φ f ≠ 0) → (∀ (g : GAf L n) (f : GAf L n → a.W), f ∈ S₁ → (∀ κ, NG.Cong L n N κ → NG.rt L n κ f = f) → φ (NG.heckeD (GlobalTheory.IsotOrth.congSub L n N) {x | ∃ u ∈ GlobalTheory.IsotOrth.congSub L n N, ∃ u' ∈ GlobalTheory.IsotOrth.congSub L n N, x = u * g * u'} f) = NG.heckeD (GlobalTheory.IsotOrth.congSub L n N) {x | ∃ u ∈ GlobalTheory.IsotOrth.congSub L n N, ∃ u' ∈ GlobalTheory.IsotOrth.congSub L n N, x = u * g * u'} (φ f)) → NG.IsoRep S₁ S₂ := by
  intro L _ _ _ n a b S₁ S₂ hS₁ hS₂ N hN φ hφ hex hT
  obtain ⟨f₀, hf₀S, hf₀fix, hf₀ne⟩ := hex
  set J := GlobalTheory.IsotOrth.congSub L n N with hJ
  let gens : Set ((GAf L n → a.W) × (GAf L n → b.W)) :=
    {w | ∃ (h : GAf L n) (f : GAf L n → a.W), f ∈ S₁ ∧ (∀ κ, NG.Cong L n N κ → NG.rt L n κ f = f) ∧
      w = (NG.rt L n h f, NG.rt L n h (φ f))}
  let W := Submodule.span ℂ gens
  have hgen : ∀ (h : GAf L n) (f : GAf L n → a.W), f ∈ S₁ → (∀ κ, NG.Cong L n N κ → NG.rt L n κ f = f) →
      (NG.rt L n h f, NG.rt L n h (φ f)) ∈ W := fun h f hf hfix => Submodule.subset_span ⟨h, f, hf, hfix, rfl⟩
  have hWS : ∀ w ∈ W, w.1 ∈ S₁ ∧ w.2 ∈ S₂ := by
    intro w hw
    have : W ≤ S₁.prod S₂ := by
      rw [Submodule.span_le]
      rintro _ ⟨h, f, hf, hfix, rfl⟩
      exact ⟨hS₁.1.stable h f hf, hS₂.1.stable h _ (hφ f hf hfix).1⟩
    exact this hw
  have hWst : ∀ h, ∀ w ∈ W, (NG.rt L n h w.1, NG.rt L n h w.2) ∈ W := by
    intro h w hw
    have : W ≤ W.comap ((NG.rt L n h).prodMap (NG.rt L n h)) := by
      rw [Submodule.span_le]
      rintro _ ⟨h', f, hf, hfix, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.prodMap_apply, rt_rt, rt_rt]
      exact hgen _ f hf hfix
    exact this hw
  have hfinE : ∀ M', 0 < M' → {c : GAf L n ⧸ GlobalTheory.IsotOrth.congSub L n (N * M') |
      ∃ x ∈ (J : Set (GAf L n)), (x : GAf L n ⧸ GlobalTheory.IsotOrth.congSub L n (N * M')) = c}.Finite := by
    intro M' hM'
    refine (finite_cosets (N * M') (Nat.mul_pos hN hM')).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, (show NG.Cong L n N x from hx).1, rfl⟩
  let P : ((GAf L n → a.W) × (GAf L n → b.W)) → Prop := fun w => ∃ M : ℕ, 0 < M ∧ ∀ M', 0 < M' → M ∣ M' →
    NG.heckeD (GlobalTheory.IsotOrth.congSub L n (N * M')) (J : Set (GAf L n)) w.2 =
      φ (NG.heckeD (GlobalTheory.IsotOrth.congSub L n (N * M')) (J : Set (GAf L n)) w.1)
  let Good : Submodule ℂ ((GAf L n → a.W) × (GAf L n → b.W)) :=
    { carrier := {w | P w}
      zero_mem' := ⟨1, one_pos, fun M' _ _ => by simp [heckeD_zero]⟩
      add_mem' := by
        rintro w w' ⟨M, hM, hw⟩ ⟨M₁, hM₁, hw'⟩
        refine ⟨M * M₁, Nat.mul_pos hM hM₁, fun M' hM' hd => ?_⟩
        have h1 := hw M' hM' (dvd_trans (dvd_mul_right M M₁) hd)
        have h2 := hw' M' hM' (dvd_trans (dvd_mul_left M₁ M) hd)
        simp only [Prod.fst_add, Prod.snd_add]
        rw [heckeD_add _ _ (hfinE M' hM'), heckeD_add _ _ (hfinE M' hM'), h1, h2, map_add]
      smul_mem' := by
        rintro c w ⟨M, hM, hw⟩
        refine ⟨M, hM, fun M' hM' hd => ?_⟩
        simp only [Prod.smul_fst, Prod.smul_snd]
        rw [heckeD_smul _ _ (hfinE M' hM'), heckeD_smul _ _ (hfinE M' hM'), hw M' hM' hd, map_smul] }
  have hWG : W ≤ Good := by
    rw [Submodule.span_le]
    rintro _ ⟨h, f, hf, hfix, rfl⟩
    obtain ⟨M, hM, hMc⟩ := GlobalTheory.T.exists_deeper_congruence_conj_into_congruence L n N h hN
    refine ⟨M, hM, fun M' hM' hd => ?_⟩
    obtain ⟨k, rfl⟩ := hd
    have hconj : ∀ κ ∈ GlobalTheory.IsotOrth.congSub L n (N * (M * k)), h⁻¹ * κ * h ∈ J := by
      intro κ hκ
      rw [← mul_assoc] at hκ
      exact hMc κ (NG.Cong.of_mul_left L n hκ)
    have hle : GlobalTheory.IsotOrth.congSub L n (N * (M * k)) ≤ J := fun κ hκ => NG.Cong.of_mul_left L n hκ
    obtain ⟨m, -, hmE⟩ := GlobalTheory.T.doubleCosetOperator_translate_deeper_level_eq_smul L n J (GlobalTheory.IsotOrth.congSub L n (N * (M * k))) h hle hconj (hfinE _ hM')
    have hfixJ : ∀ κ ∈ J, NG.rt L n κ f = f := fun κ hκ => hfix κ hκ
    have hφfixJ : ∀ κ ∈ J, NG.rt L n κ (φ f) = φ f := fun κ hκ => (hφ f hf hfix).2 κ hκ
    show NG.heckeD _ _ (NG.rt L n h (φ f)) = φ (NG.heckeD _ _ (NG.rt L n h f))
    rw [hmE _ f hfixJ, hmE _ (φ f) hφfixJ, map_smul, hT h f hf hfix]
  have hWP : ∀ w ∈ W, P w := fun w hw => hWG hw
  have hK2 : ∀ u, ((0 : GAf L n → a.W), u) ∈ W → u = 0 := by
    let K : Submodule ℂ (GAf L n → b.W) := W.comap (LinearMap.inr ℂ _ _)
    have hKsub : NG.IsSubrep b.ρ K := ⟨fun u hu => hS₂.1.le (hWS _ hu).2, fun h u hu => by
      have := hWst h _ hu
      simpa [K] using this⟩
    have hKle : K ≤ S₂ := fun u hu => (hWS _ hu).2
    rcases hS₂.2.2 K hKsub hKle with hK | hK
    · intro u hu
      have : u ∈ K := hu
      rwa [hK, Submodule.mem_bot] at this
    · exfalso
      have hmem : φ f₀ ∈ K := hK ▸ (hφ f₀ hf₀S hf₀fix).1
      obtain ⟨M, hM, hMg⟩ := hWP _ (Submodule.mem_comap.1 hmem)
      have e := hMg M hM dvd_rfl
      obtain ⟨m, hm, hmE⟩ := GlobalTheory.T.doubleCosetOperator_translate_deeper_level_eq_smul L n J (GlobalTheory.IsotOrth.congSub L n (N * M)) 1
        (fun κ hκ => NG.Cong.of_mul_left L n hκ)
        (fun κ hκ => by rw [inv_one, one_mul, mul_one]; exact NG.Cong.of_mul_left L n hκ) (hfinE M hM)
      have hφfixJ : ∀ κ ∈ J, NG.rt L n κ (φ f₀) = φ f₀ := fun κ hκ => (hφ f₀ hf₀S hf₀fix).2 κ hκ
      have e2 := hmE _ (φ f₀) hφfixJ
      rw [rt_one, heckeD_one J _ hφfixJ] at e2
      simp only [LinearMap.inr_apply, heckeD_zero, map_zero] at e
      rw [e] at e2
      apply hf₀ne
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      exact (smul_eq_zero.1 e2.symm).resolve_left hm'
  have hK1 : ∀ u, (u, (0 : GAf L n → b.W)) ∈ W → u = 0 := by
    let K : Submodule ℂ (GAf L n → a.W) := W.comap (LinearMap.inl ℂ _ _)
    have hKsub : NG.IsSubrep a.ρ K := ⟨fun u hu => hS₁.1.le (hWS _ hu).1, fun h u hu => by
      have := hWst h _ hu
      simpa [K] using this⟩
    have hKle : K ≤ S₁ := fun u hu => (hWS _ hu).1
    rcases hS₁.2.2 K hKsub hKle with hK | hK
    · intro u hu
      have : u ∈ K := hu
      rwa [hK, Submodule.mem_bot] at this
    · exfalso
      have hmem : f₀ ∈ K := hK ▸ hf₀S
      have h1 : (f₀, (0 : GAf L n → b.W)) ∈ W := hmem
      have h2 := hgen 1 f₀ hf₀S hf₀fix
      rw [rt_one, rt_one] at h2
      have h3 := W.sub_mem h2 h1
      simp only [Prod.mk_sub_mk, sub_self, sub_zero] at h3
      exact hf₀ne (hK2 _ h3)
  refine GlobalTheory.T.equivariant_iso_of_translationStable_graph L n a.ρ b.ρ S₁ S₂ W hS₁ hS₂ hWS hWst hK2 hK1 ?_
  intro hbot
  have := hgen 1 f₀ hf₀S hf₀fix
  rw [hbot, Submodule.mem_bot, rt_one, rt_one] at this
  exact hf₀ne (congrArg Prod.snd this)
end GlobalTheory.HeckeRecon
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.InertSph
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
theorem heckeFunI_rt {W : Type} [AddCommGroup W] [Module ℂ W] (U : Subgroup (GAf L n))
    {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))} {w : HeightOneSpectrum (𝓞 L)}
    (Dv : InertDatum L n v w) (h : Formalism.UG.GU Dv.σw n → ℂ) (φ : GAf L n → W) (b : GAf L n)
    (hb : TrivOutside {v}ᶜ b) :
    heckeFunI L n U Dv h (NG.rt L n b φ) = NG.rt L n b (heckeFunI L n U Dv h φ) := by
  funext g
  show heckeFunI L n U Dv h (NG.rt L n b φ) g = heckeFunI L n U Dv h φ (g * b)
  unfold heckeFunI
  refine finsum_congr fun c => ?_
  split_ifs with hc
  · show _ • φ (g * hc.choose * b) = _ • φ (g * b * hc.choose)
    rw [mul_assoc, mul_assoc, (commute_of_trivOutside v _ _ hc.choose_spec.2 hb).eq]
  · rfl
end GlobalTheory.InertSph
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.InertSph
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.InertSph
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial Formalism.UG GlobalTheory.SatInd
namespace GlobalTheory.SatIso
theorem heckeFunI_eq_sum {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
    {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))} {w : HeightOneSpectrum (𝓞 L)}
    (Dv : InertDatum L n v w) (U : Subgroup (GAf L n)) (h : GU Dv.σw n → ℂ)
    (hfin : Set.Finite {c : GAf L n ⧸ U | ∃ x : GAf L n, (x : GAf L n ⧸ U) = c ∧ TrivOutside {v} x ∧
      Dv.hval h (Dv.loc x) ≠ 0}) :
    ∃ (C : Finset (GAf L n ⧸ U)) (a : GAf L n ⧸ U → ℂ) (x : GAf L n ⧸ U → GAf L n),
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (φ : GAf L n → W),
        heckeFunI L n U Dv h φ = ∑ c ∈ C, a c • NG.rt L n (x c) φ := by
  classical
  refine ⟨hfin.toFinset,
    fun c => if hc : ∃ x : GAf L n, (x : GAf L n ⧸ U) = c ∧ TrivOutside {v} x then
      Dv.hval h (Dv.loc hc.choose) else 0,
    fun c => if hc : ∃ x : GAf L n, (x : GAf L n ⧸ U) = c ∧ TrivOutside {v} x then
      hc.choose else 1, fun W _ _ φ => ?_⟩
  funext g
  unfold heckeFunI
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset)]
  · rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : ∃ x : GAf L n, (x : GAf L n ⧸ U) = c ∧ TrivOutside {v} x
    · simp only [dif_pos hc]
      rfl
    · simp only [dif_neg hc, zero_smul]
      rfl
  · intro c hc0
    rw [Function.mem_support] at hc0
    by_cases hc : ∃ x : GAf L n, (x : GAf L n ⧸ U) = c ∧ TrivOutside {v} x
    · rw [dif_pos hc] at hc0
      rw [Set.Finite.coe_toFinset]
      refine ⟨hc.choose, hc.choose_spec.1, hc.choose_spec.2, fun h0 => hc0 ?_⟩
      rw [h0, zero_smul]
    · exact absurd (dif_neg hc) hc0
end GlobalTheory.SatIso
end
end
section
namespace GlobalTheory
namespace CosetAvg
open MulAction
theorem orbit_sum {H X M : Type*} [Group H] [Fintype H] [MulAction H X] [AddCommGroup M]
    [Module ℂ M] (y : X) [Fintype (orbit H y)] (F : X → M) :
    (Fintype.card (orbit H y) : ℂ) • ∑ h : H, F (h • y) =
      (Fintype.card H : ℂ) • ∑ z : orbit H y, F z := by
  have h1 : ∀ z : orbit H y, ∑ h : H, F (h • (z : X)) = ∑ h : H, F (h • y) := by
    rintro ⟨z, g, rfl⟩
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun h => by simp [mul_smul])
  have h2 : ∀ h : H, ∑ z : orbit H y, F (h • (z : X)) = ∑ z : orbit H y, F z := by
    intro h
    exact Fintype.sum_equiv (MulAction.toPerm h) _ _ (fun z => rfl)
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← Finset.card_univ, ← Finset.card_univ,
    ← Finset.sum_const, ← Finset.sum_const]
  calc ∑ _z : orbit H y, ∑ h : H, F (h • y) = ∑ z : orbit H y, ∑ h : H, F (h • (z : X)) :=
        Finset.sum_congr rfl (fun z _ => (h1 z).symm)
    _ = ∑ h : H, ∑ z : orbit H y, F (h • (z : X)) := Finset.sum_comm
    _ = ∑ _h : H, ∑ z : orbit H y, F z := Finset.sum_congr rfl (fun h _ => h2 h)
end CosetAvg
end GlobalTheory
end
section
namespace GlobalTheory
namespace CosetAvg
open MulAction
theorem avg_of_invariant {H X M ι : Type*} [Group H] [Fintype H] [MulAction H X]
    [AddCommGroup M] [Module ℂ M] (s : Finset ι) (y : ι → X) [∀ i, Fintype (orbit H (y i))]
    (F : ι → X → M) (hinv : ∀ h : H, ∑ i ∈ s, F i (h • y i) = ∑ i ∈ s, F i (y i)) :
    ∑ i ∈ s, F i (y i) =
      ∑ i ∈ s, ((Fintype.card (orbit H (y i)) : ℂ)⁻¹ • ∑ z : orbit H (y i), F i z) := by
  have hH : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hO : ∀ i, (Fintype.card (orbit H (y i)) : ℂ) ≠ 0 := fun i => by
    haveI : Nonempty (orbit H (y i)) := ⟨⟨y i, mem_orbit_self _⟩⟩
    exact_mod_cast Fintype.card_ne_zero
  have key : ∀ i, ∑ h : H, F i (h • y i) = (Fintype.card H : ℂ) •
      ((Fintype.card (orbit H (y i)) : ℂ)⁻¹ • ∑ z : orbit H (y i), F i z) := by
    intro i
    rw [smul_comm (Fintype.card H : ℂ), ← orbit_sum, smul_smul, inv_mul_cancel₀ (hO i), one_smul]
  apply smul_right_injective M hH
  simp only
  calc (Fintype.card H : ℂ) • ∑ i ∈ s, F i (y i) = ∑ _h : H, ∑ i ∈ s, F i (y i) := by
        rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    _ = ∑ h : H, ∑ i ∈ s, F i (h • y i) := Finset.sum_congr rfl (fun h _ => (hinv h).symm)
    _ = ∑ i ∈ s, ∑ h : H, F i (h • y i) := Finset.sum_comm
    _ = _ := by rw [Finset.smul_sum]; exact Finset.sum_congr rfl (fun i _ => key i)
end CosetAvg
end GlobalTheory
end
section
namespace GlobalTheory
namespace CosetAvg
open MulAction
theorem sum_translates_eq_avg : ∀ {G M : Type} [Group G] [AddCommGroup M] [Module ℂ M] (ρ : G →* Module.End ℂ M) (K : Subgroup G) {ι : Type} (s : Finset ι) (a : ι → G) (R : ι → Finset G) (w : ι → M), (∀ i ∈ s, (∀ γ ∈ R i, ∃ k₁ ∈ K, ∃ k₂ ∈ K, γ = k₁ * a i * k₂) ∧ ∀ x : G, (∃ k₁ ∈ K, ∃ k₂ ∈ K, x = k₁ * a i * k₂) → ∃! γ, γ ∈ R i ∧ γ⁻¹ * x ∈ K) → (∀ i ∈ s, ∀ k ∈ K, ρ k (w i) = w i) → (∀ k ∈ K, ρ k (∑ i ∈ s, ρ (a i) (w i)) = ∑ i ∈ s, ρ (a i) (w i)) → ∑ i ∈ s, ρ (a i) (w i) = ∑ i ∈ s, ((R i).card : ℂ)⁻¹ • ∑ γ ∈ R i, ρ γ (w i) := by
  intro G M _ _ _ ρ K ι s a R w hR hw hm
  classical
  have hsm : ∀ (k : K) (g : G), k • ((g : G) : G ⧸ K) = ((k * g : G) : G ⧸ K) := fun k g => rfl
  let Y : SubMulAction K (G ⧸ K) :=
    { carrier := {q | ∃ i ∈ s, ∃ k : K, q = k • ((a i : G) : G ⧸ K)}
      smul_mem' := by
        rintro c q ⟨i, hi, k, rfl⟩
        exact ⟨i, hi, c * k, (mul_smul c k _).symm⟩ }
  have hYsub : (Y : Set (G ⧸ K)) ⊆
      ((s.biUnion fun i => (R i).image (QuotientGroup.mk : G → G ⧸ K) : Finset (G ⧸ K)) :
        Set (G ⧸ K)) := by
    rintro q ⟨i, hi, k, rfl⟩
    obtain ⟨γ, ⟨hγ, hγk⟩, -⟩ := (hR i hi).2 (k * a i) ⟨k, k.2, 1, K.one_mem, by simp⟩
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨γ, hγ, ?_⟩⟩)
    rw [hsm, QuotientGroup.eq]
    exact hγk
  haveI : Finite Y := (Set.Finite.subset (Finset.finite_toSet _) hYsub).to_subtype
  letI : Fintype Y := Fintype.ofFinite Y
  let φ := MulAction.toPermHom K Y
  let H := φ.range
  letI : Fintype H := Fintype.ofFinite H
  have hy : ∀ i ∈ s, ((a i : G) : G ⧸ K) ∈ Y := fun i hi => ⟨i, hi, 1, by simp⟩
  let y : s → Y := fun i => ⟨((a i : G) : G ⧸ K), hy i i.2⟩
  letI : ∀ i, Fintype (orbit H (y i)) := fun i => Fintype.ofFinite _
  let F : s → Y → M := fun i q => ρ (q : G ⧸ K).out (w i)
  have hF : ∀ (i : s) (q : Y) (g : G), (q : G ⧸ K) = (g : G ⧸ K) → F i q = ρ g (w i) := by
    intro i q g hq
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g
    simp only [F, hq, hk, map_mul, Module.End.mul_apply, hw i i.2 k k.2]
  have hval : ∀ (k : K) (i : s),
      ((((⟨φ k, k, rfl⟩ : H) • y i : Y)) : G ⧸ K) = ((k * a i : G) : G ⧸ K) := fun k i => rfl
  have hinv : ∀ h : H, ∑ i ∈ Finset.univ, F i (h • y i) = ∑ i ∈ Finset.univ, F i (y i) := by
    rintro ⟨_, k, rfl⟩
    rw [Finset.sum_congr rfl (fun i _ => hF i _ _ (hval k i)),
      Finset.sum_congr rfl (fun i _ => hF i (y i) (a i) rfl)]
    simp only [map_mul, Module.End.mul_apply]
    rw [← map_sum, Finset.sum_coe_sort s (fun i => ρ (a i) (w i)), hm k k.2]
  have hmain := avg_of_invariant (H := H) Finset.univ y F hinv

  have horb : ∀ i : s, ∃ e : (R i) ≃ orbit H (y i),
      ∀ γ : R i, ((e γ : Y) : G ⧸ K) = ((γ : G) : G ⧸ K) := by
    intro i
    have hmemY : ∀ γ ∈ R i, ((γ : G) : G ⧸ K) ∈ Y := by
      intro γ hγ
      obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := (hR i i.2).1 γ hγ
      exact ⟨i, i.2, ⟨k₁, hk₁⟩, by rw [hsm, QuotientGroup.mk_mul_of_mem _ hk₂]⟩
    have hmemO : ∀ (γ : G) (hγ : γ ∈ R i), (⟨(γ : G ⧸ K), hmemY γ hγ⟩ : Y) ∈ orbit H (y i) := by
      intro γ hγ
      obtain ⟨k₁, hk₁, k₂, hk₂, hγe⟩ := (hR i i.2).1 γ hγ
      refine ⟨⟨φ ⟨k₁, hk₁⟩, ⟨k₁, hk₁⟩, rfl⟩, Subtype.ext ?_⟩
      exact (hval _ _).trans ((QuotientGroup.mk_mul_of_mem _ hk₂).symm.trans (congrArg _ hγe.symm))
    let f : R i → orbit H (y i) := fun γ => ⟨⟨(γ : G ⧸ K), hmemY γ γ.2⟩, hmemO γ γ.2⟩
    have hbij : Function.Bijective f := by
      constructor
      · rintro ⟨γ, hγ⟩ ⟨γ', hγ'⟩ he
        have he' : ((γ : G) : G ⧸ K) = ((γ' : G) : G ⧸ K) :=
          congrArg (fun z : orbit H (y i) => ((z : Y) : G ⧸ K)) he
        rw [QuotientGroup.eq] at he'
        have hu := (hR i i.2).2 γ' ((hR i i.2).1 γ' hγ')
        exact Subtype.ext (hu.unique ⟨hγ, he'⟩ ⟨hγ', by simp⟩)
      · rintro ⟨z, ⟨⟨_, k, rfl⟩, hz⟩⟩
        obtain ⟨γ, ⟨hγ, hγk⟩, -⟩ := (hR i i.2).2 (k * a i) ⟨k, k.2, 1, K.one_mem, by simp⟩
        refine ⟨⟨γ, hγ⟩, Subtype.ext (Subtype.ext ?_)⟩
        exact (QuotientGroup.eq.mpr hγk).trans ((hval k i).symm.trans (congrArg Subtype.val hz))
    exact ⟨Equiv.ofBijective f hbij, fun γ => rfl⟩
  rw [← Finset.sum_coe_sort s, ← Finset.sum_coe_sort s, Finset.sum_congr rfl
    (fun i _ => (hF i (y i) (a i) rfl).symm), hmain]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  obtain ⟨e, he⟩ := horb i
  rw [← Fintype.card_congr e, Fintype.card_coe]
  congr 1
  rw [← Finset.sum_coe_sort (R i)]
  exact (Fintype.sum_equiv e _ _ (fun γ => (hF i _ _ (he γ)).symm)).symm
end CosetAvg
end GlobalTheory
end
section
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.sum_translates_eq_doubleCoset_average : ∀ {G M : Type} [Group G] [AddCommGroup M] [Module ℂ M] (ρ : G →* Module.End ℂ M) (K : Subgroup G) {ι : Type} (s : Finset ι) (a : ι → G) (R : ι → Finset G) (w : ι → M), (∀ i ∈ s, (∀ γ ∈ R i, ∃ k₁ ∈ K, ∃ k₂ ∈ K, γ = k₁ * a i * k₂) ∧ ∀ x : G, (∃ k₁ ∈ K, ∃ k₂ ∈ K, x = k₁ * a i * k₂) → ∃! γ, γ ∈ R i ∧ γ⁻¹ * x ∈ K) → (∀ i ∈ s, ∀ k ∈ K, ρ k (w i) = w i) → (∀ k ∈ K, ρ k (∑ i ∈ s, ρ (a i) (w i)) = ∑ i ∈ s, ρ (a i) (w i)) → ∑ i ∈ s, ρ (a i) (w i) = ∑ i ∈ s, ((R i).card : ℂ)⁻¹ • ∑ γ ∈ R i, ρ γ (w i) := by
  first | exact @GlobalTheory.CosetAvg.sum_translates_eq_avg | exact GlobalTheory.CosetAvg.sum_translates_eq_avg | (intros; apply GlobalTheory.CosetAvg.sum_translates_eq_avg <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram SphOp hyp)
open GlobalTheory.StdFrame (StdPsi)
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
noncomputable section
namespace GlobalTheory.SphScalar
open GlobalTheory.SphLabelOps
section Abstract
variable {G M : Type} [Group G] [AddCommGroup M] [Module ℂ M]
theorem avg (ρ : G →* Module.End ℂ M) (K : Subgroup G) {ι : Type} (s : Finset ι) (a : ι → G) (R : ι → Finset G)
    (w : ι → M)
    (hR : ∀ i ∈ s, (∀ γ ∈ R i, ∃ k₁ ∈ K, ∃ k₂ ∈ K, γ = k₁ * a i * k₂) ∧
      ∀ x : G, (∃ k₁ ∈ K, ∃ k₂ ∈ K, x = k₁ * a i * k₂) → ∃! γ, γ ∈ R i ∧ γ⁻¹ * x ∈ K)
    (hw : ∀ i ∈ s, ∀ k ∈ K, ρ k (w i) = w i)
    (hm : ∀ k ∈ K, ρ k (∑ i ∈ s, ρ (a i) (w i)) = ∑ i ∈ s, ρ (a i) (w i)) :
    ∑ i ∈ s, ρ (a i) (w i) = ∑ i ∈ s, ((R i).card : ℂ)⁻¹ • ∑ γ ∈ R i, ρ γ (w i) :=
  GlobalTheory.T.sum_translates_eq_doubleCoset_average ρ K s a R w hR hw hm
end Abstract
end GlobalTheory.SphScalar
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram SphOp hyp)
open GlobalTheory.StdFrame (StdPsi)
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
noncomputable section
namespace GlobalTheory.SphScalar
open GlobalTheory.SphLabelOps
section Abstract
variable {G M : Type} [Group G] [AddCommGroup M] [Module ℂ M]
theorem fixS_simple (ρ : G →* Module.End ℂ M) (S : Submodule ℂ M) (hS : ∀ g, ∀ x ∈ S, ρ g x ∈ S)
    (hirr : ∀ S' : Submodule ℂ M, S' ≤ S → (∀ g, ∀ x ∈ S', ρ g x ∈ S') → S' = ⊥ ∨ S' = S)
    (K : Subgroup G) (Loc Away : Set G) (hdec : ∀ g, ∃ a ∈ Loc, ∃ b ∈ Away, g = a * b)
    (R : G → Finset G) (hR : ∀ a ∈ Loc, Reps K a (R a))
    (W : Submodule ℂ M) (hW : W ≤ fixS ρ S K) (hW0 : W ≠ ⊥)
    (hWR : ∀ a ∈ Loc, ∀ x ∈ W, ∑ γ ∈ R a, ρ γ x ∈ W)
    (hWb : ∀ b ∈ Away, ∀ x ∈ W, ρ b x ∈ W) : W = fixS ρ S K := by
  obtain ⟨w0, hw0W, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  refine le_antisymm hW fun m hm => ?_
  set O : Submodule ℂ M := Submodule.span ℂ (Set.range fun g => ρ g w0) with hOdef
  have hOS : O ≤ S := Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact hS g w0 (hW hw0W).1)
  have hOst : ∀ g, ∀ x ∈ O, ρ g x ∈ O := by
    intro g x hx
    have : O.map (ρ g) ≤ O := by
      rw [hOdef, Submodule.map_span_le]
      rintro _ ⟨h, rfl⟩
      exact Submodule.subset_span ⟨g * h, by show ρ (g * h) w0 = ρ g (ρ h w0); rw [map_mul, Module.End.mul_apply]⟩
    exact this (Submodule.mem_map_of_mem hx)
  have hO : O = S := by
    rcases hirr O hOS hOst with h | h
    · exfalso
      apply hw0
      have : w0 ∈ O := Submodule.subset_span ⟨1, by show ρ 1 w0 = w0; rw [map_one, Module.End.one_apply]⟩
      rw [h] at this
      exact (Submodule.mem_bot ℂ).1 this
    · exact h
  have hmO : m ∈ O := hO ▸ hm.1
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmO
  choose! aa haa bb hbb hab using hdec
  have key : m = ∑ g ∈ c.support, ρ (aa g) (c g • ρ (bb g) w0) := by
    rw [← hc, Finsupp.sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, ← Module.End.mul_apply, ← map_mul, ← hab g]
  have hwW : ∀ g, c g • ρ (bb g) w0 ∈ W := fun g => W.smul_mem _ (hWb _ (hbb g) _ hw0W)
  have hwK : ∀ g ∈ c.support, ∀ k ∈ K, ρ k (c g • ρ (bb g) w0) = c g • ρ (bb g) w0 := fun g _ k hk =>
    (hW (hwW g)).2 k hk
  have hmK : ∀ k ∈ K, ρ k (∑ g ∈ c.support, ρ (aa g) (c g • ρ (bb g) w0)) =
      ∑ g ∈ c.support, ρ (aa g) (c g • ρ (bb g) w0) := by
    rw [← key]; exact hm.2
  have e := avg ρ K c.support aa (fun g => R (aa g)) (fun g => c g • ρ (bb g) w0) (fun g _ => hR _ (haa g)) hwK hmK
  rw [key, e]
  exact W.sum_mem fun g _ => W.smul_mem _ (hWR _ (haa g) _ (hwW g))
end Abstract
end GlobalTheory.SphScalar
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.InertSph
theorem satU_of_fixed : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : NG.AlgWt L n) (S : Submodule ℂ (GAf L n → a.W)) (hS : NG.IsIrrRep a.ρ S) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))) (w : HeightOneSpectrum (𝓞 L)) (Dv : InertDatum L n v w) (α : Fin (n / 2) → ℂ), NG.OverPl w v → NG.SatAt { a with S := S, irrS := hS } Dv α → ∀ U : Subgroup (GAf L n), (∀ κ, TrivOutside {v} κ → (κ ∈ U ↔ κ ∈ Umax L n)) → ∀ f ∈ S, (∀ κ ∈ U, NG.rt L n κ f = f) → ∀ h ∈ Formalism.UG.Hecke ℂ (Formalism.UG.KU Dv.σw n), heckeFunI L n U Dv h f = Formalism.UG.SatU Dv.ϖ (Formalism.UG.qV (maximalRealSubfield L) v) h α • f := by
  intro L _ _ _ n a S hS v w Dv α _ hsat U hU f hfS hfU h hh
  obtain ⟨f₀, hf₀S, hf₀0, U', hf₀U', hU', hH⟩ := hsat
  have hf₀S' : f₀ ∈ S := hf₀S
  have hK : ∀ κ : GAf L n, κ ∈ Umax L n → TrivOutside {v} κ → ∃ hκ : Dv.loc κ ∈ Formalism.UG.GU Dv.σw n,
      (⟨Dv.loc κ, hκ⟩ : Formalism.UG.GU Dv.σw n) ∈ Formalism.UG.KU Dv.σw n :=
    fun κ hκ _ => ⟨GlobalTheory.T.inertDatum_local_mem_unitaryGroup_antidiagonal L n v w Dv κ, GlobalTheory.T.inertDatum_local_stdLatticeStabilizer_mem_maxCompact L n v w Dv κ hκ _⟩
  have hUmax : ∀ κ : GAf L n, TrivOutside {v} κ → (κ ∈ Umax L n ↔ κ ∈ Umax L n) := fun _ _ => Iff.rfl
  let ρ : GAf L n →* Module.End ℂ (GAf L n → a.W) :=
    { toFun := fun g => NG.rt L n g
      map_one' := LinearMap.ext fun φ => funext fun x => by
        show φ (x * 1) = φ x
        rw [mul_one]
      map_mul' := fun g g' => LinearMap.ext fun φ => funext fun x => by
        show φ (x * (g * g')) = φ (x * g * g')
        rw [mul_assoc] }
  have hρ : ∀ g φ, ρ g φ = NG.rt L n g φ := fun _ _ => rfl
  have hf₀K : ∀ κ ∈ Umax L n, TrivOutside {v} κ → NG.rt L n κ f₀ = f₀ :=
    fun κ hκ ht => hf₀U' κ ((hU' κ ht).2 hκ)
  have hfK : ∀ κ ∈ Umax L n, TrivOutside {v} κ → NG.rt L n κ f = f :=
    fun κ hκ ht => hfU κ ((hU κ ht).2 hκ)
  have hrtc : ∀ (φ : GAf L n → a.W) (x b : GAf L n), TrivOutside {v} x → TrivOutside {v}ᶜ b →
      NG.rt L n x (NG.rt L n b φ) = NG.rt L n b (NG.rt L n x φ) := by
    intro φ x b hx hb
    funext y
    show φ (y * x * b) = φ (y * b * x)
    rw [mul_assoc, mul_assoc, (GlobalTheory.InertSph.commute_of_trivOutside v x b hx hb).eq]
  have hrtm : ∀ (φ : GAf L n → a.W) (x b : GAf L n),
      NG.rt L n x (NG.rt L n b φ) = NG.rt L n (x * b) φ := by
    intro φ x b
    funext y
    show φ (y * x * b) = φ (y * (x * b))
    rw [mul_assoc]

  have hloc := fun x (hx : TrivOutside {v} x) => GlobalTheory.T.inertDoubleCosetOperator_eq_inertHeckeOperator L n v w Dv (GlobalTheory.T.inertDatum_local_mem_unitaryGroup_antidiagonal L n v w Dv) (GlobalTheory.T.inertDatum_local_stdLatticeStabilizer_mem_maxCompact L n v w Dv)
    (GlobalTheory.T.exists_trivOutside_inertDatum_local_eq L n v w Dv) (GlobalTheory.T.inertDatum_local_injective_on_trivOutside L n v w Dv) x hx
  choose! R ha hR hha hA using hloc
  have hχ : ∀ x, TrivOutside {v} x → ∑ γ ∈ R x, NG.rt L n γ f₀ =
      Formalism.UG.SatU Dv.ϖ (Formalism.UG.qV (maximalRealSubfield L) v) (ha x) α • f₀ := by
    intro x hx
    rw [hA x hx a.W f₀ hf₀K, GlobalTheory.T.inertHeckeOperator_level_independent L n v w Dv hK (Umax L n) U' hUmax hU' a.W (ha x) (hha x hx).1 f₀ hf₀K]
    exact hH _ (hha x hx)

  let W' : Submodule ℂ (GAf L n → a.W) :=
    Submodule.span ℂ (Set.range fun b : {b : GAf L n // TrivOutside {v}ᶜ b} => NG.rt L n (b : GAf L n) f₀)
  have hgen : ∀ b : GAf L n, TrivOutside {v}ᶜ b → NG.rt L n b f₀ ∈ W' :=
    fun b hb => Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩
  have hW : W' ≤ GlobalTheory.SphScalar.fixS ρ S (GlobalTheory.InertSph.Kv L n v) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨b, hb⟩, rfl⟩
    refine ⟨hS.1.stable b f₀ hf₀S', fun k hk => ?_⟩
    rw [hρ, hrtc f₀ k b hk.2 hb, hf₀K k hk.1 hk.2]
  have hf₀W : f₀ ∈ W' := by
    have := hgen 1 (GlobalTheory.InertSph.trivOutside_one _)
    have e : NG.rt L n (1 : GAf L n) f₀ = f₀ := funext fun y => by
      show f₀ (y * 1) = f₀ y
      rw [mul_one]
    rwa [e] at this
  have hW0 : W' ≠ ⊥ := by
    intro h0
    apply hf₀0
    have := hf₀W
    rw [h0] at this
    exact (Submodule.mem_bot ℂ).1 this
  have hWb : ∀ b ∈ {b : GAf L n | TrivOutside {v}ᶜ b}, ∀ x ∈ W', ρ b x ∈ W' := by
    intro b hb x hx
    have hle : W' ≤ W'.comap (ρ b) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨b', hb'⟩, rfl⟩
      show ρ b (NG.rt L n b' f₀) ∈ W'
      rw [hρ, hrtm]
      exact hgen _ (GlobalTheory.SatInd.CosetFin.trivOutside_mul hb hb')
    exact hle hx
  have hWR : ∀ x ∈ {x : GAf L n | TrivOutside {v} x}, ∀ y ∈ W', ∑ γ ∈ R x, ρ γ y ∈ W' := by
    intro x hx y hy
    have hγ : ∀ γ ∈ R x, TrivOutside {v} γ := by
      intro γ hγ
      obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := (hR x hx).1 γ hγ
      exact GlobalTheory.SatInd.CosetFin.trivOutside_mul (GlobalTheory.SatInd.CosetFin.trivOutside_mul hk₁.2 hx) hk₂.2
    have hle : W' ≤ W'.comap (∑ γ ∈ R x, ρ γ) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨b, hb⟩, rfl⟩
      show (∑ γ ∈ R x, ρ γ) (NG.rt L n b f₀) ∈ W'
      rw [LinearMap.sum_apply]
      have e : ∑ γ ∈ R x, ρ γ (NG.rt L n b f₀) = NG.rt L n b (∑ γ ∈ R x, NG.rt L n γ f₀) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun γ hγ' => hrtc f₀ γ b (hγ γ hγ') hb
      rw [e, hχ x hx, map_smul]
      exact W'.smul_mem _ (hgen b hb)
    have := hle hy
    rwa [Submodule.mem_comap, LinearMap.sum_apply] at this
  have hdec : ∀ g : GAf L n, ∃ x ∈ {x : GAf L n | TrivOutside {v} x}, ∃ b ∈ {b : GAf L n | TrivOutside {v}ᶜ b},
      g = x * b := by
    intro g
    obtain ⟨x, b, hx, hb, e⟩ := GlobalTheory.T.finiteAdelicUnitary_eq_mul_trivOutside_place_and_at_place L n v g
    exact ⟨x, hx, b, hb, e⟩
  have hirr : ∀ S' : Submodule ℂ (GAf L n → a.W), S' ≤ S → (∀ g, ∀ x ∈ S', ρ g x ∈ S') → S' = ⊥ ∨ S' = S :=
    fun S' hle hst => hS.2.2 S' ⟨hle.trans hS.1.le, fun g x hx => hst g x hx⟩ hle
  have heq := GlobalTheory.SphScalar.fixS_simple ρ S (fun g x hx => hS.1.stable g x hx) hirr (GlobalTheory.InertSph.Kv L n v)
    {x : GAf L n | TrivOutside {v} x} {b : GAf L n | TrivOutside {v}ᶜ b} hdec R (fun x hx => hR x hx)
    W' hW hW0 hWR hWb
  have hfW : f ∈ W' := by
    rw [heq]
    exact ⟨hfS, fun k hk => hfK k hk.1 hk.2⟩

  obtain ⟨C, cf, xs, hC⟩ := GlobalTheory.SatIso.heckeFunI_eq_sum Dv U h
    (GlobalTheory.SatInd.CosetFin.finite_inert_support L n v w Dv
      (GlobalTheory.SatInd.DCoset.finite_dcoset Dv.ϖ Dv.σw _ n Dv.unram)
      (GlobalTheory.InertUmax.mem_Umax_of_trivOutside_of_loc_integral L n v w Dv) U hU h hh)
  set c := Formalism.UG.SatU Dv.ϖ (Formalism.UG.qV (maximalRealSubfield L) v) h α with hc
  let T : Module.End ℂ (GAf L n → a.W) := ∑ d ∈ C, cf d • NG.rt L n (xs d)
  have hT : ∀ φ, heckeFunI L n U Dv h φ = T φ := by
    intro φ
    rw [hC a.W φ, LinearMap.sum_apply]
    rfl
  let E : Module.End ℂ (GAf L n → a.W) := T - c • (1 : Module.End ℂ (GAf L n → a.W))
  have hE : ∀ φ, E φ = T φ - c • φ := fun φ => rfl
  have hker : W' ≤ LinearMap.ker E := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨b, hb⟩, rfl⟩
    show E (NG.rt L n b f₀) = 0
    rw [hE, ← hT,
      GlobalTheory.InertSph.heckeFunI_rt U Dv h f₀ b hb,
      GlobalTheory.T.inertHeckeOperator_level_independent L n v w Dv hK U U' hU hU' a.W h hh.1 f₀ hf₀K, hH h hh, map_smul, sub_self]
  have := hker hfW
  rw [LinearMap.mem_ker, hE, sub_eq_zero] at this
  rw [hT]
  exact this
end GlobalTheory.InertSph
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.GlobDet
theorem main : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : NG.AlgWt L n) (S₁ S₂ : Submodule ℂ (GAf L n → a.W)) (h₁ : NG.IsIrrRep a.ρ S₁) (h₂ : NG.IsIrrRep a.ρ S₂), (∀ s : SplitPlace L, ∃ σ₁ σ₂ : GlobalTheory.SmGL.IrrRep (GL (Fin n) (s.w.adicCompletion L)), IsLocS S₁ s σ₁ ∧ IsLocS S₂ s σ₂ ∧ Nonempty (σ₁.ρ.Equiv σ₂.ρ)) → (∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield L)), (∀ s : SplitPlace L, s.v ≠ v) → ∃ (w : HeightOneSpectrum (𝓞 L)) (Dv : InertDatum L n v w) (α : Fin (n / 2) → ℂ), NG.OverPl w v ∧ NG.SatAt { a with S := S₁, irrS := h₁ } Dv α ∧ NG.SatAt { a with S := S₂, irrS := h₂ } Dv α) → NG.IsoRep S₁ S₂ := by
  intro L _ _ _ n a S₁ S₂ h₁ h₂ hsplit hinert
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₁.2.1
  obtain ⟨N, hN, hNf⟩ := (h₁.1.le hf).2
  have hfix : ∀ κ, NG.Cong L n N κ → NG.rt L n κ f = f := fun κ hκ => funext fun g => hNf κ hκ g
  obtain ⟨φ, hφ1, hφ2, hφ3⟩ := GlobalTheory.T.algebraicModularForms_heckeModules_iso_all_places L n a S₁ S₂ h₁ h₂ hsplit (fun v hv => by
    obtain ⟨w, Dv, α, hw, hs1, hs2⟩ := hinert v hv
    have k1 : ∃ f ∈ S₁, f ≠ 0 ∧ ∀ κ ∈ Umax L n, TrivOutside {v} κ → NG.rt L n κ f = f := by
      obtain ⟨f, hf, hf0, U, hfU, hU, -⟩ := hs1
      exact ⟨f, hf, hf0, fun κ hκ ht => hfU κ ((hU κ ht).2 hκ)⟩
    have k2 : ∃ f ∈ S₂, f ≠ 0 ∧ ∀ κ ∈ Umax L n, TrivOutside {v} κ → NG.rt L n κ f = f := by
      obtain ⟨f, hf, hf0, U, hfU, hU, -⟩ := hs2
      exact ⟨f, hf, hf0, fun κ hκ ht => hfU κ ((hU κ ht).2 hκ)⟩
    exact ⟨w, Dv, α, hw, k1, k2, fun U hU h hh =>
      ⟨fun f hf hfU => GlobalTheory.InertSph.satU_of_fixed L n a S₁ h₁ v w Dv α hw hs1 U hU f hf hfU h hh,
       fun f hf hfU => GlobalTheory.InertSph.satU_of_fixed L n a S₂ h₂ v w Dv α hw hs2 U hU f hf hfU h hh⟩⟩) N hN ⟨f, hf, hfix, hf0⟩
  exact GlobalTheory.HeckeRecon.recon L n a a S₁ S₂ h₁ h₂ N hN φ hφ1 hφ2 hφ3
end GlobalTheory.GlobDet
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : NG.AlgWt L n) (S₁ S₂ : Submodule ℂ (GAf L n → a.W)) (h₁ : NG.IsIrrRep a.ρ S₁) (h₂ : NG.IsIrrRep a.ρ S₂), (∀ s : SplitPlace L, ∃ σ₁ σ₂ : GlobalTheory.SmGL.IrrRep (GL (Fin n) (s.w.adicCompletion L)), IsLocS S₁ s σ₁ ∧ IsLocS S₂ s σ₂ ∧ Nonempty (σ₁.ρ.Equiv σ₂.ρ)) → (∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield L)), (∀ s : SplitPlace L, s.v ≠ v) → ∃ (w : HeightOneSpectrum (𝓞 L)) (Dv : InertDatum L n v w) (α : Fin (n / 2) → ℂ), NG.OverPl w v ∧ NG.SatAt { a with S := S₁, irrS := h₁ } Dv α ∧ NG.SatAt { a with S := S₂, irrS := h₂ } Dv α) → NG.IsoRep S₁ S₂ := by
  first | exact @GlobalTheory.GlobDet.main | exact GlobalTheory.GlobDet.main | (intros; apply GlobalTheory.GlobDet.main <;> assumption)
