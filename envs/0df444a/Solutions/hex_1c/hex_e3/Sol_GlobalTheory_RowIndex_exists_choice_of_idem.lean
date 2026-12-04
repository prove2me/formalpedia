-- Prove2me | solution 1 for GlobalTheory.RowIndex.exists_choice_of_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:58:53.165341+00:00
-- url     : https://prove2.me/submissions/44260b16-5fcf-47c7-865e-897e20b7f186

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_03.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntAfApproxInterUnitConj
import Definitions.hex_f8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSelfDualHermitian
import Definitions.hex_16.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtIdMulSupNatCastConj
import Definitions.hex_20.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsProdLeOfIsRadical
import Definitions.hex_2a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrime
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPrimeIdempotentIntegralAdeles
import Definitions.hex_e8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulVecMemConjSmulOfAdjoint
import Definitions.hex_85.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsChoiceOfIdem
import Theorems.hex_12.hex_cd.Thm_GlobalTheory_RowIndex_sigI_sigI
import Theorems.hex_9f.hex_f7.Thm_GlobalTheory_Mem_RowsBundle_exists_conj_involution
import Theorems.hex_be.hex_1e.Thm_GlobalTheory_Mem_RowsBundle_meets_iff_card
import Theorems.hex_31.hex_ea.Thm_GlobalTheory_RowLev_Inhab_exists_reduction
import Theorems.hex_a2.hex_50.Thm_GlobalTheory_RowLev_Inhab_ker_eq_extId
import Theorems.hex_00.hex_93.Thm_GlobalTheory_RowLev_Red_map_one
import Theorems.hex_15.hex_8a.Thm_GlobalTheory_RowLev_extId_mul_sup_natCast_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S GlobalTheory.RowLev GlobalTheory.RowLev.Inhab NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.RowIndex
variable {I : AutInst}
namespace GlobalTheory.RowIndex
theorem _root_.solution (g : Fin 2 → ℕ) (hg : ∀ k, (g k).Prime) (hne : g 0 ≠ g 1)
    (hrad : ∀ k, (Ideal.span {((g k : ℕ) : 𝓞 I.E)}).IsRadical)
    (hsp : ∀ k (v : HeightOneSpectrum (𝓞 I.E)), ((g k : ℕ) : 𝓞 I.E) ∈ v.asIdeal → Ideal.absNorm v.asIdeal = g k)
    {f : ℕ} (hf : 0 < f)
    (hcard : ∀ k, {v : HeightOneSpectrum (𝓞 I.E) | ((g k : ℕ) : 𝓞 I.E) ∈ v.asIdeal}.ncard = 2 * f)
    (ε : IntAf I.F I.E) (h1 : ε * ε = ε) (h2 : ε * sigI I ε = 0)
    (h3 : ∀ k (v : HeightOneSpectrum (𝓞 I.E)), ((g k : ℕ) : 𝓞 I.E) ∈ v.asIdeal → 1 - ε - sigI I ε ∈ extId I v.asIdeal) :
    ∃ w : ∀ _ : Fin 2, Fin f → HeightOneSpectrum (𝓞 I.E), IsChoice I g (fun _ => Fin f) w ∧
      ∀ k v, 1 - ε ∈ extId I (w k v).asIdeal := by
  obtain ⟨cj, hc, hconj, hmem⟩ := GlobalTheory.Mem.RowsBundle.exists_conj_involution I
  have hsig := (extId_mul_sup_natCast_conj I).2.2.2.2.2.2
  have hsig' : ∀ u z, z ∈ extId I u.asIdeal → sigI I z ∈ extId I (cj u).asIdeal := fun u z hz => by
    obtain ⟨z', h, e⟩ := hsig u (cj u) ((hconj _ _).2 rfl) z hz
    rwa [show sigI I z = z' from Subtype.ext e.symm]
  have hpr : ∀ k (v : HeightOneSpectrum (𝓞 I.E)), ((g k : ℕ) : 𝓞 I.E) ∈ v.asIdeal → (extId I v.asIdeal).IsPrime := by
    intro k v hv
    haveI : Fact (g k).Prime := ⟨hg k⟩
    obtain ⟨r, hr⟩ := exists_reduction (F := I.F) (g k) (hg k) v (hsp k v hv)
    rw [← ker_eq_extId (hg k).ne_zero r hr]
    exact RingHom.ker_isPrime r
  let Pl : Fin 2 → Type := fun k =>
    {v : HeightOneSpectrum (𝓞 I.E) // ((g k : ℕ) : 𝓞 I.E) ∈ v.asIdeal ∧ 1 - ε ∈ extId I v.asIdeal}
  have hn : ∀ k (v v' : Pl k), v'.1 ≠ cj v.1 := fun k v v' e => by
    have a1 := hsig' _ _ v.2.2
    rw [← e, map_sub, map_one] at a1
    have a2 := Ideal.add_mem _ v'.2.2 (Ideal.mul_mem_left _ ε a1)
    rw [mul_sub, h2, mul_one, sub_zero, sub_add_cancel] at a2
    exact (hpr k _ v'.2.1).ne_top ((Ideal.eq_top_iff_one _).2 a2)
  have hcov : ∀ k (u : HeightOneSpectrum (𝓞 I.E)), ((g k : ℕ) : 𝓞 I.E) ∈ u.asIdeal →
      ∃ v : Pl k, u = v.1 ∨ u = cj v.1 := fun k u hu => by
    have h0 : ε * (1 - ε) ∈ extId I u.asIdeal := by rw [mul_sub, h1, mul_one, sub_self]; exact zero_mem _
    rcases (hpr k u hu).mem_or_mem h0 with h | h
    · refine ⟨⟨cj u, hmem _ _ hu, ?_⟩, Or.inr (hc u).symm⟩
      have a1 := hsig' _ _ (Ideal.add_mem _ (h3 k u hu) h)
      rwa [show 1 - ε - sigI I ε + ε = 1 - sigI I ε by ring, map_sub, map_one, sigI_sigI] at a1
    · exact ⟨⟨u, hu, h⟩, Or.inl rfl⟩
  have hP : ∀ k, Nat.card (Pl k) = f := fun k =>
    (GlobalTheory.Mem.RowsBundle.meets_iff_card cj hc _ (hmem (g k)) hf (hcard k) (fun v : Pl k => v.1) (fun v => v.2.1)
      Subtype.val_injective (hn k)).1 (hcov k)
  have e : ∀ k, Fin f ≃ Pl k := fun k =>
    haveI : Finite (Pl k) := Nat.finite_of_card_ne_zero (by rw [hP]; omega)
    (Finite.equivFinOfCardEq (hP k)).symm
  refine ⟨fun k v => (e k v).1, ⟨hg, hne, hrad, fun k v => ⟨(e k v).2.1, hsp k _ (e k v).2.1⟩,
    fun k => Subtype.val_injective.comp (e k).injective, fun k v v' h => hn k _ _ ((hconj _ _).1 h),
    fun k u hu => ?_⟩, fun k v => (e k v).2.2⟩
  obtain ⟨v, hv⟩ := hcov k u hu
  obtain ⟨v, rfl⟩ := (e k).surjective v
  exact ⟨v, hv.imp id (hconj _ _).2⟩
end GlobalTheory.RowIndex
