-- Prove2me | solution 1 for PositivityTheory.Xgn.lattice_section_algebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:47:38.882763+00:00
-- url     : https://prove2.me/submissions/735b2a7d-fcbc-44f1-a6cf-33ecf928a70c

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_ab.hex_73.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LatticeSectionAlgebra
import Theorems.hex_4c.hex_8f.Thm_PositivityTheory_Xgn_LatticeSectionAlgebra_denom
import Theorems.hex_a2.hex_06.Thm_PositivityTheory_Xgn_LatticeSectionAlgebra_unif
import Theorems.hex_f6.hex_1f.Thm_PositivityTheory_Xgn_LatticeSectionAlgebra_some_unit
import Theorems.hex_38.hex_b9.Thm_PositivityTheory_Xgn_LatticeSectionAlgebra_span_top
import Theorems.hex_56.hex_aa.Thm_PositivityTheory_Xgn_LatticeSectionAlgebra_coords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory.Xgn.LatticeSectionAlgebra
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) (Q : Type) (reg : Q → Subring Ω) (r : ℕ) (Λ : Q → AddSubgroup (Fin r → Ω)), (∀ q, IsLocalRing (reg q)) → (∀ q, ∀ a ∈ R, a ∈ reg q) → (∀ P : Ideal R, P.IsPrime → ∃ q, ∀ s : R, s ∉ P ↔ ((s : Ω) ≠ 0 ∧ (s : Ω)⁻¹ ∈ reg q)) → (∀ q, ∀ a ∈ reg q, ∃ s ∈ R, s ≠ 0 ∧ s⁻¹ ∈ reg q ∧ s * a ∈ R) → (∀ q, ∃ g ∈ R, g ≠ 0 ∧ g⁻¹ ∈ reg q ∧ ∃ f : Fin r → (Fin r → Ω), LinearIndependent Ω f ∧ ∀ q', g⁻¹ ∈ reg q' → ∀ e, e ∈ Λ q' ↔ ∃ a : Fin r → Ω, (∀ i, a i ∈ reg q') ∧ e = ∑ i, a i • f i) → LocFree R r (⨅ q, Λ q) ∧ ∀ g ∈ R, ∀ e : Fin r → Ω, (∀ q, g ≠ 0 → g⁻¹ ∈ reg q → e ∈ Λ q) → ∃ n : ℕ, g ^ n • e ∈ ⨅ q, Λ q := by
  intro o Ω _ _ _ R Q reg r Λ h1 h2 h3 h4 h5
  choose G hGR hG0 hGu F hF hfr using h5
  have hstab : ∀ q, ∀ a ∈ reg q, ∀ e ∈ Λ q, a • e ∈ Λ q := by
    intro q a ha e he
    obtain ⟨b, hb, rfl⟩ := (hfr q q (hGu q) e).1 he
    refine (hfr q q (hGu q) _).2 ⟨fun i => a * b i, fun i => mul_mem ha (hb i), ?_⟩
    simp only [Finset.smul_sum, smul_smul]
  have hcoord : ∀ q q', (G q)⁻¹ ∈ reg q' → ∀ a : Fin r → Ω, (∑ i, a i • F q i) ∈ Λ q' →
      ∀ i, a i ∈ reg q' := by
    intro q q' hq a ha i
    obtain ⟨b, hb, hab⟩ := (hfr q q' hq _).1 ha
    rw [Fintype.linearIndependent_iffₛ.1 (hF q) a b hab i]
    exact hb i
  have htop : Ideal.span (Set.range fun q => (⟨G q, hGR q⟩ : R)) = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨q, hq⟩ := h3 P hP.isPrime
    exact (hq ⟨G q, hGR q⟩).2 ⟨hG0 q, hGu q⟩ (hle (Ideal.subset_span ⟨q, rfl⟩))
  obtain ⟨k, c, t, hsum⟩ := Submodule.mem_span_set'.1 ((Ideal.eq_top_iff_one _).1 htop)
  choose p hp using fun l => (t l).2
  have hsum' : ∑ l, (c l : Ω) * G (p l) = 1 := by
    have := congrArg Subtype.val hsum
    rw [AddSubmonoidClass.coe_finset_sum] at this
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) this
    rw [← hp l]
    simp
  have hcov : ∀ q, ∃ l, (G (p l))⁻¹ ∈ reg q := by
    intro q
    haveI := h1 q
    obtain ⟨l, hl, -⟩ := some_unit (reg q) (fun l => (c l : Ω)) (fun l => G (p l))
      (fun l => h2 q _ (c l).2) (fun l => h2 q _ (hGR _)) hsum'
    exact ⟨l, hl⟩
  have hsec : ∀ g ∈ R, ∀ e : Fin r → Ω, (∀ q, g ≠ 0 → g⁻¹ ∈ reg q → e ∈ Λ q) →
      ∃ n : ℕ, g ^ n • e ∈ ⨅ q, Λ q := by
    intro g hg e he
    choose a ha using fun l => coords (F (p l)) (hF _) e
    obtain ⟨n, hn⟩ := unif R (ι := Fin k × Fin r) (fun x => g * G (p x.1)) (fun x => a x.1 x.2)
      (fun x => R.mul_mem hg (hGR _)) (by
        rintro ⟨l, i⟩
        refine denom R Q reg h3 h4 _ (R.mul_mem hg (hGR _)) _ ?_
        intro q h0 hu
        have hg0 : g ≠ 0 := left_ne_zero_of_mul h0
        have hl0 := hG0 (p l)
        have e1 : g⁻¹ = G (p l) * (g * G (p l))⁻¹ := by field_simp
        have e2 : (G (p l))⁻¹ = g * (g * G (p l))⁻¹ := by field_simp
        have u1 : g⁻¹ ∈ reg q := by rw [e1]; exact mul_mem (h2 q _ (hGR _)) hu
        have u2 : (G (p l))⁻¹ ∈ reg q := by rw [e2]; exact mul_mem (h2 q _ hg) hu
        exact hcoord (p l) q u2 (a l) (ha l ▸ he q hg0 u1) i)
    refine ⟨n, AddSubgroup.mem_iInf.2 fun q => ?_⟩
    obtain ⟨l, hl⟩ := hcov q
    refine (hfr (p l) q hl _).2 ⟨fun i => g ^ n * a l i, fun i => ?_, ?_⟩
    · have hl0 := hG0 (p l)
      have e1 : g ^ n * a l i = (G (p l))⁻¹ ^ n * ((g * G (p l)) ^ n * a l i) := by
        rw [mul_pow, inv_pow]; field_simp
      show g ^ n * a l i ∈ reg q
      rw [e1]
      exact mul_mem (pow_mem hl n) (h2 q _ (hn (l, i)))
    · conv_lhs => rw [ha l]
      simp only [Finset.smul_sum, smul_smul]
  refine ⟨⟨?_, k, fun l => G (p l), fun l => c l, fun l => hGR _, fun l => (c l).2, hsum', ?_⟩, hsec⟩
  · intro a ha e he
    exact AddSubgroup.mem_iInf.2 fun q => hstab q a (h2 q a ha) e (AddSubgroup.mem_iInf.1 he q)
  · intro l
    have hl0 := hG0 (p l)
    refine ⟨F (p l), hF _, span_top _ (hF _), fun e => ⟨?_, ?_⟩⟩
    · rintro ⟨n, hn⟩
      obtain ⟨a, rfl⟩ := coords (F (p l)) (hF _) e
      refine ⟨a, fun i => denom R Q reg h3 h4 _ (hGR _) _ ?_, rfl⟩
      intro q _ hu
      refine hcoord (p l) q hu a ?_ i
      have := hstab q _ (pow_mem hu n) _ (AddSubgroup.mem_iInf.1 hn q)
      rwa [smul_smul, ← mul_pow, inv_mul_cancel₀ hl0, one_pow, one_smul] at this
    · rintro ⟨a, ha, rfl⟩
      refine hsec _ (hGR _) _ fun q _ hu => (hfr (p l) q hu _).2 ⟨a, fun i => ?_, rfl⟩
      obtain ⟨n, hn⟩ := ha i
      have e1 : a i = (G (p l))⁻¹ ^ n * (G (p l) ^ n * a i) := by
        rw [inv_pow]; field_simp
      rw [e1]
      exact mul_mem (pow_mem hu n) (h2 q _ hn)
end PositivityTheory.Xgn
