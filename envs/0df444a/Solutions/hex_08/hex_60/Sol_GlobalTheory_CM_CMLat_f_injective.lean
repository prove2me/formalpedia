-- Prove2me | solution 1 for GlobalTheory.CM.CMLat.f_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:19:31.341055+00:00
-- url     : https://prove2.me/submissions/ace6af49-a8c1-4af4-a71d-a865adf70d7e

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_e1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsIsKroneckerCharOfDiscr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_76.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsCyclotomicExtensionCyclotomicField28
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Theorems.hex_12.hex_37.Thm_P2M_GlobalTheory_CM_CMLat_finrank_D__1be1924849fb
import Theorems.hex_cc.hex_96.Thm_GlobalTheory_CM_CMLat_exists_smul_eq_smul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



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
theorem _root_.solution (Z : CMLat hP p q) (hpq : p + q = D.p + D.q) (j : Fin p ⊕ Fin q) : Function.Injective (Z.f j) := by
  classical
  have := D.fin
  have := D.proj
  have hnt : ∀ b, Nontrivial (Z.D₁ b).La := fun b =>
    Module.nontrivial_of_finrank_pos (R := 𝓞 E) (by rw [Z.finrank_D₁]; exact one_pos)
  rw [injective_iff_map_eq_zero]
  intro a₀ h₀
  by_contra ha₀
  choose a ha using fun b => exists_ne (0 : (Z.D₁ b).La)
  let N := Submodule.span (𝓞 E) (Set.range fun i : {i // i ≠ j} => Z.f i.1 (a _))
  have hN : Module.finrank (𝓞 E) N ≤ p + q - 1 := by
    have := finrank_range_le_card (R := 𝓞 E) fun i : {i // i ≠ j} => Z.f i.1 (a _)
    simpa [Set.finrank] using this
  have ht : ∀ i x, N.mkQ (Z.f i x) ∈ Submodule.torsion (𝓞 E) (D.La ⧸ N) := fun i x => by
    by_cases hi : i = j
    · subst hi
      obtain ⟨r, s, hr, e⟩ := exists_smul_eq_smul (Z.finrank_D₁ _) ha₀ x
      exact ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩, by
        rw [Submonoid.mk_smul, ← map_smul, ← map_smul, e, map_smul, h₀, smul_zero, map_zero]⟩
    · obtain ⟨r, s, hr, e⟩ := exists_smul_eq_smul (Z.finrank_D₁ _) (ha i.isLeft) x
      exact ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩, by
        rw [Submonoid.mk_smul, ← map_smul, ← map_smul, e, map_smul]
        exact (Submodule.Quotient.mk_eq_zero N).2 (N.smul_mem _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩))⟩
  have htor : Module.IsTorsion (𝓞 E) (D.La ⧸ N) := fun y => by
    obtain ⟨y, rfl⟩ := N.mkQ_surjective y
    obtain ⟨n, hn, hs⟩ := Z.span
    obtain ⟨x, hx⟩ := hs y
    have : N.mkQ (n • y) ∈ Submodule.torsion (𝓞 E) (D.La ⧸ N) := by
      rw [hx, map_sum]
      exact Submodule.sum_mem _ fun i _ => ht i _
    obtain ⟨r, hr⟩ := this
    refine ⟨r * ⟨n, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩, ?_⟩
    rw [mul_smul, Submonoid.mk_smul ((n : ℕ) : 𝓞 E), Nat.cast_smul_eq_nsmul, ← map_nsmul, hr]
  have h1 := Submodule.finrank_quotient_add_finrank N
  rw [Module.finrank_eq_zero_iff_isTorsion.2 htor, D.rank] at h1
  have : 0 < Fintype.card (Fin p ⊕ Fin q) := Fintype.card_pos_iff.2 ⟨j⟩
  simp at this
  omega
end GlobalTheory.CM.CMLat
