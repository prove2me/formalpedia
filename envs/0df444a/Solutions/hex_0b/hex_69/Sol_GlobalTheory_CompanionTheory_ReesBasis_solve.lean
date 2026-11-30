-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReesBasis.solve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:27:21.311337+00:00
-- url     : https://prove2.me/submissions/b460ac14-e490-4ec2-b5a9-8d3bff7c1e60

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_90.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordMem
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReesBasis
open scoped Classical
variable {Λ : Type} [CommRing Λ] {C : Type 1} [Category.{0} C] {F : C ⥤ ModuleCat.{0} Λ} (Φ : Flt F)
  {T₁ T₂ : C} {ι : Type} (e : (ι →₀ F.obj T₁) ≃ₗ[Λ] F.obj T₂)
  (he : ∀ r z, e z ∈ (Φ.S r).S T₂ ↔ ∀ a, z a ∈ (Φ.S r).S T₁)
namespace GlobalTheory.CompanionTheory.ReesBasis
theorem _root_.solution {φ₁ : T₁ ⟶ T₁} {c : ι → Λ} {p : ι → Prop}
    (hs : ∀ a, p a → ∀ r, ∀ x ∈ (Φ.S r).S T₁, ∃ y ∈ (Φ.S (r + 1)).S T₁,
      c a • (F.map φ₁).hom y - y = Φ.μ • x)
    (r : ℕ) (z : ι →₀ F.obj T₁) (hz : ∀ a, z a ∈ (Φ.S r).S T₁) (hp : ∀ a, ¬ p a → z a = 0) :
    ∃ u : ι →₀ F.obj T₁, (∀ a, u a ∈ (Φ.S (r + 1)).S T₁) ∧ (∀ a, ¬ p a → u a = 0) ∧
      ∀ a, c a • (F.map φ₁).hom (u a) - u a = Φ.μ • z a := by
  have h : ∀ a, ∃ y ∈ (Φ.S (r + 1)).S T₁, (z a = 0 → y = 0) ∧ c a • (F.map φ₁).hom y - y = Φ.μ • z a := by
    intro a
    by_cases h0 : z a = 0
    · exact ⟨0, zero_mem _, fun _ => rfl, by simp [h0]⟩
    · have hpa : p a := by_contra fun hn => h0 (hp a hn)
      obtain ⟨y, hy, hy'⟩ := hs a hpa r _ (hz a)
      exact ⟨y, hy, fun h => absurd h h0, hy'⟩
  choose u hu hu0 hu1 using h
  refine ⟨Finsupp.onFinset z.support u fun a ha => ?_, hu, fun a ha => hu0 a (hp a ha), hu1⟩
  rw [Finsupp.mem_support_iff]
  exact fun h0 => ha (hu0 a h0)
end GlobalTheory.CompanionTheory.ReesBasis
