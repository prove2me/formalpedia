-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FKum.chain_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:07:54.500148+00:00
-- url     : https://prove2.me/submissions/aac7becf-54ab-4a3c-b5e3-6fcbb6ca2074

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_01.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRoot
import Theorems.hex_2b.hex_ea.Thm_GlobalTheory_CompanionTheory_FKum_u_congr
import Theorems.hex_88.hex_4a.Thm_GlobalTheory_CompanionTheory_FKum_sg_comp
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FKum
variable {l : ℕ} [Fact l.Prime]
variable {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : Model l K} {C : Type 1} [Category.{0} C]
variable {D : LineData M.X} {D' : LineData (gb M)} {π : D'.Y ⟶ D.Y} {G : C ⥤ El M.P}
namespace GlobalTheory.CompanionTheory.FKum
theorem _root_.solution {c₀ c₁ c₂ : C} (p' : ∀ c, SU (Ao G c) ⟶ D'.Y) (φ : c₀ ⟶ c₁) (ψ : c₁ ⟶ c₂) (χ : c₀ ⟶ c₂)
    (hχ : φ ≫ ψ = χ) (q : ℕ) (a : (Γ(SU (Ao G c₁), ⊤))ˣ) (b c : (Γ(SU (Ao G c₂), ⊤))ˣ)
    (h₁ : (sg G φ ≫ p' c₀) ≫ D'.f = p' c₁ ≫ D'.f) (h₂ : (sg G ψ ≫ p' c₁) ≫ D'.f = p' c₂ ≫ D'.f)
    (h₃ : (sg G χ ≫ p' c₀) ≫ D'.f = p' c₂ ≫ D'.f)
    (ha : a ^ q = D'.u (sg G φ ≫ p' c₀) (p' c₁) h₁) (hb : b ^ q = D'.u (sg G ψ ≫ p' c₁) (p' c₂) h₂)
    (hc : c ^ q = D'.u (sg G χ ≫ p' c₀) (p' c₂) h₃) :
    (Units.map (sg G ψ).appTop.hom.toMonoidHom a * b * c⁻¹) ^ q = 1 := by
  have h₄ : (sg G ψ ≫ sg G φ ≫ p' c₀) ≫ D'.f = (sg G ψ ≫ p' c₁) ≫ D'.f := by
    rw [Category.assoc, h₁, Category.assoc]
  rw [mul_pow, mul_pow, inv_pow, ← map_pow, ha, hb, hc, ← D'.nat (sg G ψ) _ _ h₁, D'.coc _ _ _ h₄ h₂]
  rw [u_congr D' (a' := sg G χ ≫ p' c₀) (b' := p' c₂) _ rfl _ h₃, mul_inv_cancel]
  rw [← hχ, sg_comp, Category.assoc]
end GlobalTheory.CompanionTheory.FKum
