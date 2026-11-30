-- Prove2me | solution 1 for GlobalTheory.Dict.SubJet.exists_basis_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:52:36.219793+00:00
-- url     : https://prove2.me/submissions/2a8e6c92-d67d-4123-ae9d-bce8200b56af

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_FlatMemLatIffStdLat
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_49.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTranslateJetNeZero
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_13.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsBasisSpanEqOfCommensurable
import Definitions.hex_c6.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HermFormDiagonalEq
import Definitions.hex_cc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfSelfD
import Definitions.hex_6a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_CoeffEqZeroOfOrthonormal
import Definitions.hex_a2.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaSublatticeJetNeZero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.SubJet
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.SW GlobalTheory.SW.TensLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} {X : Data E r} {L : Lt E r}
  {𝔐 : Ideal (𝓞 E)} {M : ℕ}
namespace GlobalTheory.Dict.SubJet
theorem _root_.solution {κ : Type} [Fintype κ] (pl : (Fin r → E) →+ (Fin g → ℂ))
    (b₀ : Module.Basis κ ℝ (Fin g → ℂ))
    (hb₀ : ∀ z, z ∈ Submodule.span ℤ (Set.range b₀) ↔ ∃ u ∈ L, z = pl u) (hM0 : M ≠ 0)
    (hM : 𝔐 * conjI 𝔐 = Ideal.span {(M : 𝓞 E)}) :
    ∃ b₁ : Module.Basis κ ℝ (Fin g → ℂ), ∀ z, z ∈ Submodule.span ℤ (Set.range b₁) ↔ ∃ u ∈ 𝔐 • L, z = pl u := by
  have hle : Ideal.span {(M : 𝓞 E)} ≤ 𝔐 := by
    rw [← hM]
    exact Ideal.mul_le.2 fun a ha b _ => 𝔐.mul_mem_right b ha
  have hMm : (M : 𝓞 E) ∈ 𝔐 := (Ideal.span_singleton_le_iff_mem _).1 hle
  let N : Submodule ℤ (Fin g → ℂ) := ((𝔐 • L : Lt E r).toAddSubgroup.map pl).toIntSubmodule
  have hN : ∀ z, z ∈ N ↔ ∃ u ∈ 𝔐 • L, z = pl u := fun z =>
    ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩⟩
  obtain ⟨b₁, hb₁⟩ := TensorLat.exists_basis_span_eq_of_commensurable b₀ N (M := M) (by omega)
    (fun z hz => by
      obtain ⟨u, hu, rfl⟩ := (hb₀ z).1 hz
      refine (hN _).2 ⟨M • u, ?_, by rw [map_nsmul]⟩
      rw [← Nat.cast_smul_eq_nsmul (𝓞 E)]
      exact Submodule.smul_mem_smul hMm hu)
    (fun z hz => by
      obtain ⟨u, hu, rfl⟩ := (hN z).1 hz
      exact (hb₀ _).2 ⟨M • u, nsmul_mem (Submodule.smul_le_right hu) M, by rw [map_nsmul]⟩)
  exact ⟨b₁, fun z => by rw [hb₁, hN]⟩
end GlobalTheory.Dict.SubJet
