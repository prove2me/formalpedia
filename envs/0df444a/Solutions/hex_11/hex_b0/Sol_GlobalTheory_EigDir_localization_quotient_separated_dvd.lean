-- Prove2me | solution 1 for GlobalTheory.EigDir.localization_quotient_separated_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:01:30.121809+00:00
-- url     : https://prove2.me/submissions/e85a2bfe-f0d8-4a4d-84f6-897fe7e35b56

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_90.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CoeffSingleLawAdd
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_34.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsAreEigenvectors
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigDir
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.FrameTangent
attribute [local instance] Over.cartesianMonoidalCategory
variable {X0 : Scheme.{0}} {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) {G : Over X0} [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.EigDir
theorem _root_.solution {T A : Type} [DecidableEq T] (φ : A → (G ⟶ G)) (hφ : ∀ a, IsMonHom (φ a)) (χ : T → A → S)
    (hsep : ∀ τ τ', τ ≠ τ' → ∃ a, IsUnit (χ τ a - χ τ' a)) :
    ∀ (n : ℕ) (s : Finset T) (W : T → (overAt x0 (DualNumber S) ⟶ G)), s.card = n →
      (∀ τ a, W τ ≫ φ a = smT x0 (χ τ a) (W τ)) → (∀ τ, smT x0 0 (W τ) = 1) →
      ∏ τ ∈ s, W τ = 1 → ∀ τ ∈ s, W τ = 1 := by
  intro n
  induction n with
  | zero =>
    intro s W hs _ _ _ τ hτ
    rw [Finset.card_eq_zero] at hs
    subst hs
    exact absurd hτ (Finset.notMem_empty τ)
  | succ n ih =>
    intro s W hs hE hT hP τ1 hτ1
    by_cases hone : ∃ τ2 ∈ s, τ2 ≠ τ1
    · obtain ⟨τ2, hτ2, hne⟩ := hone
      obtain ⟨a, ha⟩ := hsep τ1 τ2 hne.symm
      let W' : T → (overAt x0 (DualNumber S) ⟶ G) := fun τ => smT x0 (χ τ a - χ τ2 a) (W τ)
      have hQ : ∀ τ, W' τ = (W τ ≫ φ a) * smT x0 (-χ τ2 a) (W τ) := by
        intro τ
        rw [hE, ← smT_add x0 _ (hT τ), ← sub_eq_add_neg]
      let Q : (overAt x0 (DualNumber S) ⟶ G) →* (overAt x0 (DualNumber S) ⟶ G) :=
        letI := hφ a
        (postHom x0 (φ a)) * (smHom x0 (-χ τ2 a))
      have hQ' : ∀ τ, W' τ = Q (W τ) := fun τ => hQ τ
      have hP' : ∏ τ ∈ s, W' τ = 1 := by
        simp only [hQ']
        rw [← map_prod, hP, map_one]
      have hW'2 : W' τ2 = 1 := by
        show smT x0 (χ τ2 a - χ τ2 a) (W τ2) = 1
        rw [sub_self, hT]
      have hP'' : ∏ τ ∈ s.erase τ2, W' τ = 1 := by
        rw [← Finset.mul_prod_erase s W' hτ2, hW'2, _root_.one_mul] at hP'
        exact hP'
      have hE' : ∀ τ a', W' τ ≫ φ a' = smT x0 (χ τ a') (W' τ) := by
        intro τ a'
        show smT x0 _ (W τ) ≫ φ a' = smT x0 (χ τ a') (smT x0 _ (W τ))
        rw [← smT_post, hE, smT_smT, smT_smT, _root_.mul_comm]
      have hT' : ∀ τ, smT x0 0 (W' τ) = 1 := by
        intro τ
        show smT x0 0 (smT x0 _ (W τ)) = 1
        rw [smT_smT, zero_mul, hT]
      have h1 := ih (s.erase τ2) W' (by rw [Finset.card_erase_of_mem hτ2, hs]; rfl) hE' hT' hP'' τ1
        (Finset.mem_erase.2 ⟨hne.symm, hτ1⟩)
      obtain ⟨u, hu⟩ := ha
      have h2 : smT x0 (↑u⁻¹ : S) (W' τ1) = W τ1 := by
        show smT x0 _ (smT x0 _ (W τ1)) = W τ1
        rw [smT_smT, ← hu, Units.inv_mul, smT_unit]
      rw [← h2, h1, smT_one']
    · push Not at hone
      have hs1 : s = {τ1} := by
        ext τ
        constructor
        · intro hτ; exact Finset.mem_singleton.2 (hone τ hτ)
        · intro hτ; rw [Finset.mem_singleton.1 hτ]; exact hτ1
      rw [hs1, Finset.prod_singleton] at hP
      exact hP
end GlobalTheory.EigDir
