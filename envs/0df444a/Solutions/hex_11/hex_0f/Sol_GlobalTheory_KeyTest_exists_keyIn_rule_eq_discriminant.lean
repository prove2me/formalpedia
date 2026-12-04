-- Prove2me | solution 1 for GlobalTheory.KeyTest.exists_keyIn_rule_eq_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:21:37.594018+00:00
-- url     : https://prove2.me/submissions/ef11ee93-5264-4508-b06e-f737bd774d15

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_db.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalAtScale
import Definitions.hex_c4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusConstMul
import Definitions.hex_ef.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEllipticKeyDataValueEqDiscriminant
import Definitions.hex_ba.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyPBId
import Definitions.hex_33.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHomogeneousData
import Definitions.hex_f6.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInRuleEqDiscriminant
import Theorems.hex_7e.hex_8f.Thm_GlobalTheory_KeyTest_exists_normalAt
import Theorems.hex_fa.hex_5c.Thm_GlobalTheory_KeyTest_value_of_normalAt
import Theorems.hex_51.hex_3b.Thm_GlobalTheory_EllipticKey_exists_keyIn_value_eq_discriminant
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_02.hex_63.Thm_GlobalTheory_KeyNormalExists_exists_normalAt
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_52.hex_70.Thm_GlobalTheory_keyPB_id
import Theorems.hex_13.hex_43.Thm_GlobalTheory_thetaUnifAV_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyTest
open GlobalTheory.KeyPow
namespace GlobalTheory.KeyTest
theorem _root_.solution :
    ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic], ∃ x : KeyIn ℂ, x.P.g = 1 ∧ ∀ κ : KeyIn ℂ → ℂˣ, (∀ (P : Out.PolAV (Sp ℂ)) (hg rig hr th hth v hv th' hth' v' hv') (a : ℂ) (M : Matrix (Fin P.g) (Fin P.g) ℂ), (∀ i, LB.Sec.f th' i = constFn P.A.hom _ a * LB.Sec.f th i) → (∀ i, IsLieComb (M i) v (v' i)) → a ^ 8 * (κ ⟨P, hg, rig, hr, th', hth', v', hv'⟩ : ℂ) = M.det ^ 4 * κ ⟨P, hg, rig, hr, th, hth, v, hv⟩) → (∀ (x : KeyIn ℂ) (u : HolUnif x.P.A x.P.L x.P.g) (τ : Matrix (Fin x.P.g) (Fin x.P.g) ℂ) (a b : Fin x.P.g → ℂ), (τ.IsSymm ∧ (τ.map Complex.im).PosDef ∧ (∀ i, a i = 0 ∨ a i = 1 / 2) ∧ (∀ i, b i = 0 ∨ b i = 1 / 2) ∧ (∀ z, z ∈ u.Λ ↔ ∃ m n : Fin x.P.g → ℤ, z = (fun i => (m i : ℂ)) + τ.mulVec (fun i => (n i : ℂ))) ∧ u.IsRig x.rig ∧ u.IsFn x.th (thetaChar τ a b) ∧ (∀ i, u.IsDiff (Pi.single i (2 * Real.pi * Complex.I)⁻¹) (x.v i))) → κ x = 1) → (κ x : ℂ) = W.Δ := by
  intro W _
  obtain ⟨x, hg, hx⟩ := GlobalTheory.EllipticKey.exists_keyIn_value_eq_discriminant GlobalTheory.thetaUnifAV_all ℂ W
  refine ⟨x, hg, fun κ hH hN => ?_⟩
  obtain ⟨τ, M, a, b, c, hab, hc, hM, hn⟩ := exists_normalAt x
  rw [value_of_normalAt κ hH hN x τ M a b c hab hc hM hn]
  exact hx (RingHom.id ℂ) x τ M a b c (GlobalTheory.keyPB_id ℂ x) hab hc hn
end GlobalTheory.KeyTest
