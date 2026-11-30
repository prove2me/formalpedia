-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr.exists_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:27:37.056768+00:00
-- url     : https://prove2.me/submissions/38d0d3a8-d71b-4949-910b-2f291acf4987

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Theorems.hex_63.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_aeval_cMon
import Theorems.hex_c9.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_C
import Theorems.hex_ce.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_X
import Theorems.hex_cc.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_add
import Theorems.hex_d9.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_cMon
import Theorems.hex_91.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CptIn GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
theorem _root_.solution (c : ∀ k, J k) (g : MRing J) :
    ∃ (m : K → ℕ) (G : MRing J), IsMultiHomog G m ∧ ∀ (L : Type) [Field L] (v : (Σ k, J k) → L),
      (∀ k, v ⟨k, c k⟩ ≠ 0) →
        aeval (fun p : Σ k, J k => v p / v ⟨p.1, c p.1⟩) g * ∏ k, v ⟨k, c k⟩ ^ m k = aeval v G := by
  classical
  induction g using MvPolynomial.induction_on with
  | C n =>
    refine ⟨0, C n, homog_C n, fun L _ v _ => ?_⟩
    simp
  | add a b ha hb =>
    obtain ⟨m, G, hG, ea⟩ := ha
    obtain ⟨n, G', hG', eb⟩ := hb
    refine ⟨m + n, G * cMon c n + G' * cMon c m, homog_add (homog_mul hG (homog_cMon c n)) ?_, fun L _ v hv => ?_⟩
    · rw [add_comm m n]
      exact homog_mul hG' (homog_cMon c m)
    · have hadd : ∏ k, v ⟨k, c k⟩ ^ (m + n) k = (∏ k, v ⟨k, c k⟩ ^ m k) * ∏ k, v ⟨k, c k⟩ ^ n k := by
        simp [pow_add, Finset.prod_mul_distrib]
      rw [hadd, map_add, map_add, map_mul, map_mul, aeval_cMon, aeval_cMon, ← ea L v hv, ← eb L v hv]
      ring
  | mul_X a p ha =>
    obtain ⟨m, G, hG, ea⟩ := ha
    refine ⟨m + Pi.single p.1 1, G * X p, homog_mul hG (homog_X p), fun L _ v hv => ?_⟩
    have h1 : ∏ k, v ⟨k, c k⟩ ^ (Pi.single p.1 1 : K → ℕ) k = v ⟨p.1, c p.1⟩ := by
      rw [Fintype.prod_eq_single p.1]
      · simp
      · intro k hk
        simp [Pi.single_apply, hk]
    have hadd : ∏ k, v ⟨k, c k⟩ ^ (m + Pi.single p.1 1 : K → ℕ) k =
        (∏ k, v ⟨k, c k⟩ ^ m k) * v ⟨p.1, c p.1⟩ := by
      rw [← h1]
      simp [pow_add, Finset.prod_mul_distrib]
    rw [hadd, map_mul, map_mul, aeval_X, aeval_X, ← ea L v hv]
    field_simp [hv p.1]
end GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
