-- Prove2me | solution 1 for GlobalTheory.KeyPow.exists_scalar_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T10:58:17.017084+00:00
-- url     : https://prove2.me/submissions/87f5b9d2-a80c-4d0a-b21d-45949977e401

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Theorems.hex_03.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_principalPolarisation_exists_unique_section


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.KeyPow
namespace GlobalTheory.KeyPow
theorem _root_.solution (hT : Out.SecTwistSt) {K : Type} [Field K] (P : Out.PolAV (Sp K)) (th th' : P.L.Sec)
    (hth : ∀ s : Sp K, ∃ z : P.A.left, P.A.hom z = s ∧ z ∈ Out.nonzeroLocus th) {v v' : Fin P.g → (epsR K ⟶ P.A)}
    (hv : IsLieBasis v) (hv' : IsLieBasis v') :
    ∃ (a : K) (M : Matrix (Fin P.g) (Fin P.g) K), (∀ i, th'.f i = constFn P.A.hom _ a * th.f i) ∧
      ∀ i, IsLieComb (M i) v (v' i) := by
  obtain ⟨b, hb⟩ := principalPolarisation_exists_unique_section hT P
  obtain ⟨a, ha, -⟩ := hb th
  obtain ⟨a', ha', -⟩ := hb th'
  choose M hM using fun i => (hv.2 _ (hv'.1 i)).exists
  have h0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨z, -, hz⟩ := hth (default : PrimeSpectrum K)
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hz
    rw [ha i, constFn, map_zero, map_zero, zero_mul, Scheme.basicOpen_zero] at hi
    exact hi
  refine ⟨a' * a⁻¹, M, fun i => ?_, hM⟩
  rw [ha' i, ha i, ← _root_.mul_assoc, constFn, constFn, constFn, ← map_mul, ← map_mul, inv_mul_cancel_right₀ h0]
end GlobalTheory.KeyPow
