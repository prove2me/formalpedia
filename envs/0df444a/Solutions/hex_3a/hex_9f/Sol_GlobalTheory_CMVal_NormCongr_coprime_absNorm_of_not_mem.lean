-- Prove2me | solution 1 for GlobalTheory.CMVal.NormCongr.coprime_absNorm_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T05:19:44.434107+00:00
-- url     : https://prove2.me/submissions/712a3f90-6208-46da-8c5d-3168a8433252

import Mathlib
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModFMulPosPrincipal
import Definitions.hex_2e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSectionIntegralFiniteIdeleUpToUnits
import Definitions.hex_31.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModFFiniteIdeleUpToExtension
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_09.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormCoprimeIdeleApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (upIdele IsLatOf)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.NormCongr
variable {K : Type} [Field K] [NumberField K]
theorem solution (P : HeightOneSpectrum (𝓞 K)) {k : ℕ} (hk : (k : 𝓞 K) ∉ P.asIdeal) :
    Nat.Coprime (Ideal.absNorm P.asIdeal) k := by
  have key : ∀ {q : ℕ}, q.Prime → q ∣ Ideal.absNorm P.asIdeal → (q : 𝓞 K) ∈ P.asIdeal := by
    intro q hq h
    haveI := Fact.mk hq
    haveI : P.asIdeal.IsMaximal := P.isMaximal
    letI : Field (𝓞 K ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
    have hfin : Finite (𝓞 K ⧸ P.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot P.asIdeal P.ne_bot
    have hc : q ∣ Nat.card (𝓞 K ⧸ P.asIdeal) := by
      rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at h
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' q hc
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [addOrderOf_zero] at hx
      exact hq.one_lt.ne' hx.symm
    have hqx : (q : 𝓞 K ⧸ P.asIdeal) * x = 0 := by
      rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
    have hq0 : (q : 𝓞 K ⧸ P.asIdeal) = 0 := (mul_eq_zero.mp hqx).resolve_right hx0
    rw [← map_natCast (Ideal.Quotient.mk P.asIdeal), Ideal.Quotient.eq_zero_iff_mem] at hq0
    exact hq0
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  apply hk
  obtain ⟨m, rfl⟩ := h2
  push_cast
  exact P.asIdeal.mul_mem_right _ (key hp h1)
