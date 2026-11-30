-- Prove2me | solution 1 for GlobalTheory.Mem.NormOneIdeal.val_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:33:20.762122+00:00
-- url     : https://prove2.me/submissions/83648004-0529-4e2f-93dd-36a437d5ed23

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_fd.hex_71.Def_Formalism_LocalToGlobal_HermitianColumns_HermCols
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_ee.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemKDSupUnitIdlIff
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_b0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubDetSubSelfDual
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_d6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpanNormOne
import Definitions.hex_b1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanValuationLe
import Definitions.hex_e0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelDetAdelicOfPinned
import Theorems.hex_71.hex_e8.Thm_GlobalTheory_Mem_NormOneIdeal_exists_valuation
import Theorems.hex_82.hex_58.Thm_GlobalTheory_Mem_NormOneIdeal_val_det_of_carries
import Theorems.hex_11.hex_2d.Thm_GlobalTheory_Mem_NormOneIdeal_val_det_of_mem_int
import Theorems.hex_51.hex_91.Thm_GlobalTheory_Mem_NormOneIdeal_exists_u1Af
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory.Mem.Chr.IdlFact GlobalTheory.Mem.Chr.DetOrd WithZero
open scoped nonZeroDivisors TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.NormOneIdeal
open Formalism.L2.Herm Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
variable {Q : HeightOneSpectrum (𝓞 E)} {ν : Valuation (E ⊗[F] Af F) ℤᵐ⁰}
  (h1 : ∀ x : E, ν (inclE (F := F) (Af F) x) = Q.valuation E x) (h2 : ∀ y ∈ intAf F E, ν y ≤ 1)
include h1 h2
variable [StarRing E]
omit h1 h2
namespace GlobalTheory.Mem.NormOneIdeal
theorem _root_.solution (hc : Formalism.BasicNotions.CMData F E) {G : Type} [Group G] (dt : unitaryOneFiniteAdeles hc →* G)
    (hker : ∀ x : unitaryOneFiniteAdeles hc, dt x = 1 → (x : GL (Fin 1) (E ⊗[F] Af F)) ∈ IntegralUnitGroup hc) {z : unitary E} {x : unitaryOneFiniteAdeles hc}
    {U : Subgroup G} (hU : U = ((IntegralUnitGroup hc).subgroupOf (unitaryOneFiniteAdeles hc)).map dt) {t k : G} (hk : k ∈ U)
    (ht : ∀ y : unitaryOneFiniteAdeles hc, Matrix.GeneralLinearGroup.det (y : GL (Fin 1) (E ⊗[F] Af F)) = unitaryOneRationalAdele F z → t = dt y) {n : ℕ}
    (e : dt x ^ n = t * k) {M M' : Submodule (𝓞 E) (Fin N → E)} (h : M.FG)
    (hs : Submodule.span E (M : Set (Fin N → E)) = ⊤) (h' : M'.FG)
    (hs' : Submodule.span E (M' : Set (Fin N → E)) = ⊤) {g : GL (Fin N) (E ⊗[F] Af F)} (hg : Carries g M M')
    (hx : IsDetOf hc x g) (Q : HeightOneSpectrum (𝓞 E)) :
    Q.valuation E (z : E) = exp (-FractionalIdeal.count E Q (detFI M' h' * (detFI M h)⁻¹)) ^ n := by
  subst hU
  obtain ⟨u, hu, rfl⟩ := hk
  replace hu : (u : GL (Fin 1) (E ⊗[F] Af F)) ∈ IntegralUnitGroup hc := hu
  obtain ⟨y, hy⟩ := exists_u1Af hc z
  rw [ht y hy] at e
  have hint : ((y⁻¹ * x ^ n : unitaryOneFiniteAdeles hc) : GL (Fin 1) (E ⊗[F] Af F)) ∈ IntegralUnitGroup hc := by
    have h1 := hker (y⁻¹ * x ^ n * u⁻¹) (by
      rw [map_mul, map_mul, map_pow, e, map_inv, map_inv, inv_mul_cancel_left, mul_inv_cancel])
    have h2 := mul_mem h1 hu
    rwa [← Subgroup.coe_mul, inv_mul_cancel_right] at h2
  obtain ⟨ν, h1, h2⟩ := exists_valuation F Q
  have a := val_det_of_carries h1 h2 h hs h' hs' hg
  have b := val_det_of_mem_int h1 h2 hc hint
  have c : ((y : GL (Fin 1) (E ⊗[F] Af F)) : Matrix (Fin 1) (Fin 1) _).det *
      (((y⁻¹ * x ^ n : unitaryOneFiniteAdeles hc) : GL (Fin 1) (E ⊗[F] Af F)) : Matrix (Fin 1) (Fin 1) _).det =
      (g : Matrix (Fin N) (Fin N) (E ⊗[F] Af F)).det ^ n := by
    rw [← Matrix.det_mul, ← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel_left, Subgroup.coe_pow,
      Units.val_pow_eq_pow_val, Matrix.det_pow]
    exact congrArg (fun t : (E ⊗[F] Af F)ˣ => (t : E ⊗[F] Af F) ^ n) hx
  have d : ((y : GL (Fin 1) (E ⊗[F] Af F)) : Matrix (Fin 1) (Fin 1) _).det =
      inclE (F := F) (Af F) (z : E) := congrArg Units.val hy
  have f := congrArg ν c
  rwa [map_mul, b, mul_one, d, h1, map_pow, a] at f
end GlobalTheory.Mem.NormOneIdeal
