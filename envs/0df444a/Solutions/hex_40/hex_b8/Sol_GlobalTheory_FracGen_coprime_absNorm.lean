-- Prove2me | solution 1 for GlobalTheory.FracGen.coprime_absNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T13:03:52.999686+00:00
-- url     : https://prove2.me/submissions/58e83226-8bb7-4ba0-b123-8682e0e148d7

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_f2.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ConjugateOrderData
import Definitions.hex_3f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPlaceRing
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealGeneratedPrimeToL
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatModel
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals c_vp cE_vp a0)
open TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FracGen
open scoped nonZeroDivisors
namespace GlobalTheory.FracGen
theorem _root_.solution (F : Type) [Field F] [NumberField F] (l : ℕ) (hl : l.Prime)
    (K : Ideal (𝓞 F)) (hK : K ≠ ⊥) (hsup : Ideal.span {((l : ℕ) : 𝓞 F)} ⊔ K = ⊤) :
    (Ideal.absNorm K).Coprime l := by
  haveI : Fact l.Prime := ⟨hl⟩
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hl]
  intro hd
  haveI : Finite (𝓞 F ⧸ K) := Ideal.finiteQuotientOfFreeOfNeBot K hK
  have hcard : Ideal.absNorm K = Nat.card (𝓞 F ⧸ K) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [hcard] at hd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 F ⧸ K) l hd
  have h1 : (1 : 𝓞 F) ∈ Ideal.span {((l : ℕ) : 𝓞 F)} ⊔ K := hsup ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h1
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  have hz0 : Ideal.Quotient.mk K z = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hz
  have hu : (l : 𝓞 F ⧸ K) * Ideal.Quotient.mk K w = 1 := by
    have := congrArg (Ideal.Quotient.mk K) hyz
    rw [map_add, hz0, add_zero, map_one, map_mul, map_natCast] at this
    rw [mul_comm]; exact this
  have hlx : l • x = 0 := hx ▸ addOrderOf_nsmul_eq_zero x
  have hx0 : x = 0 := by
    rw [nsmul_eq_mul] at hlx
    calc x = ((l : 𝓞 F ⧸ K) * Ideal.Quotient.mk K w) * x := by rw [hu, _root_.one_mul]
      _ = Ideal.Quotient.mk K w * ((l : 𝓞 F ⧸ K) * x) := by ring
      _ = 0 := by rw [hlx, mul_zero]
  rw [hx0, addOrderOf_zero] at hx
  exact hl.one_lt.ne hx
end GlobalTheory.FracGen
