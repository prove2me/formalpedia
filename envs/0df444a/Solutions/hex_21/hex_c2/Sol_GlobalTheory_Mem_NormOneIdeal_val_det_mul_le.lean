-- Prove2me | solution 1 for GlobalTheory.Mem.NormOneIdeal.val_det_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:10:14.584382+00:00
-- url     : https://prove2.me/submissions/387ecfa2-1724-49cb-8a7c-110bc58a10d4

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
import Theorems.hex_61.hex_d7.Thm_GlobalTheory_Mem_NormOneIdeal_exists_val_det_eq
import Theorems.hex_8b.hex_f9.Thm_P2M_GlobalTheory_Mem_NormOneIdeal_det_of_mulVec__7f0334708068
import Theorems.hex_0e.hex_69.Thm_GlobalTheory_Mem_NormOneIdeal_det_inclE
import Theorems.hex_5f.hex_76.Thm_GlobalTheory_Mem_NormOneIdeal_val_det_hat_le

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
namespace GlobalTheory.Mem.NormOneIdeal
theorem _root_.solution {M M' : Submodule (𝓞 E) (Fin N → E)} (h : M.FG)
    (hs : Submodule.span E (M : Set (Fin N → E)) = ⊤) (h' : M'.FG)
    (hs' : Submodule.span E (M' : Set (Fin N → E)) = ⊤) {A : Matrix (Fin N) (Fin N) (E ⊗[F] Af F)}
    (hA : ∀ v ∈ hatL (F := F) M, A.mulVec v ∈ hatL (F := F) M') :
    ν A.det * exp (-FractionalIdeal.count E Q (detFI M h)) ≤ exp (-FractionalIdeal.count E Q (detFI M' h')) := by
  obtain ⟨x, hx, e⟩ := exists_val_det_eq h hs Q
  have h3 := val_det_hat_le h1 h2 h' hs' (y := fun i => A.mulVec fun j => inclE (F := F) (Af F) (x i j))
    fun i => hA _ (Submodule.subset_span ⟨x i, hx i, rfl⟩)
  rwa [det_of_mulVec', map_mul, det_inclE, h1, e] at h3
end GlobalTheory.Mem.NormOneIdeal
