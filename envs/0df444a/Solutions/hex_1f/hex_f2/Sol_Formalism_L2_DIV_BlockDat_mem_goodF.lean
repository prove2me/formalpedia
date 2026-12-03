-- Prove2me | solution 1 for Formalism.L2.DIV.BlockDat.mem_goodF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:00:36.044737+00:00
-- url     : https://prove2.me/submissions/933e911f-c92f-4ec4-a7e7-3930411e566a

import Mathlib
import Definitions.hex_ee.hex_78.Def_Formalism_LocalToGlobal_Divisibility_RowLat
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_c0.hex_97.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjTransposeEqOfPosDef
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Theorems.hex_2d.hex_ae.Thm_Formalism_L2_DIV_BlockDat_gaOp_mul
import Theorems.hex_69.hex_45.Thm_Formalism_L2_DIV_good_at_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.BlockDat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) (ℓ : Lvl K G)
namespace Formalism.L2.DIV.BlockDat
theorem _root_.solution {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {X : Finset (G → K)} (hX : ∀ χ ∈ X, IsAbsIrrChar χ)
    (φ : B.S.Forms) : φ ∈ B.goodF X ↔ B.S.gaOp B.r (goodAt X (⊥ : Subgroup G) 1) φ = φ := by
  have hidem := (good_at_spec K v0 hv0 G X hX (⊥ : Subgroup G) 1).idem
  constructor
  · rintro ⟨ψ, rfl⟩
    rw [← gaOp_mul, hidem]
  · intro h
    exact ⟨φ, h⟩
end Formalism.L2.DIV.BlockDat
