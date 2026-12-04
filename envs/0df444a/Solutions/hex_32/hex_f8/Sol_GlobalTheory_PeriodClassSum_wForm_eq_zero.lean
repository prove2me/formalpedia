-- Prove2me | solution 1 for GlobalTheory.PeriodClassSum.wForm_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:26:27.128024+00:00
-- url     : https://prove2.me/submissions/4ffecd76-ba3e-4e6e-acc2-14797a3ca221

import Mathlib
import Definitions.hex_19.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodPairingUnitLattice
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ColumnAvoidanceConditions
import Definitions.hex_40.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MinkowskiBoundComapLattice
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeExtensionAlongFieldEmbeddingDuals
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_da.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingFormsLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PeriodClassSum
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke
open scoped Matrix ComplexOrder
variable {C ι : Type} [Fintype C] [Fintype ι] (w : C → ℕ) (G : Matrix ι ι ℂ)
variable {G}
namespace GlobalTheory.PeriodClassSum
theorem _root_.solution (hw : ∀ c, 0 < w c) (hG : G.PosDef) {a : C → ι → ℂ} (h : wForm w G a a = 0) : a = 0 := by
  funext c
  by_contra hc
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (hG.posSemidef.dotProduct_mulVec_nonneg (a c))).1 h c (Finset.mem_univ c)
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact (Nat.cast_ne_zero.2 (hw c).ne') (inv_eq_zero.1 h2)
  · exact (hG.dotProduct_mulVec_pos hc).ne' h2
end GlobalTheory.PeriodClassSum
