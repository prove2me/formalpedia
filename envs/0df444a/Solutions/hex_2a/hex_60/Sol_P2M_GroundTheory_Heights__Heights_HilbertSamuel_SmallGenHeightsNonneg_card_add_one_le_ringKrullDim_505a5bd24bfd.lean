-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_card_add_one_le_ringKrullDim_505a5bd24bfd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:57:26.932587+00:00
-- url     : https://prove2.me/submissions/afc50a87-2d86-48e7-8f7b-f16e34883b09

import Mathlib
import Definitions.hex_76.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StSmallGenHeightsNonneg
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
import Theorems.hex_f3.hex_da.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_chainIdeal_isPrime_6bd925ca89c0
import Theorems.hex_a9.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_le_chainIdeal_e78778d5c49f
import Theorems.hex_7d.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_chainIdeal_lt_succ_b188f6255754

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
theorem _root_.solution {V : Ideal (MRing ι)} (hV : IsMultiProjPrime V)
    (hh : IsHorizontal V) :
    ((Fintype.card K + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (MRing ι ⧸ V) := by
  rw [ringKrullDim_quotient]
  let p : LTSeries (PrimeSpectrum.zeroLocus (R := MRing ι) (V : Set (MRing ι))) :=
    { length := Fintype.card K + 1
      toFun := fun i ↦ ⟨⟨chainIdeal V i, chainIdeal_isPrime hV.1 i⟩,
        show (V : Set (MRing ι)) ⊆ chainIdeal V i from le_chainIdeal hV.2.1 hh i⟩
      step := fun i ↦ by
        show chainIdeal V i.castSucc < chainIdeal V i.succ
        rw [Fin.val_succ, Fin.coe_castSucc]
        exact chainIdeal_lt_succ hV hh (Nat.lt_succ_iff.mp i.isLt) }
  exact Order.LTSeries.length_le_krullDim p
end GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
