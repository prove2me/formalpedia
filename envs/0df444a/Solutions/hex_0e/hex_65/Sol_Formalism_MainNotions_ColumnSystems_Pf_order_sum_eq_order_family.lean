-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.order_sum_eq_order_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T08:53:59.444186+00:00
-- url     : https://prove2.me/submissions/b580275b-6fba-4c1f-8ec7-d8308d2e8cdf

import Definitions.hex_29.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnWordMemPolynomialsOfDegree
import Definitions.hex_50.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RigFactorWeightedHomogeneousLetter
import Theorems.hex_ad.hex_6c.Thm_Formalism_MainNotions_ColumnSystems_Pf_soft_height_bound_segment_power
import Theorems.hex_c0.hex_ef.Thm_Formalism_MainNotions_ColumnSystems_Pf_rig_factor_weighted_homogeneous_total
import Theorems.hex_f9.hex_d3.Thm_Formalism_MainNotions_ColumnSystems_Pf_balanced_word_homogeneous
import Theorems.hex_8b.hex_b5.Thm_Formalism_MainNotions_ColumnSystems_Pf_column_word_mem_polynomials_of_degree
import Theorems.hex_bb.hex_fd.Thm_Formalism_MainNotions_ColumnSystems_Pf_ndHom_iff
import Theorems.hex_69.hex_5d.Thm_Formalism_MainNotions_ColumnSystems_Pf_softMk
import Theorems.hex_c2.hex_39.Thm_Formalism_MainNotions_ColumnSystems_Pf_symNdBL
import Theorems.hex_66.hex_9d.Thm_Formalism_MainNotions_ColumnSystems_Pf_sym_family_eq_sigma_product
import Theorems.hex_aa.hex_ac.Thm_Formalism_MainNotions_ColumnSystems_Pf_sym_family_word_ne_zero
import Theorems.hex_a0.hex_ac.Thm_Formalism_MainNotions_ColumnSystems_Pf_wh_total


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
attribute [local instance] ColSys.fin
variable {C0 Cde CE1 CE2 mu E : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {β : GlobalTheory X} {L : LvDat C0 CE1 CE2 mu X β}
  {G : ∀ j, MvPolynomial (Fin (2 * segS X.TT j + 1) × Fin X.m) (KK O)}
variable (S : UniformizedDVR X.p O) (hS : S.SqP) (hD : D1num X) (h2 : 2 ≤ numSeg X.TT)
  (hβ : ∀ j, BLk C0 Cde CE1 CE2 X E j (β j))
  (Cs : ∀ j, ColSys C0 CE1 CE2 X O S.w mu β L j (G j)) (hG0 : ∀ j, G j ≠ 0) (j0 : Fin (numSeg X.TT)) (Std : MonH X)
  (hStd : (monomial Std (1 : KK O) : RHH O X) = ∏ j, L.stdPoly O j)
  (stdEq : Std = rig L (fun j => (Cs j).a0) j0 +
      ((∑ j, ∑ a, (Cs j).pl a) + ∑ a, multMk X β a • aMk C0 CE1 CE2 X a))
include hS hD h2 hG0 hStd stdEq
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution : (∑ j, L.jp j) + ((∑ j, ∑ a, (Cs j).oC a) + ((∑ j, ∑ i, L.lv j i * l2P C0 CE1 CE2 mu X β j i) +
      ∑ a, multMk X β a * oMk C0 CE1 CE2 X a)) = ordFam C0 CE1 CE2 X β := by
  have hp : 0 < X.p := by have := hD.2.1; omega
  have h := wh_total (wN X) (rig_factor_weighted_homogeneous_total (O := O) L (fun j => (Cs j).a0) j0)
    (sC := fun j a => l2sC Cs j a) (dC := fun j a => (Cs j).oC a)
    (fun j a => ndHom_iff.1 (fun m hm => (Cs j).homC a m hm))
    (fun j i => ndHom_iff.1 (soft_height_bound_segment_power (C0 := C0) (CE1 := CE1) (CE2 := CE2) (mu := mu) (β := β) S hS j i).sgHom)
    (fun a => ndHom_iff.1 (softMk (O := O) S hS hD h2 C0 CE1 CE2 a).sgHom) L.lv (multMk X β)
  rw [sym_family_eq_sigma_product Cs j0 Std hStd stdEq] at h
  exact IsWeightedHomogeneous.inj_right (sym_family_word_ne_zero hp L G hG0 Std hStd) h (symNdBL β _ (balanced_word_homogeneous L G (column_word_mem_polynomials_of_degree Cs)))
end Formalism.MainNotions.ColumnSystems.Pf
