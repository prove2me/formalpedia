-- Prove2me | solution 1 for GlobalTheory.FieldPair.Model.three_lines
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:21:31.936659+00:00
-- url     : https://prove2.me/submissions/705eec92-b536-4a0a-89dd-1e9aa8b1dfb2

import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_89.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocModelLocRingAndExistsTrBasis
import Definitions.hex_a3.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPlacePlane
import Theorems.hex_58.hex_28.Thm_GlobalTheory_FieldPair_Model_dForm_blowup
import Theorems.hex_bc.hex_4b.Thm_GlobalTheory_FieldPair_Model_exists_chart
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_7c.hex_84.Thm_GlobalTheory_FieldPair_Klt_lt_disc
import Theorems.hex_03.hex_74.Thm_GlobalTheory_FieldPair_Place_IsFormOrd_ne_zero
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_FieldPair_Place_ext
import Theorems.hex_c9.hex_cd.Thm_GlobalTheory_FieldPair_Place_formOrd_smul_toRat
import Theorems.hex_e1.hex_be.Thm_GlobalTheory_FieldPair_Place_ordQ_single
import Theorems.hex_91.hex_14.Thm_GlobalTheory_FieldPair_Place_ord_eq_zero
import Theorems.hex_88.hex_6f.Thm_GlobalTheory_FieldPair_Place_ord_irreducible
import Theorems.hex_e6.hex_f2.Thm_GlobalTheory_FieldPair_Place_ord_mul
import Theorems.hex_ab.hex_1e.Thm_GlobalTheory_FieldPair_Place_toRat_ne_zero
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FieldPair.Place.ordQ_single
attribute [local simp] GlobalTheory.TopForm.formMap_dForm



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.Model
variable {k K : Type} [Field k] [Field K] {c : k →+* K} {n : ℕ}
namespace GlobalTheory.FieldPair.Model
theorem _root_.solution [PerfectField k] (E : Place c) {x : Fin 2 → K} (hx : TrBasis c x) :
    ∃ a b : K, a ∈ E.ring ∧ b ∈ E.ring ∧ dForm c ![a, b] ≠ 0 ∧ ∀ s : ℚ,
      E.disc (dForm c ![a, b])
        (Finsupp.single a s + Finsupp.single b s + Finsupp.single (b - a) s) = 1 - 3 * s ∧
      ∀ R : Subring K, E.Contains R → 2 / 3 ≤ s → ¬ Klt c 2 R (dForm c ![a, b])
        (Finsupp.single a s + Finsupp.single b s + Finsupp.single (b - a) s) := by
  obtain ⟨t, u, ht, hu, hu', hω⟩ := exists_chart E hx
  have h0 : (t : K) ≠ 0 := fun h => ht.ne_zero (Subtype.ext h)
  have e : dForm c ![(t : K), t * u] = (t : K) • E.toRat 2 (dForm E.const ![t, u]) := by
    have e' : E.toRat 2 (dForm E.const ![t, u]) = dForm c fun i => E.ring.subtype (![t, u] i) :=
      formMap_dForm (β := c) E.ring.subtype rfl _
    rw [dForm_blowup, e']
    congr 2
    funext i
    fin_cases i <;> rfl
  have o1 : E.ord ((t : K) * u) = 1 := by
    rw [E.ord_mul (g := u) h0 (hu.map E.ring.subtype).ne_zero, E.ord_irreducible ht, E.ord_eq_zero hu]
    rfl
  have o2 : E.ord ((t : K) * u - t) = 1 := by
    have : (t : K) * u - t = t * ((u - 1 : E.ring) : K) := by push_cast; ring
    rw [this, E.ord_mul (g := (u - 1 : E.ring)) h0 (hu'.map E.ring.subtype).ne_zero,
      E.ord_irreducible ht,
      E.ord_eq_zero hu']
    rfl
  have hd (s : ℚ) : E.disc (dForm c ![(t : K), t * u]) (Finsupp.single (t : K) s +
      Finsupp.single ((t : K) * u) s + Finsupp.single ((t : K) * u - t) s) = 1 - 3 * s := by
    rw [Place.disc, e, E.formOrd_smul_toRat hω h0, map_add, map_add, Place.ordQ_single,
      Place.ordQ_single, Place.ordQ_single, o1, o2, E.ord_irreducible ht]
    push_cast
    ring
  refine ⟨t, t * u, t.2, mul_mem t.2 u.2, e ▸ smul_ne_zero h0 (E.toRat_ne_zero hω),
    fun s => ⟨hd s, fun R hR hs h => ?_⟩⟩
  have := h.lt_disc hR
  rw [hd] at this
  linarith
end GlobalTheory.FieldPair.Model
