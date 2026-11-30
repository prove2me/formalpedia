-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.BaseEtale.exists_form_local_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:31:53.317143+00:00
-- url     : https://prove2.me/submissions/da14023e-3445-4b53-b4ec-9136902215cb

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_27.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSeventh
import Theorems.hex_41.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_isMultiHomog_finset_prod
import Theorems.hex_9f.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_exists_good_form
import Theorems.hex_1c.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_isValueAt_ratio
import Theorems.hex_eb.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_coord_ne_zero
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Ω : Type} [Field Ω]
  {κ : K → K'} {v : (Σ k, ι k) → (Σ k, ι' k)}
namespace GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
theorem _root_.solution [CharZero Ω] (hv : IsBlockMap κ v) (x' : (Σ k, ι' k) → Ω)
    (hle : blockFnField (x' ∘ v) ≤ blockFnField x')
    (hpos : 0 < (blockFnField (x' ∘ v)).relfinrank (blockFnField x')) :
    ∃ (D : MRing ι) (a : K → ℕ), IsMultiHomog D a ∧ aeval (x' ∘ v) D ≠ 0 ∧
      ∀ b' ∈ mcPts (mCoordIdeal x'), ∀ wb, SameOrbit wb (b' ∘ v) → ev D wb ≠ 0 →
        ∃ (V : Set ((Σ k, ι k) → ℂ)) (V' : Set ((Σ k, ι' k) → ℂ)) (s : ((Σ k, ι k) → ℂ) → (Σ k, ι' k) → ℂ),
          IsOpen V ∧ wb ∈ V ∧ IsOpen V' ∧ b' ∈ V' ∧ AnalyticOnNhd ℂ s V ∧
            ∀ b'' ∈ V' ∩ mcPts (mCoordIdeal x'), ∀ w' ∈ V, SameOrbit w' (b'' ∘ v) → SameOrbit (s w') b'' := by
  let Pr := {r : (Σ k, ι' k) × (Σ k, ι' k) // r.1.1 = r.2.1 ∧ x' r.2 ≠ 0}
  have hmem : ∀ r : Pr, x' r.1.1 / x' r.1.2 ∈ blockFnField x' := fun r =>
    IntermediateField.subset_adjoin _ _ ⟨_, _, r.2.1, rfl⟩
  choose E a hEa hE0 hE1 using fun r : Pr => exists_good_form hv x' hle hpos (hmem r)
  haveI : Fintype Pr := Fintype.ofFinite _
  refine ⟨∏ r, E r, ∑ r, a r, isMultiHomog_finset_prod _ _ _ fun r _ => hEa r, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun r _ => hE0 r
  intro b' hb' wb ho hD
  have hD' : ∀ r, ev (E r) wb ≠ 0 := fun r h0 => hD (by
    rw [ev, map_prod, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ r) h0)
  choose m hm using hb'.1
  have hxm : ∀ k, x' ⟨k, m k⟩ ≠ 0 := fun k => coord_ne_zero hb' (hm k)
  let c : (Σ k, ι' k) → (Σ k, ι' k) := fun q => ⟨q.1, m q.1⟩
  let pr : (Σ k, ι' k) → Pr := fun q => ⟨(q, c q), rfl, hxm q.1⟩
  have hval : ∀ q, IsValueAt x' (x' q / x' (c q)) b' (b' q / b' (c q)) := fun q =>
    isValueAt_ratio (q := q) (m := c q) x' rfl (hxm q.1) (hm q.1)
  choose U ε r hU hw hε han huniq using fun q => hE1 (pr q) b' hb' wb ho (hD' _) _ (hval q)
  refine ⟨⋂ q, U q, {z | ∀ q, z (c q) ≠ 0 ∧ ‖z q / z (c q) - b' q / b' (c q)‖ < ε q}, fun w q => r q w,
    isOpen_iInter_of_finite hU, Set.mem_iInter.2 hw, ?_, fun q => ⟨hm q.1, by simpa using hε q⟩, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro z hz
    have h : ∀ q, ∀ᶠ z' in 𝓝 z, z' (c q) ≠ 0 ∧ ‖z' q / z' (c q) - b' q / b' (c q)‖ < ε q := fun q => by
      have c1 : ContinuousAt (fun z' : (Σ k, ι' k) → ℂ => z' (c q)) z := (continuous_apply _).continuousAt
      have c2 : ContinuousAt (fun z' : (Σ k, ι' k) → ℂ => z' q) z := (continuous_apply _).continuousAt
      have c3 : ContinuousAt (fun z' : (Σ k, ι' k) → ℂ => ‖z' q / z' (c q) - b' q / b' (c q)‖) z :=
        ((c2.div c1 (hz q).1).sub continuousAt_const).norm
      exact (c1.eventually_ne (hz q).1).and (c3 (Iio_mem_nhds (hz q).2))
    exact Filter.eventually_all.2 h
  · intro w hw'
    rw [analyticAt_pi_iff]
    exact fun q => han q w (Set.mem_iInter.1 hw' q)
  · rintro b'' ⟨hb1, hb2⟩ w' hw' ho'
    refine ⟨fun k => (b'' ⟨k, m k⟩)⁻¹, fun k => inv_ne_zero (hb1 ⟨k, m k⟩).1, ?_⟩
    funext q
    have hu := huniq q b'' hb2 w' (Set.mem_iInter.1 hw' q) ho' _
      (isValueAt_ratio (q := q) (m := c q) x' rfl (hxm q.1) (hb1 q).1) (hb1 q).2
    exact hu.symm.trans (div_eq_inv_mul _ _)
end GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
