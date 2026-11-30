-- Prove2me | solution 1 for PositivityTheory.Xgp.c_sqsys.locRe_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:59:03.942572+00:00
-- url     : https://prove2.me/submissions/eda28cf2-ba40-48b0-8c43-c54e3d4a14d0

import Mathlib
import Definitions.hex_ab.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesValueAtPoint
import Definitions.hex_52.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFirst
import Definitions.hex_55.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFifth
import Definitions.hex_91.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticEighth
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_c6.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SamePotBlock
import Definitions.hex_ad.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSecondStatement
import Definitions.hex_54.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesAtPointStatement
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_0d.hex_90.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsOpenHoloPreimage
import Theorems.hex_d1.hex_e2.Thm_PositivityTheory_Xgp_c_sqsys_holo_mono
import Theorems.hex_2e.hex_d1.Thm_PositivityTheory_Xgp_c_sqsys_LocRe_congr
import Theorems.hex_dd.hex_b0.Thm_PositivityTheory_Xgp_c_sqsys_holo_comp_an
import Theorems.hex_c6.hex_4c.Thm_PositivityTheory_Xgp_c_sqsys_isOpen_holo_preimage
import Theorems.hex_53.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovLift_exists_value_family
import Theorems.hex_3f.hex_44.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_valAt_eq_31bc992f98c6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovGraph GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
variable {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Φ' : Type} [Field Φ'] {y' : (Σ k, ι' k) → Φ'}
variable {M : FlagModel y Ψ N j} {M' : FlagModel y' Ψ N j}
variable {n d : ℕ} {BM : BaseMetric M n} {FA : FlagAn BM d} {Cv : FlagCover M' M}
namespace PositivityTheory.Xgp.c_sqsys
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {x : X} {K₂ : Type} [Fintype K₂]
    {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)] {Ω₂ : Type} [Field Ω₂] {x₂ : (Σ k, ι₂ k) → Ω₂} {W : Set X} (hW : IsOpen W)
    (hx : x ∈ W) {Z : X → (Σ k, ι₂ k) → ℂ} (hZ : ∀ q, A.HoloOn W fun y => Z y q)
    (hm : ∀ y ∈ W, Z y ∈ mcPts (mCoordIdeal x₂)) {σ : Type} [Fintype σ] (s : σ → Ω₂)
    (hs : ∀ a, RegAt x₂ (mCoordIdeal (Z x)) (s a)) (Q : (σ → ℂ) → ℂ) (hQ : ∀ u, AnalyticAt ℂ Q u)
    (h0 : Q (fun a => valAt x₂ (s a) (Z x)) ≠ 0) : LocRe A x fun y => Real.log ‖Q fun a => valAt x₂ (s a) (Z y)‖ := by
  obtain ⟨V, r, hV, hxV, -, hr, hv⟩ := CovLift.exists_value_family (hm x hx) s hs
  have hO := isOpen_holo_preimage hW hZ hV
  have e1 : ∀ y ∈ W ∩ Z ⁻¹' V, (fun a => valAt x₂ (s a) (Z y)) = fun a => r a (Z y) := fun y hy =>
    funext fun a => valAt_eq (hm y hy.1) (hv a _ hy.2).1
  have hH : A.HoloOn (W ∩ Z ⁻¹' V) fun y => Q fun a => r a (Z y) :=
    holo_comp_an (Z := fun y a => r a (Z y)) (fun a => holo_comp_an (fun q => holo_mono (hZ q) Set.inter_subset_left)
      fun y hy => hr a _ hy.2) fun _ _ => hQ _
  refine (LocRe.log hO hH ⟨hx, hxV⟩ (by rw [← e1 x ⟨hx, hxV⟩]; exact h0)).congr hO ⟨hx, hxV⟩ fun y hy => ?_
  rw [e1 y hy]
end PositivityTheory.Xgp.c_sqsys
