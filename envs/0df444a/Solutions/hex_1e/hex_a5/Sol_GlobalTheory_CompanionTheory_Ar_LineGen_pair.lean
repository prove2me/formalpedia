-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LineGen.pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:37:30.521484+00:00
-- url     : https://prove2.me/submissions/9890a742-12ac-4625-bbf4-2130220b1838

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_71.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PieceLocalizationAtElementStatement
import Definitions.hex_36.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleGlobalGenerators
import Theorems.hex_e4.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_LineGen_mem_span_iff
import Theorems.hex_38.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_LineGen_unitAt_inv
import Theorems.hex_43.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_LineGen_unitAt_mul
import Theorems.hex_9f.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_LineGen_unitAt_pow
import Theorems.hex_c0.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_LineGen_unitAt_left
import Theorems.hex_3f.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_LineGen_piece_chart
import Theorems.hex_5a.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LineGen_div_mem_chart
import Theorems.hex_8f.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_mem_locSub_iff
import Theorems.hex_48.hex_e8.Thm_GlobalTheory_T_piece_localization_at_element


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LineGen
open GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.LineGen
theorem _root_.solution {κ : Type} {x : κ → Ω} {Λ : Lat ξ Ω} (hT : CoordTie ℤ ξ x) {c c' : κ} (hc : x c ≠ 0)
    (hc' : x c' ≠ 0) {g g' b b' : Ω} {e : ℕ} (hgR : g ∈ chartSub x c) (hg0 : g ≠ 0)
    (hg'R : g' ∈ chartSub x c') (hg'0 : g' ≠ 0) (hb' : b' ≠ 0)
    (hΛ : ∀ q : Cpt ξ, InChart ξ x c q → unitAt ξ q g → Λ q = Submodule.span (regAt ξ q) {b})
    (hΛ' : ∀ q : Cpt ξ, InChart ξ x c' q → unitAt ξ q g' → Λ q = Submodule.span (regAt ξ q) {b'})
    (he : (x c / x c') ^ e * g ∈ chartSub x c') :
    ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → ∀ q : Cpt ξ, InChart ξ x c' q → unitAt ξ q g' →
      (x c / x c') ^ ((e + 1) * M) * g ^ M * b ∈ Λ q := by
  set u : Ω := x c / x c' with hu_def
  have hu : u ∈ chartSub x c' := div_mem_chart x c c'
  have hu0 : u ≠ 0 := div_ne_zero hc hc'
  set G : Ω := u ^ e * g with hG_def
  have hG0 : G ≠ 0 := mul_ne_zero (pow_ne_zero _ hu0) hg0
  set w : Ω := g' * (u * G) with hw_def
  have hw0 : w ≠ 0 := mul_ne_zero hg'0 (mul_ne_zero hu0 hG0)
  have hwR : w ∈ chartSub x c' := mul_mem hg'R (mul_mem hu he)
  obtain ⟨U₀, hU₀, hU₀m⟩ := piece_chart hT hc'
  obtain ⟨U₁, hU₁, hm⟩ := GlobalTheory.T.piece_localization_at_element X Ω ξ U₀ _ w hT.gen hU₀ hwR hw0
  have hreg : ∀ q : Cpt ξ, InChart ξ x c' q → ∀ a ∈ chartSub x c', a ∈ regAt ξ q :=
    fun q hq a ha => (hT.ring c' hc' a).1 ha q hq
  have hf : b / b' ∈ locSub (chartSub x c') w := by
    refine (hU₁.ring _).2 fun q hq => ?_
    obtain ⟨hq0, hqw⟩ := (hm q).1 hq
    have hqc' : InChart ξ x c' q := (hU₀m q).1 hq0
    have hr := hreg q hqc'
    have hg'u : unitAt ξ q g' := unitAt_left hqw (hr _ hg'R) (hr _ (mul_mem hu he))
    have huG : unitAt ξ q (u * G) := by
      rw [hw_def, mul_comm] at hqw
      exact unitAt_left hqw (hr _ (mul_mem hu he)) (hr _ hg'R)
    have huu : unitAt ξ q u := unitAt_left huG (hr _ hu) (hr _ he)
    have hGu : unitAt ξ q G := by
      rw [mul_comm] at huG
      exact unitAt_left huG (hr _ he) (hr _ hu)
    have hqc : InChart ξ x c q := by
      refine ⟨hc, fun l => ?_⟩
      have e1 : x l / x c = (x l / x c') * u⁻¹ := by
        rw [hu_def]
        field_simp
      rw [e1]
      exact mul_mem (hqc'.2 l) huu.2.2
    have hgu : unitAt ξ q g := by
      have e1 : g = (u⁻¹) ^ e * G := by
        rw [hG_def, ← _root_.mul_assoc, ← mul_pow, inv_mul_cancel₀ hu0, one_pow, _root_.one_mul]
      rw [e1]
      exact unitAt_mul (unitAt_pow (unitAt_inv huu) _) hGu
    have hmem : b ∈ Submodule.span (regAt ξ q) {b'} := by
      rw [← hΛ' q hqc' hg'u, hΛ q hqc hgu]
      exact Submodule.mem_span_singleton_self b
    obtain ⟨r, hr', rfl⟩ := mem_span_iff.1 hmem
    rwa [mul_div_cancel_right₀ _ hb']
  obtain ⟨k, hk⟩ := (mem_locSub_iff hwR hw0 _).1 hf
  refine ⟨k, fun M hM q hq hqu => ?_⟩
  have hwM : w ^ M * (b / b') ∈ chartSub x c' := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hM
    rw [pow_add, mul_comm (w ^ k), _root_.mul_assoc]
    exact mul_mem (pow_mem hwR _) hk
  rw [hΛ' q hq hqu]
  refine mem_span_iff.2 ⟨(g'⁻¹) ^ M * (w ^ M * (b / b')),
    mul_mem (pow_mem hqu.2.2 _) (hreg q hq _ hwM), ?_⟩
  have e1 : w ^ M = g' ^ M * (u ^ ((e + 1) * M) * g ^ M) := by
    rw [hw_def, hG_def]
    ring
  have e2 : (g'⁻¹) ^ M * g' ^ M = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hg'0, one_pow]
  have e3 : (g'⁻¹) ^ M * (g' ^ M * (u ^ ((e + 1) * M) * g ^ M) * (b / b')) * b' =
      ((g'⁻¹) ^ M * g' ^ M) * (u ^ ((e + 1) * M) * g ^ M) * (b / b' * b') := by ring
  rw [e1, e3, e2, div_mul_cancel₀ _ hb', _root_.one_mul]
end GlobalTheory.CompanionTheory.Ar.LineGen
