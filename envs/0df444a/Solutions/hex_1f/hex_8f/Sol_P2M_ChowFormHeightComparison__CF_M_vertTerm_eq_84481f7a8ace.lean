-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_M_vertTerm_eq_84481f7a8ace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:19.659883+00:00
-- url     : https://prove2.me/submissions/0fb31ced-7f17-4d59-9272-872d21cf40aa

import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_11.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LowerBoundConditional
import Definitions.hex_e5.hex_26.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IsProjPrimeOfRelComps
import Theorems.hex_c1.hex_df.Thm_P2M_ChowFormHeightComparison__CF_M_comap_map_dd27e24cf9ae

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField IsDedekindDomain
open GroundTheory.Heights₂.Heights
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.M
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
local notation "φ" => (MvPolynomial.map (algebraMap (𝓞 K) K) : MvPolynomial (Fin m) (𝓞 K) →+* MvPolynomial (Fin m) K)
local notation "CC" => (C : 𝓞 K →+* MvPolynomial (Fin m) (𝓞 K))
variable {P : Ideal (MvPolynomial (Fin m) (𝓞 K))} {u : Fin m → 𝓞 K} {ι : Type} {S : Finset ι}
  {Pt : ι → Ideal (MvPolynomial (Fin m) (𝓞 K))} {μ : ι → ℤ}
open Classical
namespace ChowFormHeightComparison₂.CF.M
theorem _root_.solution (hP : P.IsPrime) (h0 : P.comap CC = ⊥) (hi : Function.Injective Pt)
    (hS : ∀ W, W ∈ relComps (P ⊔ Ideal.span {linForm u}) ↔ ∃ z ∈ S, Pt z = W)
    (hμ : ∀ z ∈ S, μ z = localMult (P ⊔ Ideal.span {linForm u}) (Pt z)) (k : ℕ) (g : ι → ℝ)
    (hg : ∀ z ∈ S, ∀ v : HeightOneSpectrum (𝓞 K), (Pt z).comap CC = v.asIdeal →
      g z = chowDegree (reduceMod v (Pt z)) k * Real.log (Ideal.absNorm v.asIdeal)) :
    vertTerm (P.map φ) k u = ∑ z ∈ S with (Pt z).comap CC ≠ ⊥, (μ z : ℝ) * g z := by
  have hI : integralModel (P.map φ) = P := comap_map hP h0
  have h1 (v : HeightOneSpectrum (𝓞 K)) : vertTermAt (P.map φ) k u v =
      ∑ z ∈ S, if (Pt z).comap CC = v.asIdeal then (μ z : ℝ) * g z else 0 := by
    have e : vertComps (P.map φ) u v = Pt '' (S.filter fun z => (Pt z).comap CC = v.asIdeal : Finset ι) := by
      ext W
      simp only [vertComps, hI, hS, Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter]
      exact ⟨fun ⟨⟨z, hz, e⟩, h⟩ => ⟨z, ⟨hz, e ▸ h⟩, e⟩, fun ⟨z, ⟨hz, h⟩, e⟩ => ⟨⟨z, hz, e⟩, e ▸ h⟩⟩
    rw [vertTermAt, e, finsum_mem_image hi.injOn, finsum_mem_coe_finset, ← Finset.sum_filter, hI]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.mem_filter] at hz
    rw [hμ z hz.1, hg z hz.1 v hz.2, Int.cast_natCast, mul_assoc]
  rw [vertTerm, finsum_congr h1, finsum_sum_comm, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun z hz => ?_
    have hp : (Pt z).IsPrime := ((hS _).2 ⟨z, hz, rfl⟩).1.1.1
    split_ifs with h
    · refine (finsum_eq_single _ ⟨(Pt z).comap CC, Ideal.comap_isPrime _ _, h⟩ fun v hv => if_neg fun e => hv ?_).trans
        (if_pos rfl)
      exact HeightOneSpectrum.ext e.symm
    · exact finsum_eq_zero_of_forall_eq_zero fun v => if_neg fun (e : (Pt z).comap CC = v.asIdeal) =>
        h fun e' => v.ne_bot (e.symm.trans e')
  · intro z _
    refine Set.Subsingleton.finite fun v hv w hw => HeightOneSpectrum.ext ?_
    have h1 : (Pt z).comap CC = v.asIdeal := by by_contra h; exact hv (if_neg h)
    have h2 : (Pt z).comap CC = w.asIdeal := by by_contra h; exact hw (if_neg h)
    exact h1.symm.trans h2
end ChowFormHeightComparison₂.CF.M
