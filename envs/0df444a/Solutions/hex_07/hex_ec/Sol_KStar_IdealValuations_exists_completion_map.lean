-- Prove2me | solution 1 for KStar.IdealValuations.exists_completion_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T23:57:46.582337+00:00
-- url     : https://prove2.me/submissions/c568fc1b-f1f5-4947-813a-ebf15aa3e98b

import Definitions.hex_dd.hex_3e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocDefY
import Definitions.hex_dc.hex_6f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemOfAdjoinTop
import Theorems.hex_76.hex_d2.Thm_P2M_UpperTheory_Reformulated_B_Qj1_mem_of_adjoin_top__2feb442798b5
import Definitions.hex_e6.hex_1f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocComplY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain
open KStar.TotallyRealRoots
namespace KStar.IdealValuations
variable {l : ℕ} [Fact l.Prime]
variable {E : Type*} [Field E] [NumberField E]
private theorem mem_of_adjoin_top {K : Type*} [Field K] [CharZero K] {S : Set K}
    (hS : Algebra.adjoin ℚ S = ⊤) (j : K →+* PadicAlgCl l)
    (F : IntermediateField ℚ_[l] (PadicAlgCl l)) (h : ∀ s ∈ S, j s ∈ F) (x : K) : j x ∈ F :=
  _root_.P2M_UpperTheory_Reformulated_B_Qj1_mem_of_adjoin_top__2feb442798b5 hS j F h x
private theorem finiteDimensional_complField (j : E →+* PadicAlgCl l) :
    FiniteDimensional ℚ_[l] (complField j) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ E
  have hα' : Algebra.adjoin ℚ {α} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic α), hα]
    rfl
  have h : complField j = IntermediateField.adjoin ℚ_[l] {j α} := by
    apply le_antisymm
    · rw [complField, IntermediateField.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩
      refine mem_of_adjoin_top hα' j _ ?_ x
      rintro _ rfl
      exact IntermediateField.mem_adjoin_simple_self _ _
    · exact IntermediateField.adjoin.mono _ _ _ (Set.singleton_subset_iff.mpr ⟨α, rfl⟩)
  rw [h]
  exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
private theorem lt_one_iff_of_place (v : HeightOneSpectrum (𝓞 E)) {A B : Type*}
    [NormedField A] [NormedField B] (i : E →+* A) (j : E →+* B)
    (hi1 : ∀ x : 𝓞 E, ‖i (x : E)‖ ≤ 1) (hj1 : ∀ x : 𝓞 E, ‖j (x : E)‖ ≤ 1)
    (hi : ∀ x : 𝓞 E, ‖i (x : E)‖ < 1 ↔ x ∈ v.asIdeal)
    (hj : ∀ x : 𝓞 E, ‖j (x : E)‖ < 1 ↔ x ∈ v.asIdeal) (x : E) (hx : ‖i x‖ < 1) :
    ‖j x‖ < 1 := by
  obtain ⟨n, ⟨d, hd⟩, h⟩ := v.exists_primeCompl_mul_eq_or_mul_eq x
  have hid : ‖i (d : E)‖ = 1 := le_antisymm (hi1 d) (not_lt.mp fun h => hd ((hi d).mp h))
  have hjd : ‖j (d : E)‖ = 1 := le_antisymm (hj1 d) (not_lt.mp fun h => hd ((hj d).mp h))
  rcases h with h | h
  · have h : x * (d : E) = (n : E) := h
    have h1 : ‖i x‖ = ‖i (n : E)‖ := by rw [← h, map_mul, norm_mul, hid, mul_one]
    have h2 : ‖j x‖ = ‖j (n : E)‖ := by rw [← h, map_mul, norm_mul, hjd, mul_one]
    rw [h2, hj, ← hi, ← h1]
    exact hx
  · have h : x * (n : E) = (d : E) := h
    rw [← h, map_mul, norm_mul] at hid
    exact absurd hid (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hx (hi1 n)).ne
omit [NumberField E] in
private theorem eps_delta_of_place {A B : Type*}
    [NormedField A] [NormedField B] (i : E →+* A) (j : E →+* B)
    (h : ∀ x, ‖i x‖ < 1 → ‖j x‖ < 1) (p : E) (hp : p ≠ 0) (hp1 : ‖j p‖ < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b : E, dist (i a) (i b) < δ → dist (j a) (j b) < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp1
  have hpn : p ^ n ≠ 0 := pow_ne_zero _ hp
  have hi : 0 < ‖i (p ^ n)‖ := norm_pos_iff.mpr ((map_ne_zero i).mpr hpn)
  have hj : 0 < ‖j (p ^ n)‖ := norm_pos_iff.mpr ((map_ne_zero j).mpr hpn)
  refine ⟨_, hi, fun a b hab => ?_⟩
  rw [dist_eq_norm, ← map_sub] at hab ⊢
  have := h ((a - b) / p ^ n) (by rwa [map_div₀, norm_div, div_lt_one hi])
  rw [map_div₀, norm_div, div_lt_one hj, map_pow, norm_pow] at this
  exact this.trans hn
end KStar.IdealValuations
end

set_option autoImplicit false
open NumberField IsDedekindDomain
open KStar.TotallyRealRoots
open KStar KStar.IdealValuations
variable {l : ℕ} [Fact l.Prime]
variable {E : Type*} [Field E] [NumberField E]
namespace KStar.IdealValuations
theorem _root_.solution (v : HeightOneSpectrum (𝓞 E)) (j : E →+* PadicAlgCl l)
    (hj : ∀ x : 𝓞 E, ‖j (x : E)‖ < 1 ↔ x ∈ v.asIdeal) :
    ∃ J : v.adicCompletion E →+* PadicAlgCl l, Continuous J ∧
      (∀ x : E, J (algebraMap E _ x) = j x) ∧ J.fieldRange = (complField j).toSubfield := by
  let i : E →+* v.adicCompletion E := algebraMap E _
  have hi1 : ∀ x : 𝓞 E, ‖i (x : E)‖ ≤ 1 := fun x => FinitePlace.norm_le_one E v x
  have hi : ∀ x : 𝓞 E, ‖i (x : E)‖ < 1 ↔ x ∈ v.asIdeal :=
    fun x => FinitePlace.norm_lt_one_iff_mem E v x
  obtain ⟨p, hpv, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have hp0' : (p : E) ≠ 0 := by exact_mod_cast hp0
  have := finiteDimensional_complField j
  have : CompleteSpace (complField j) := FiniteDimensional.complete ℚ_[l] _
  let f : E →+* complField j :=
    j.codRestrict (complField j) fun x => IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
  let : NormedField E := NormedField.induced E _ i i.injective
  have hiso : Isometry i := fun _ _ => rfl
  have hf : IsUniformInducing f := by
    rw [Metric.isUniformInducing_iff, Metric.uniformContinuous_iff]
    constructor
    · intro ε hε
      obtain ⟨δ, hδ, h⟩ := eps_delta_of_place i j
        (lt_one_iff_of_place v i j hi1 (norm_int_le_one j) hi hj) p hp0' ((hj p).mpr hpv) ε hε
      exact ⟨δ, hδ, fun {a b} hab => h a b hab⟩
    · intro ε hε
      obtain ⟨δ, hδ, h⟩ := eps_delta_of_place j i
        (lt_one_iff_of_place v j i (norm_int_le_one j) hi1 hj hi) p hp0' ((hi p).mpr hpv) ε hε
      exact ⟨δ, hδ, fun {a b} hab => h a b hab⟩
  have hd : DenseRange i := v.denseRange_algebraMap E
  let J' : v.adicCompletion E →+* complField j :=
    IsDenseInducing.extendRingHom hiso.isUniformInducing hd hf.uniformContinuous
  have hJ' : IsUniformInducing J' :=
    (hiso.isUniformInducing.isDenseInducing hd).isUniformInducing_extend hiso.isUniformInducing hf
  have hJi : ∀ x, J' (i x) = f x := fun x =>
    (hiso.isUniformInducing.isDenseInducing hd).extend_eq hf.uniformContinuous.continuous x
  let J : v.adicCompletion E →+* PadicAlgCl l := (complField j).subtype.comp J'
  have hJ : IsUniformInducing J := isUniformEmbedding_subtype_val.isUniformInducing.comp hJ'
  have hJj : ∀ x : E, J (algebraMap E _ x) = j x := fun x => congrArg Subtype.val (hJi x)
  refine ⟨J, hJ.uniformContinuous.continuous, hJj, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (J' x).2
  · have hcl : IsClosed (J.fieldRange : Set (PadicAlgCl l)) := hJ.isComplete_range.isClosed
    rw [complField, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨q, rfl⟩ | ⟨x, rfl⟩)
    · refine (Padic.denseRange_ratCast l).induction_on q
        (hcl.preimage (continuous_algebraMap _ _)) fun r => ?_
      rw [map_ratCast]
      exact SubfieldClass.ratCast_mem J.fieldRange r
    · exact ⟨_, hJj x⟩
end KStar.IdealValuations
