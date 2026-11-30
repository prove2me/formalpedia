-- Prove2me | solution 1 for CrystallineSemistableComparison.cP_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:53:28.514828+00:00
-- url     : https://prove2.me/submissions/9e499769-57d0-4cf4-ad57-0544e4e2b5fc

import Mathlib
import Definitions.hex_d5.hex_38.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsProps
import Definitions.hex_dc.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_GammaKey
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId
import Definitions.hex_c6.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullTId
import Definitions.hex_a8.hex_fc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PrepairingEtaleValue
import Theorems.hex_f5.hex_96.Thm_CrystallineSemistableComparison_gamma_act
import Theorems.hex_df.hex_f3.Thm_CrystallineSemistableComparison_gamma_smul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable {R : Per l K} {G : Model l K → Prop} {D : Dat R} (hF : R.Facts) (hL : D.Laws G) (E : EMap G D)
  (β : BMap G D) (κ : PMap G D)
namespace CrystallineSemistableComparison
theorem _root_.solution {M : Model l K} (hM : G M) (G' : Model l K → Prop) (S : Subring R.B) (ht : (R.tB)⁻¹ ∈ S)
    (hq : ∀ z, R.q z ∈ S) (hS : D.Span G' S) (hM' : G' M) (n : ℕ) :
    ∃ (r : ℕ) (w : Fin r → Module.Dual K (HdR M.q n) → R.B), (∀ i φ (σ : K.fixingSubgroup), R.σ σ (w i φ) = w i φ) ∧
      ∀ v, ∃ b : Fin r → R.B, (∀ i, b i ∈ S) ∧ ∀ φ, cP hF hL E β κ M n v φ = ∑ i, b i * w i φ := by
  obtain ⟨k, r, w', hw', hsp⟩ := hS M hM' (a0 hL M hM) n
  obtain ⟨n', hn'⟩ := β.surj' (a0 hL M hM) hM n
  let f : Module.Dual K (HdR M.q n) → ((D.H' (a0 hL M hM)).N n →+ R.B) := fun φ =>
    (AddMonoidHom.eval φ).comp ((gamma hF β κ (a0 hL M hM) n).comp (β.β' (a0 hL M hM) n).toAddMonoidHom)
  have hf : ∀ φ y, f φ y = gamma hF β κ (a0 hL M hM) n (β.β' (a0 hL M hM) n y) φ := fun _ _ => rfl
  have hFn : ∀ φ, GMod.Fn R (D.H' (a0 hL M hM)) n (f φ) := fun φ =>
    ⟨fun c y => by rw [hf, hf, map_smul, gamma_smul hF β κ hM],
     fun σ y => by rw [hf, hf, β.act' _ hM, gamma_act hF β κ hL hM]⟩
  have hc : ∀ (j : ℕ) (x : (D.H' (a0 hL M hM)).N n) (u : M.T n),
      β.β' (a0 hL M hM) n x = R.t ^ n' • E.e (a0 hL M hM) n u →
      β.β' (a0 hL M hM) n ((D.phi' (a0 hL M hM) n)^[j] x) = (((l : R.A) ^ j * R.t) ^ n') • E.e (a0 hL M hM) n u := by
    intro j x u h
    induction j with
    | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]; exact h
    | succ j ih =>
      rw [Function.iterate_succ_apply', β.phi' _ hM, ih, hL.phi_smul, E.phi _ hM]
      congr 1
      rw [map_pow, map_mul, map_pow, map_natCast, hF.frobenius_period]
      ring
  have hl : (l : R.B) ≠ 0 := by
    rw [← map_natCast R.q]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have hic : R.i (((l : R.A) ^ k * R.t) ^ n') = ((l : R.B) ^ k * R.tB) ^ n' := by
    simp only [map_pow, map_mul, map_natCast]; rfl
  have hi : R.i (((l : R.A) ^ k * R.t) ^ n') ≠ 0 := by
    rw [hic]; exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hl) hF.t_ne)
  have hiS : (R.i (((l : R.A) ^ k * R.t) ^ n'))⁻¹ ∈ S := by
    rw [hic, ← inv_pow, mul_inv, ← inv_pow]
    refine S.pow_mem (S.mul_mem (S.pow_mem ?_ _) ht) _
    rw [← map_natCast R.q, ← map_inv₀]
    exact hq _
  have hu : ∀ u : M.T n, ∃ b : Fin r → R.B, (∀ i, b i ∈ S) ∧
      ∀ φ, gamma hF β κ (a0 hL M hM) n (E.e (a0 hL M hM) n u) φ = ∑ i, b i * w' i (f φ) := by
    intro u
    obtain ⟨x, hx⟩ := hn' (E.e (a0 hL M hM) n u)
    obtain ⟨b, hbS, hb⟩ := hsp x
    refine ⟨fun i => (R.i (((l : R.A) ^ k * R.t) ^ n'))⁻¹ * b i, fun i => S.mul_mem hiS (hbS i), fun φ => ?_⟩
    have h1 := hb (f φ) (hFn φ)
    rw [hf, hc k x u hx, gamma_smul hF β κ hM] at h1
    simp only [mul_assoc]
    rw [← Finset.mul_sum, ← h1, ← mul_assoc, inv_mul_cancel₀ hi, one_mul]
  refine ⟨r, fun i φ => w' i (f φ), fun i φ σ => hw' (f φ) (hFn φ) i σ, fun v => ?_⟩
  refine V_induction (p := fun v => ∃ b : Fin r → R.B, (∀ i, b i ∈ S) ∧
    ∀ φ, cP hF hL E β κ M n v φ = ∑ i, b i * w' i (f φ)) v ?_ ?_ ?_
  · exact ⟨0, fun _ => S.zero_mem, fun φ => by simp⟩
  · intro z u
    obtain ⟨b, hbS, hb⟩ := hu u
    refine ⟨fun i => R.q z * b i, fun i => S.mul_mem (hq z) (hbS i), fun φ => ?_⟩
    rw [cP_tmV hF hL E β κ hM, hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rintro x y ⟨b, hbS, hb⟩ ⟨b', hbS', hb'⟩
    refine ⟨b + b', fun i => S.add_mem (hbS i) (hbS' i), fun φ => ?_⟩
    rw [map_add, AddMonoidHom.add_apply, hb, hb', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, add_mul]
end CrystallineSemistableComparison
