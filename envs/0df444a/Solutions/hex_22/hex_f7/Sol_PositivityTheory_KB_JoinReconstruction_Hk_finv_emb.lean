-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.Hk_finv_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:22:07.920784+00:00
-- url     : https://prove2.me/submissions/ff8a81c5-f69a-4c67-b966-d8574f2a6326

import Definitions.hex_ba.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn
import Definitions.hex_dd.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_Lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
namespace PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
section Lemmas
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
private theorem pb_actL_compContinuousLinearMap_eq_pb_mul {k : ℕ} (ω : Form (HS L N) k) (g e : Gp L N) (h : HS L N) :
    (pb g ω (actL e h)).compContinuousLinearMap (actL e) = pb (g * e) ω h := by
  unfold pb
  have hc : actL (g * e) = (actL g).comp (actL e) :=
    ContinuousLinearMap.ext fun x => actL_mul g e x
  rw [hc]
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearMap.comp_apply,
    Function.comp_def]
private theorem pb_mul_eq_pb_of_fInv_of_mem_Pos {k : ℕ} {ω : Form (HS L N) k} {a : Gp L N} (ha : FInv ω a) (g : Gp L N)
    {h : HS L N} (hh : h ∈ Pos L N) : pb (a * g) ω h = pb g ω h := by
  have hm : actL g h ∈ Pos L N := (g • (⟨h, hh⟩ : Pos L N)).2
  have h1 : pb a ω (actL g h) = ω (actL g h) := by
    unfold pb
    exact ha _ hm
  rw [← pb_actL_compContinuousLinearMap_eq_pb_mul, h1]
  unfold pb
  rfl
private theorem mn_compContinuousLinearMap_actL {k : ℕ} (S : Subgroup (Gm L N))
    (F : Quotient (QuotientGroup.rightRel S) → (HS L N [⋀^Fin k]→L[ℝ] ℝ)) (e : Gp L N) :
    (mn S F).compContinuousLinearMap (actL e) = mn S fun c => (F c).compContinuousLinearMap (actL e) := by
  unfold mn
  by_cases hfin : Finite (Quotient (QuotientGroup.rightRel S))
  · haveI := Fintype.ofFinite (Quotient (QuotientGroup.rightRel S))
    simp only [finsum_eq_sum_of_fintype]
    ext v
    simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  · have hinf : Infinite (Gm L N ⧸ S) := by
      rw [← not_finite_iff_infinite]
      intro hf
      exact hfin (Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm)
    have h0 : S.index = 0 := Subgroup.index_eq_zero_iff_infinite.2 hinf
    simp only [h0, Nat.cast_zero, _root_.inv_zero, zero_smul]
    ext v
    simp
end Lemmas
end PositivityTheory.KB.JoinReconstruction
end
end

set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.JoinReconstruction
theorem _root_.solution {k : ℕ} (q : GK L N) {ω : Form (HS L N) k} (hω : ∀ γ, FInv ω (emb L N γ)) (γ : Gm L N) :
    FInv (Hk q ω) (emb L N γ) := by
  unfold FInv Hk
  intro h hh
  rw [mn_compContinuousLinearMap_actL]
  simp only [pb_actL_compContinuousLinearMap_eq_pb_mul]
  let σ : Quotient (QuotientGroup.rightRel (Sg q)) ≃ Quotient (QuotientGroup.rightRel (Sg q)) :=
    { toFun := Quotient.map' (fun x => x * γ) (fun a b hab => by
        rw [QuotientGroup.rightRel_apply] at hab ⊢
        simpa [_root_.mul_inv_rev, mul_assoc] using hab)
      invFun := Quotient.map' (fun x => x * γ⁻¹) (fun a b hab => by
        rw [QuotientGroup.rightRel_apply] at hab ⊢
        simpa [_root_.mul_inv_rev, mul_assoc] using hab)
      left_inv := by
        intro c
        induction c using Quotient.inductionOn' with
        | h a => simp only [Quotient.map'_mk'', mul_inv_cancel_right]
      right_inv := by
        intro c
        induction c using Quotient.inductionOn' with
        | h a => simp only [Quotient.map'_mk'', inv_mul_cancel_right] }
  have key : ∀ c, pb (toP L N (q * toK L N (σ c).out)) ω h =
      pb (toP L N (q * toK L N c.out) * emb L N γ) ω h := by
    intro c
    have e1 : σ c = Quotient.mk'' (c.out * γ) := by
      conv_lhs => rw [← Quotient.out_eq' c]
      rfl
    have e2 : (Quotient.mk'' (σ c).out : Quotient (QuotientGroup.rightRel (Sg q))) =
        Quotient.mk'' (c.out * γ) := by
      rw [Quotient.out_eq', e1]
    have hr := Quotient.exact' e2
    rw [QuotientGroup.rightRel_apply] at hr
    have hs : (σ c).out * (c.out * γ)⁻¹ ∈ Sg q := by
      have := (Sg q).inv_mem hr
      simpa [_root_.mul_inv_rev, mul_assoc] using this
    unfold Sg at hs
    obtain ⟨x, ⟨t, rfl⟩, hx⟩ := Subgroup.mem_map.1 (Subgroup.mem_comap.1 hs)
    have eq : q * toK L N (σ c).out = toK L N t * ((q * toK L N c.out) * toK L N γ) := by
      have hsplit : (σ c).out = ((σ c).out * (c.out * γ)⁻¹) * (c.out * γ) := by group
      rw [hsplit, map_mul (toK L N) _ (c.out * γ), ← hx]
      simp [MulAut.conj_apply, mul_assoc]
    have ht : FInv ω (toP L N (toK L N t)) := hω t
    rw [eq, map_mul, map_mul, pb_mul_eq_pb_of_fInv_of_mem_Pos ht _ hh]
    rfl
  unfold mn
  congr 1
  rw [← finsum_comp_equiv σ (f := fun c => pb (toP L N (q * toK L N c.out)) ω h)]
  exact finsum_congr fun c => (key c).symm
end PositivityTheory.KB.JoinReconstruction
