-- Prove2me | solution 1 for P2M_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_WData_step__de5f9776b825
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:02:06.631552+00:00
-- url     : https://prove2.me/submissions/3faa07e7-38a0-4b7b-b471-863339541e46

import Definitions.hex_e2.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanInj
import Definitions.hex_56.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanStep
import Theorems.hex_e3.hex_9f.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_pull_inv
import Theorems.hex_fc.hex_a0.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_pull_sum
import Theorems.hex_9f.hex_22.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_sum_append
import Theorems.hex_2d.hex_12.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_WData_tdecomp
import Theorems.hex_99.hex_cc.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_WData_inj
import Theorems.hex_66.hex_e2.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_dc_add
import Theorems.hex_f2.hex_a2.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_dc_sub
import Theorems.hex_4a.hex_4e.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_dc_tcup
import Theorems.hex_7a.hex_20.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_prism_dc
import Theorems.hex_57.hex_4a.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_prism_inv
import Theorems.hex_03.hex_e5.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_prism_sub
import Theorems.hex_ad.hex_c9.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_prism_succ
import Theorems.hex_5f.hex_a5.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_prism_zero
import Theorems.hex_27.hex_45.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_tcup_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace PositivityTheory.KB.SplitAffineSpectral.PrismSpan
open PositivityTheory.KB.SplitAffineSpectral
variable {G P : Type} [Group G] [Group P]
variable (W : WData G P)
private theorem wData_ps_iota_eq_t_inv_mul (W : WData G P) (g : G) : W.ps (W.ι g) = W.t⁻¹ * W.ι g := by
  simp [WData.ps, W.ρι]
private theorem wData_rho_ps_eq_rho (W : WData G P) (z : P) : W.ρ (W.ps z) = W.ρ z := by
  simp [WData.ps, W.ρι, W.ρt]
private theorem wData_lR_ofMul_iota_eq_zero (W : WData G P) (g : G) : W.lR (Additive.ofMul (W.ι g)) = 0 := by
  simp [WData.lR, W.ℓι]
private theorem wData_lR_ofMul_t_inv_eq_neg_one (W : WData G P) : W.lR (Additive.ofMul W.t⁻¹) = -1 := by
  simp [WData.lR, ofMul_inv, W.ℓt]
private theorem wData_ps_iota_mul_eq_iota_mul_ps (W : WData G P) (h : G) (z : P) : W.ps (W.ι h * z) = W.ι h * W.ps z := by
  have htc : ∀ x : P, W.t⁻¹ * x = x * W.t⁻¹ := by
    intro x
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, W.tc x, mul_assoc, mul_inv_cancel, mul_one]
  simp only [WData.ps, map_mul, W.ρι]
  rw [← mul_assoc, htc, mul_assoc]
private theorem wData_prism_ps_tcup_lR_iota_eq_neg (W : WData G P) {q : ℕ} (Y : (Fin (q + 1) → G) → ℝ)
    (g : Fin (q + 1) → G) :
    prism W.ps (tcup W.lR (fun z : Fin (q + 1) → P => Y (fun i => W.ρ (z i))))
      (fun i => W.ι (g i)) = - Y g := by
  rw [prism_succ]
  have htc : ∀ x : P, W.t⁻¹ * x = x * W.t⁻¹ := by
    intro x
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, W.tc x, mul_assoc, mul_inv_cancel, mul_one]
  have h1 : tcup W.lR (fun z : Fin (q + 1) → P => Y (fun i => W.ρ (z i)))
      (Fin.cons (W.ι (g 0)) fun i => W.ps (W.ι (g i))) = - Y g := by
    simp only [tcup, Fin.cons_zero, Fin.cons_one, Fin.tail_cons, wData_rho_ps_eq_rho, W.ρι, wData_ps_iota_eq_t_inv_mul]
    rw [htc, ← mul_assoc, inv_mul_cancel, one_mul, wData_lR_ofMul_t_inv_eq_neg_one]
    simp [W.ρt, W.ρι]
  have h2 : prism W.ps (fun w : Fin (q + 1) → P =>
      tcup W.lR (fun z : Fin (q + 1) → P => Y (fun i => W.ρ (z i))) (Fin.cons (W.ι (g 0)) w))
      (Fin.tail fun i => W.ι (g i)) = 0 := by
    cases q with
    | zero => rw [prism.eq_1]
    | succ q =>
      rw [prism_succ]
      have h0 : (fun w : Fin (q + 1) → P =>
          tcup W.lR (fun z : Fin (q + 2) → P => Y (fun i => W.ρ (z i)))
            (Fin.cons (W.ι (g 0)) (Fin.cons ((Fin.tail fun i => W.ι (g i)) 0) w))) = 0 := by
        funext w
        simp only [tcup, Fin.cons_zero, Fin.cons_one, Fin.cons_zero, Fin.tail, Pi.zero_apply]
        rw [← map_inv, ← map_mul, wData_lR_ofMul_iota_eq_zero, zero_mul]
      rw [h0, prism_zero]
      simp only [tcup, Fin.cons_zero, Fin.cons_one, Fin.tail, Pi.zero_apply]
      rw [← map_inv, ← map_mul, wData_lR_ofMul_iota_eq_zero, zero_mul, sub_zero]
  rw [h1, h2, sub_zero]
private theorem wData_dc_prism_ps_iota_eq_zero_of_dc_eq_zero (W : WData G P) {m : ℕ} (F : (Fin (m + 2) → P) → ℝ) (hF : dc F = 0)
    (hps : ∀ g : Fin (m + 2) → G, F (fun i => W.ps (W.ι (g i))) = F (fun i => W.ι (g i))) :
    dc (fun g : Fin (m + 1) → G => prism W.ps F (fun i => W.ι (g i))) = 0 := by
  funext y
  have h := prism_dc W.ps m F (fun i => W.ι (y i))
  rw [hF, prism_zero, Pi.zero_apply, add_zero, hps, sub_self] at h
  exact h
private theorem wData_invS_prism_ps_iota_of_invS (W : WData G P) {n : ℕ} (F : (Fin (n + 1) → P) → ℝ) (hF : InvS Set.univ F) :
    InvS Set.univ (fun g : Fin n → G => prism W.ps F (fun i => W.ι (g i))) := by
  have hF' : InvS (Set.range W.ι) F := fun g _ y => hF g (Set.mem_univ _) y
  have hP := prism_inv W.ps (Set.range W.ι)
    (by rintro _ ⟨h, rfl⟩ z; exact wData_ps_iota_mul_eq_iota_mul_ps W h z) F hF'
  intro h _ y
  simp only [map_mul]
  exact hP (W.ι h) ⟨h, rfl⟩ _
end PositivityTheory.KB.SplitAffineSpectral.PrismSpan
end
end

set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.PrismSpan
open PositivityTheory.KB.SplitAffineSpectral
variable {G P : Type} [Group G] [Group P]
variable (W : WData G P)
namespace PositivityTheory.KB.SplitAffineSpectral.PrismSpan
namespace WData
theorem _root_.solution (W' : WData G P) (hG : SpanFor G) : SpanFor P := by
  intro q c hc hdc
  let a : (Fin (q + 2) → G) → ℝ := fun g => c (fun i => W'.ι (g i))
  have ha : InvS Set.univ a := by
    intro h _ y
    simp only [a, map_mul]
    exact hc _ (Set.mem_univ _) _
  have hda : dc a = 0 := by
    funext y
    show dc c (fun i => W'.ι (y i)) = 0
    rw [hdc]; rfl
  let A : (Fin (q + 2) → P) → ℝ := fun z => a (fun i => W'.ρ (z i))
  have hAinv : InvS Set.univ A := pull_inv W'.ρ a ha
  have hdA : dc A = 0 := by
    funext y
    show dc a (fun i => W'.ρ (y i)) = 0
    rw [hda]; rfl
  let b : (Fin (q + 1) → G) → ℝ := fun g =>
    prism W'.ps A (fun i => W'.ι (g i)) - prism W'.ps c (fun i => W'.ι (g i))
  have hbinv : InvS Set.univ b := by
    intro h _ y
    simp only [b]
    exact congrArg₂ (fun u v => u - v) (wData_invS_prism_ps_iota_of_invS W' A hAinv h (Set.mem_univ _) y)
      (wData_invS_prism_ps_iota_of_invS W' c hc h (Set.mem_univ _) y)
  have hdb : dc b = 0 := by
    have h1 := wData_dc_prism_ps_iota_eq_zero_of_dc_eq_zero W' A hdA (fun g => by simp only [A, wData_rho_ps_eq_rho])
    have h2 := wData_dc_prism_ps_iota_eq_zero_of_dc_eq_zero W' c hdc (fun g => by
      simp only [wData_ps_iota_eq_t_inv_mul]
      exact hc _ (Set.mem_univ _) _)
    have : b = (fun g : Fin (q + 1) → G => prism W'.ps A (fun i => W'.ι (g i))) -
        (fun g : Fin (q + 1) → G => prism W'.ps c (fun i => W'.ι (g i))) := rfl
    rw [this, dc_sub, h1, h2, sub_zero]
  let T : (Fin (q + 2) → P) → ℝ := tcup W'.lR (fun z => b (fun i => W'.ρ (z i)))
  have hTinv : InvS Set.univ T := tcup_inv W'.lR Set.univ _ (pull_inv W'.ρ b hbinv)
  have hdT : dc T = 0 := by
    have : dc (fun z : Fin (q + 1) → P => b (fun i => W'.ρ (z i))) = 0 := by
      funext y
      show dc b (fun i => W'.ρ (y i)) = 0
      rw [hdb]; rfl
    simp only [T]
    rw [dc_tcup, this]
    funext y
    simp [tcup]
  have hinv' : InvS Set.univ (c - A - T) := by
    intro h _ y
    simp only [Pi.sub_apply]
    rw [hc h (Set.mem_univ _) y, hAinv h (Set.mem_univ _) y, hTinv h (Set.mem_univ _) y]
  have hdc' : dc (c - A - T) = 0 := by
    rw [dc_sub, dc_sub, hdc, hdA, hdT, sub_zero, sub_zero]
  have hι : ∀ g : Fin (q + 2) → G, (c - A - T) (fun i => W'.ι (g i)) = 0 := by
    intro g
    simp only [Pi.sub_apply, A, a, T, tcup, W'.ρι]
    rw [← map_inv, ← map_mul, wData_lR_ofMul_iota_eq_zero, zero_mul, sub_self, sub_zero]
  have hpr : ∀ g : Fin (q + 1) → G, prism W'.ps (c - A - T) (fun i => W'.ι (g i)) = 0 := by
    intro g
    rw [prism_sub, prism_sub]
    simp only [Pi.sub_apply, T]
    rw [wData_prism_ps_tcup_lR_iota_eq_neg W' b g]
    simp only [b]
    ring
  obtain ⟨e', he', hce'⟩ := W'.inj q (c - A - T) hinv' hdc' hι hpr
  obtain ⟨k1, a1, α1, eG, heG, hdecA⟩ := hG q a ha hda
  obtain ⟨k2, b2, β2, e2, he2, hdecB⟩ := W'.tdecomp hG q b hbinv hdb
  refine ⟨k1 + k2, Fin.append a1 b2,
    Fin.append (fun i j => (α1 i j).comp (MonoidHom.toAdditive W'.ρ)) β2,
    (fun z => eG (fun i => W'.ρ (z i))) + e2 + e', ?_, ?_⟩
  · intro h _ y
    simp only [Pi.add_apply]
    have h1 : (eG fun i => W'.ρ (h * y i)) = eG fun i => W'.ρ (y i) :=
      pull_inv W'.ρ eG heG h (Set.mem_univ _) y
    rw [h1, he2 h (Set.mem_univ _) y, he' h (Set.mem_univ _) y]
  · have hA' : A = (∑ i, a1 i • cupH (fun j => (α1 i j).comp (MonoidHom.toAdditive W'.ρ))) +
        dc (fun z => eG (fun i => W'.ρ (z i))) := by
      have : A = (fun z : Fin (q + 2) → P => (∑ i, a1 i • cupH (α1 i)) (fun j => W'.ρ (z j))) +
          dc (fun z => eG (fun i => W'.ρ (z i))) := by
        funext z
        show a (fun i => W'.ρ (z i)) = _
        rw [hdecA]
        rfl
      rw [this, pull_sum]
    have hT' : T = (∑ i, b2 i • cupH (β2 i)) + dc e2 := hdecB
    have hsplit : c = A + T + (c - A - T) := by abel
    have hfa : ∀ i, cupH (Fin.append (fun (i : Fin k1) (j : Fin (q + 1)) => (α1 i j).comp (MonoidHom.toAdditive W'.ρ)) β2 i) =
        Fin.append (fun i => cupH (fun j => (α1 i j).comp (MonoidHom.toAdditive W'.ρ))) (fun i => cupH (β2 i)) i := by
      intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [Fin.append_left, Fin.append_right]
    simp only [hfa]
    rw [hsplit, hce', hA', hT', sum_append, dc_add, dc_add]
    abel
end WData
end PositivityTheory.KB.SplitAffineSpectral.PrismSpan
