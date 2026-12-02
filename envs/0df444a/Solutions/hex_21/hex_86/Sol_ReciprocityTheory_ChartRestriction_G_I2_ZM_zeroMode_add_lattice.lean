-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.zeroMode_add_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:05:27.574175+00:00
-- url     : https://prove2.me/submissions/44a01ab6-d5a2-436d-9163-06b054d7d535

import Definitions.hex_c7.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealSpan
import Definitions.hex_66.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddLattice
import Theorems.hex_31.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_z_of_K
import Theorems.hex_c3.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_I2_Hf_conj
import Theorems.hex_39.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_zmG_add
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2.ZM
theorem _root_.solution (hI : IsSplit P I) {s : (Fin 1 → Vsp X.dim) → ℂ} (hs : s ∈ X.Sec 1 1)
    {x : Vsp X.dim} (hx : x ∈ Col.Ip X I) (v : Vsp X.dim) :
    zmC hI s 0 (v + x) = (X.eps x : ℂ) *
      Complex.exp (Real.pi * Hf (p2 (IR I) v) (p2 (IR I) x) + Real.pi * Hf (p2 (IR I) x) (p2 (IR I) x) / 2) *
        zmC hI s 0 v := by
  have hx' : x ∈ X.L ∧ ∀ a ∈ I, (Hf x a).im = 0 := hx
  have hadd : ∀ a b c : Vsp X.dim, (Hf (a + b) c).im = (Hf a c).im + (Hf b c).im := by
    intro a b c
    simp [Hf, add_mul, Finset.sum_add_distrib]
  have hsmul : ∀ (r : ℝ) (a c : Vsp X.dim), (Hf (r • a) c).im = r * (Hf a c).im := by
    intro r a c
    simp [Hf, Finset.mul_sum, mul_assoc]
  have hzero : ∀ c : Vsp X.dim, (Hf 0 c).im = 0 := by
    intro c
    simp [Hf]
  have hIm : ∀ a ∈ IR I, (Hf a x).im = 0 := by
    intro a ha
    change a ∈ Submodule.span ℝ (I : Set (Vsp X.dim)) at ha
    induction ha using Submodule.span_induction with
    | mem b hb => rw [Hf_conj x b, Complex.conj_im, hx'.2 b hb, neg_zero]
    | zero => exact hzero x
    | add a b _ _ ha hb => rw [hadd, ha, hb, add_zero]
    | smul r a _ ha => rw [hsmul, ha, mul_zero]
  have hzx : ∀ k, (z (IR I) k x).im = 0 := by
    intro k
    have hek : e (IR I) k ∈ IR I := (ob (IR I) k).2
    simp only [z]
    rw [Hf_conj (e (IR I) k) x, Complex.conj_im, hIm _ hek, neg_zero]
  have hg : ∀ w, gaugeExp I x w =
      Real.pi * Hf (p2 (IR I) w) (p2 (IR I) x) + Real.pi * Hf (p2 (IR I) x) (p2 (IR I) x) / 2 := by
    intro w
    unfold gaugeExp
    simp only [hzx, Complex.ofReal_zero, zero_mul, mul_zero, Finset.sum_const_zero, neg_zero,
      zero_sub, sub_zero, zero_add]
    try ring
  have hzadd : ∀ k (a b : Vsp X.dim), z (IR I) k (a + b) = z (IR I) k a + z (IR I) k b := by
    intro k a b
    simp [z, Hf, add_mul, Finset.sum_add_distrib]
  have hcs : ∀ (r : ℝ) (a : Vsp X.dim), ((r : ℂ) • a) = r • a := by
    intro r a
    ext i
    simp [Complex.real_smul]
  have hp1 : ∀ w ∈ IR I, p1 (IR I) w = w := by
    intro w hw
    have hexp := congrArg Subtype.val ((ob (IR I)).sum_repr' ⟨w, hw⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] at hexp
    simp only [p1]
    conv_rhs => rw [← hexp]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [z_of_K hI k hw, hcs]
    all_goals rfl
  have hp1add : ∀ a b : Vsp X.dim, p1 (IR I) (a + b) = p1 (IR I) a + p1 (IR I) b := by
    intro a b
    simp only [p1, hzadd, add_smul, Finset.sum_add_distrib]
  have hp2 : ∀ t : Fin (Module.finrank ℝ (IR I)) → ℝ,
      p2 (IR I) (v + ∑ i, t i • ((Ib hI i : IR I) : Vsp X.dim)) = p2 (IR I) v := by
    intro t
    have hmem : ∑ i, t i • ((Ib hI i : IR I) : Vsp X.dim) ∈ IR I :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Ib hI i).2)
    simp only [p2, hp1add, hp1 _ hmem]
    abel
  simp only [zmC]
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
  try dsimp only
  have hv : v + x + ∑ i, t i • ((Ib hI i : IR I) : Vsp X.dim) =
      (v + ∑ i, t i • ((Ib hI i : IR I) : Vsp X.dim)) + x := by
    abel
  rw [hv, zmG_add hI hs hx'.1, hg, hp2 t]
  ring
end ReciprocityTheory.ChartRestriction.G.I2.ZM
