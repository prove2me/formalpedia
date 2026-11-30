-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.cyclotomicInvariantsZero_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:19:12.821057+00:00
-- url     : https://prove2.me/submissions/d9e52de0-c3c4-462f-8113-3722a3b1fc68

import Definitions.hex_e5.hex_9d.Def_Formalism_WachLatticeTwists_SandwichH1Classes_ComparisonMatrixIntertwinesEndomorphisms
import Definitions.hex_9d.hex_26.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_LevelOneComputationZero
import Definitions.hex_ba.hex_7a.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_CyclotomicInvariantsZeroStatement
import Theorems.hex_7a.hex_dc.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_Vi_apply
import Theorems.hex_55.hex_90.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_gXI_coe
import Theorems.hex_da.hex_d3.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_gmI_apply
import Theorems.hex_9f.hex_a5.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_htW
import Theorems.hex_91.hex_96.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_interInv
import Theorems.hex_8e.hex_ef.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_ofFun_Mx
import Theorems.hex_00.hex_e2.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_slOfInter
import Theorems.hex_0a.hex_ee.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_t3W
import Theorems.hex_3f.hex_79.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_w_facts
import Theorems.hex_77.hex_0b.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_eigenInj
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
theorem _root_.solution : CyclotomicInvariantsZero := by
  intro ℓ _ R r r₀ M0 h0 S Um Vm U Y Y' F hX hI hY1 hY2 hVm hHT h0U hfix hemb hg0 hUH hUg v hv
  obtain ⟨hval, hm1, hm2, hw2⟩ := w_facts R F
  have hcoc := slOfInter ℓ R.Gg R.OC R.actO r S Um Y Y' F.lnzd hI hY1
  have hMx := ofFun_Mx R.actO Um hcoc
  have hDT : Inter (SL.ofFun R.actO Um) S Y := by
    intro g
    rw [hMx]
    exact hI g
  have hTD := interInv ℓ R.Gg R.OC R.actO r _ _ _ Y' F.lnzd hDT hY1 hY2
  have hT3 := t3W ℓ R.Tt r Vm R.z R.z' R.ϖ R.ϖ₁ R.w 0 F.zz F.ϖϖ hX.1 hX.2 hVm hw2
  have hT3all : ∀ j : ℤ, _ := fun j => t3W ℓ R.Tt r Vm R.z R.z' R.ϖ R.ϖ₁ R.w j F.zz F.ϖϖ hX.1 hX.2
    hVm hw2
  have hHTp := htW ℓ R.Tt r Vm R.w U F.omtf hHT (fun u _ => (hT3all u).1) 0

  set y := v ᵥ* Y' with hy
  have hinv : ∀ g : R.G, (fun k => R.actO (R.p g) (y k)) ᵥ* Um (R.p g) = y := by
    intro g
    have h1 : (fun k => R.actO (R.p g) (v k)) ᵥ* S.Mx (R.p g) = v := by
      have := hv g
      have e : repS R S 0 g v = (fun k => R.actO (R.p g) (v k)) ᵥ*
          ((((R.χ (R.p g)) ^ (0 : ℤ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • S.Mx (R.p g)) := rfl
      rw [e] at this
      simpa using this
    have h2 := hTD (R.p g)
    rw [hMx] at h2
    rw [hy, map_vecMul', Matrix.vecMul_vecMul, h2, ← Matrix.vecMul_vecMul, h1]

  have hcoord : ∀ k, ∃ a : R.Tt.Oi, R.emb a = y k := by
    intro k
    apply hfix
    intro h hh
    have := congrFun (hinv h) k
    rw [hUH h hh, Matrix.vecMul_one] at this
    exact this
  choose a ha using hcoord
  have hrel : ∀ t, ∑ q, R.Tt.g0 (a q) * algebraMap R.Tt.Om R.Tt.Oi (Vm q t) = a t := by
    intro t
    apply hemb
    have := congrFun (hinv R.gg) t
    rw [hUg] at this
    rw [ha t, ← this, map_sum]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, map_mul, ← hg0, ha]
    rfl

  let am : Fin r → R.Tt.Om := fun t => R.Tt.pr (a t)
  have ham : R.Tt.gmI Vm R.w 0 am = am := by
    rw [gmI_apply]
    funext t
    have := congrArg R.Tt.pr (hrel t)
    rw [map_sum] at this
    show ∑ q, R.Tt.Vi Vm R.w 0 t q * R.Tt.pr (a q) = R.Tt.pr (a t)
    rw [← this]
    refine Finset.sum_congr rfl fun q _ => ?_
    have e : R.Tt.pr (R.Tt.g0 (a q) * algebraMap R.Tt.Om R.Tt.Oi (Vm q t)) = Vm q t * R.Tt.pr (a q) := by
      rw [mul_comm, ← Algebra.smul_def, map_smul, R.Tt.pr_comp_g_zero, smul_eq_mul]
    rw [e, Vi_apply]
    simp
  have htf : ∀ x : Fin r → R.Tt.Om, (ℓ : ℤ_[ℓ]) • x = 0 → x = 0 := by
    intro x hx
    funext k
    exact F.omtf _ (congrFun hx k)
  have ham0 : am = 0 := eigenInj ℓ R.w _ hm1 (fun _ => hm2) hval U 0 h0U (Fin r → R.Tt.Om)
    (R.Tt.gmI Vm R.w 0) htf hHTp am ham

  let aX : Fin r → R.Tt.Xm := fun t => ⟨a t, congrFun ham0 t⟩
  have haX : R.Tt.gXI Vm R.w 0 aX = aX := by
    funext t
    apply Subtype.ext
    rw [gXI_coe]
    show ∑ q, R.Tt.Vi Vm R.w 0 t q • R.Tt.g0 (a q) = a t
    rw [← hrel t]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Vi_apply, Algebra.smul_def, mul_comm]
    simp
  have haX0 := hT3.1 aX haX
  have ha0 : ∀ t, a t = 0 := fun t => congrArg (fun z : R.Tt.Xm => (z : R.Tt.Oi)) (congrFun haX0 t)
  have hy0 : y = 0 := by
    funext k
    rw [← ha k, ha0 k, map_zero]
    rfl
  have : (ℓ : R.OC) • v = 0 := by
    have e : (v ᵥ* Y') ᵥ* Y = (ℓ : R.OC) • v := by
      rw [Matrix.vecMul_vecMul, hY2, Matrix.vecMul_smul, Matrix.vecMul_one]
    rw [← e, ← hy, hy0, Matrix.zero_vecMul]
  funext k
  exact F.lnzd _ (congrFun this k)
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
