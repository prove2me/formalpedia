-- Prove2me | solution 1 for Formalism.L2.Ker.lc_adjR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:35:33.611834+00:00
-- url     : https://prove2.me/submissions/5c6120b7-e2a5-4915-8cb4-eb88acff6abf

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Theorems.hex_82.hex_ad.Thm_Formalism_L2_Ker_lc_adj
import Theorems.hex_4e.hex_36.Thm_Formalism_L2_Ker_lc_bFac_ne
import Theorems.hex_8b.hex_c3.Thm_Formalism_L2_Ker_lb_map_kapBr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL
open Formalism.BranchingDeterminantCap
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
namespace Formalism.L2.Ker
theorem _root_.solution (F : MvPolynomial (Fin N × Fin N) ℂ) (hF : F ∈ nablaSq ℂ N l) (v : MvPolynomial (Fin n × Fin n) ℂ)
    (hv : v ∈ nablaSq ℂ n s) :
    fockF (brOne ℂ hN l s F) v = (lcA hN l s : ℂ) * fockF F (nmJ hN l (nmB hN l s) v) := by
  have h := lc_adj hN l s F hF v hv
  have hb : ((bFac (fun _ : Unit => nmB hN l s) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast lc_bFac_ne hN l s
  have hk : kapBr ℂ hN l s = ((kapBr ℝ hN l s : ℝ) : ℂ) :=
    (lb_map_kapBr (K := ℝ) (K' := ℂ) Complex.ofRealHom hN l s).symm
  rw [hk] at h
  have e := eq_div_of_mul_eq hb h
  rw [e]
  unfold lcA
  push_cast
  ring
end Formalism.L2.Ker
