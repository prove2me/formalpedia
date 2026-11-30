-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt.cv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:44:29.314907+00:00
-- url     : https://prove2.me/submissions/3bef343d-c14a-444b-9de0-161d1cedf3d3

import Mathlib
import Definitions.hex_7f.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_CvZeroTerm
import Theorems.hex_1f.hex_73.Thm_Formalism_MainNotions_N_Ln03_Pf_ConvolutionAlt_cv_eq_sum
import Theorems.hex_56.hex_b7.Thm_Formalism_MainNotions_N_Ln03_Pf_ConvolutionAlt_cv_low

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt
open PowerSeries
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
namespace Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt
theorem _root_.solution (f f' : PowerSeries R) (g : ℤ → M) (m : ℤ) (hg : ∀ k < m, g k = 0) (k : ℤ) :
    cv (f * f') g k = cv f (cv f' g) k := by
  obtain ⟨N, hN⟩ := exists_nat_gt (k - m)
  have hc : ∀ j < m, cv f' g j = 0 := fun j hj => cv_low f' g m hg j hj
  rw [cv_eq_sum (f * f') g m hg k N hN, cv_eq_sum f (cv f' g) m hc k N hN]
  have inner : ∀ a ∈ Finset.range N, coeff a f • cv f' g (k - a) =
      ∑ b ∈ Finset.range (N - a), coeff a f • coeff b f' • g (k - a - b) := by
    intro a _
    rw [cv_eq_sum f' g m hg (k - a) N (by omega), Finset.smul_sum]
    symm
    apply Finset.sum_subset (fun x hx => Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hx) (Nat.sub_le N a)))
    intro b _ hb
    rw [Finset.mem_range] at hb
    rw [hg (k - a - b) (by omega), smul_zero, smul_zero]
  calc ∑ j ∈ Finset.range N, coeff j (f * f') • g (k - j)
      = ∑ j ∈ Finset.range N, ∑ a ∈ Finset.range (j + 1),
          coeff a f • coeff (j - a) f' • g (k - a - ((j - a : ℕ) : ℤ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [PowerSeries.coeff_mul, Finset.sum_smul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => (coeff a f * coeff b f') • g (k - j)) j]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' := Finset.mem_range.mp ha
        rw [mul_smul, show k - (a : ℤ) - ((j - a : ℕ) : ℤ) = k - j by omega]
    _ = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range (N - a),
          coeff a f • coeff b f' • g (k - a - b) :=
        Finset.sum_range_diag_flip N (fun a b => coeff a f • coeff b f' • g (k - a - b))
    _ = ∑ a ∈ Finset.range N, coeff a f • cv f' g (k - a) :=
        (Finset.sum_congr rfl inner).symm
end Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt
