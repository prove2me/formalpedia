-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.eZ_lt_mul_Qc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:49:32.396478+00:00
-- url     : https://prove2.me/submissions/868346d0-de02-42bc-b607-acfd3776d2ac

import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
import Definitions.hex_f7.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DivMulSubLeDivSubDiv
import Theorems.hex_be.hex_f7.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_Qc_per


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (hX : X.Hyp p K) (la : Fin n' → Fin (r + K) → ℕ) (e : Fin X.F.J → Fin r → ℕ)
    (he : e ∈ X.EE p K la) (j : ℤ) (i : Fin r) : X.eZ e j i < r * X.Qc p K j := by
  have hV := hX.valid
  have hJ : 0 < X.F.J := hV.1
  unfold Dat.eZ
  rw [dif_pos hJ]
  have hmem := Fintype.mem_piFinset.1
    (Fintype.mem_piFinset.1 he ⟨(j % (X.F.J : ℤ)).toNat % X.F.J, Nat.mod_lt _ hJ⟩) i
  rw [Finset.mem_filter, Finset.mem_range] at hmem
  have h0 : (0 : ℤ) ≤ j % (X.F.J : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hJ.ne')
  have h1 : j % (X.F.J : ℤ) < X.F.J := Int.emod_lt_of_pos _ (by exact_mod_cast hJ)
  have hv : ((((j % (X.F.J : ℤ)).toNat % X.F.J : ℕ)) : ℤ) = j % (X.F.J : ℤ) := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hq : X.Qc p K ((((j % (X.F.J : ℤ)).toNat % X.F.J : ℕ)) : ℤ) = X.Qc p K j := by
    rw [hv]
    have e1 : j % (X.F.J : ℤ) + (j / (X.F.J : ℤ)) * X.F.J = j := by
      exact Int.emod_add_ediv_mul j (X.F.J : ℤ)
    have e2 := sum_Qc_per (p := p) (K := K) X hV (j % (X.F.J : ℤ)) (j / (X.F.J : ℤ))
    rw [e1] at e2
    exact e2.symm
  rw [hq] at hmem
  exact hmem.1
end Formalism.MainNotions.SelectionLemmas.Pf
