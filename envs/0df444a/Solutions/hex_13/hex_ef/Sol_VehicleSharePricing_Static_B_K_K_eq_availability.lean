-- Prove2me | solution 1 for VehicleSharePricing.Static.B_K_K_eq_availability
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T19:54:47.357984+00:00
-- url     : https://prove2.me/submissions/1e1b5653-b957-4418-9cf4-20b0bec3dfde

import Definitions.hex_0a.hex_3c.Def_VehicleSharePricing_Static_Availability
import Definitions.hex_1f.hex_f4.Def_VehicleSharePricing_Static_BoundSeq
import Definitions.hex_25.hex_eb.Def_VehicleSharePricing_Static_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_ea.hex_f3.Thm_VehicleSharePricing_Static_eq_5

namespace VehicleSharePricing.Static

/-- Proof of Theorem 2, p. 10: `B^K_K(q^s) = α(K)`. For a quantile policy `q` with balanced
flows that induces a strongly connected network, with `λ/μ` its workload, the last term
`B^K_K(q)` of the bound sequence with `ρ = λ/μ` equals the availability `α(K)` at every
location, for every number of vehicles `K`. -/
theorem _root_.solution {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L]
    (P : Instance L) (q : L → L → ℝ) (hq : IsQuantile P q) (hbal : Balanced P q)
    (hconn : InducesStronglyConnected P q) (r : L → ℝ) (hr : IsTrafficSolution P q r)
    (K : ℕ) (l : L) :
    Bseq (Fintype.card L) (workload P q) K K = availability P q r K l := by
  classical
  have zeroAvailAt (l : L) : availability P q r 0 l = 0 := by
    unfold availability pfBusyProb
    apply Finset.sum_eq_zero
    intro z hz
    obtain ⟨hm,hz⟩ := Finset.mem_filter.mp hz
    have hm' := (Finset.mem_filter.mp hm).1
    have ht := Fintype.mem_piFinset.mp hm' (Sum.inl l)
    have hlt : z (Sum.inl l) < 1 := Finset.mem_range.mp ht
    omega
  have zeroAvail := zeroAvailAt l
  induction K with
  | zero => exact zeroAvail.symm
  | succ K ih =>
    have he := eq_5 P q hq hbal hconn r hr (K+1) (Nat.succ_pos K) l
    rw [Nat.add_sub_cancel] at he
    rw [he,← ih]
    let N := Fintype.card L
    let W := workload P q
    change ((K+1:ℕ):ℝ)/((N:ℝ)+((K+1:ℕ):ℝ)-1+W*(1-Bseq N W (K+1-1) K)) = _
    rw [Nat.add_sub_cancel]
    congr 1
    ring


end VehicleSharePricing.Static
