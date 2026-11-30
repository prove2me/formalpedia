-- Prove2me | solution 1 for FactorialHypergraph.card_le_rootCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:39:40.817611+00:00
-- url     : https://prove2.me/submissions/1161c6ac-f52e-4cd3-b3cd-3313008cdcb2

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Theorems.hex_57.hex_8f.Thm_FactorialHypergraph_fq_modEq
import Theorems.hex_b5.hex_ee.Thm_FactorialHypergraph_fq_unique_lift


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {p a : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (ha : 1 ≤ a)
    (s : Finset ℕ) (hincong : ∀ i ∈ s, ∀ j ∈ s, i ≡ j [MOD p ^ a] → i = j)
    (hdvd : ∀ i ∈ s, p ^ a ∣ fq i) : s.card ≤ rootCount p := by
  classical
  refine Finset.card_le_card_of_injOn (t := (Finset.range p).filter (fun a => p ∣ fq a))
    (fun i => i % p) ?_ ?_
  · intro i hi
    have hi' : i ∈ s := Finset.mem_coe.mp hi
    have hpi : p ∣ fq i := dvd_trans (dvd_pow_self p (by omega)) (hdvd i hi')
    have hcong : fq (i % p) ≡ fq i [MOD p] := fq_modEq (Nat.mod_modEq i p)
    have h0 : fq i ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).mpr hpi
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range]
    exact ⟨Nat.mod_lt _ hp.pos, (Nat.modEq_zero_iff_dvd).mp (hcong.trans h0)⟩
  · intro i hi j hj hij
    have hi' : i ∈ s := Finset.mem_coe.mp hi
    have hj' : j ∈ s := Finset.mem_coe.mp hj
    have h1 : i ≡ j [MOD p] := hij
    exact hincong i hi' j hj' (fq_unique_lift hp hp5 ha (hdvd i hi') (hdvd j hj') h1)
end FactorialHypergraph
