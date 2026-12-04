-- Prove2me | solution 1 for TwoEchelonVRP.theorem_2_inequality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:14:17.943922+00:00
-- url     : https://prove2.me/submissions/edd72483-e866-4239-bc59-2086b0c8a3eb

import Mathlib
import Definitions.hex_1b.hex_31.Def_TwoEchelonVRP_Instance
import Definitions.hex_a5.hex_53.Def_TwoEchelonVRP_zLF
import Definitions.hex_61.hex_04.Def_TwoEchelonVRP_rfSup
import Theorems.hex_cc.hex_0c.Thm_TwoEchelonVRP_theorem_2
namespace TwoEchelonVRP

/-- **Theorem 2, the inequality: the best RF bound is at least the LP-relaxation bound.**
Baldacci et al., *An Exact Algorithm for the Two-Echelon Capacitated Vehicle Routing Problem*,
Operations Research 61(2) (2013) 298–314, §3.1, Theorem 2, p. 301: "The relation
max_{β,λ,μ}{z(RF(β, λ, μ))} ≥ z(LF) holds".

For every 2E-CVRP instance, `z(LF) ≤ sup { z(RF(β, λ, μ)) : (β, λ, μ) admissible }`.

**Formalization Note.** Clause (a) of `theorem_2`. All values are `EReal`: `z(LF) = +∞` when LF is
infeasible, and the supremum is taken in `EReal`. The inequality is stated for every instance,
feasible or not. Attainment of the maximum is `theorem_2_max_attained`. -/
theorem _root_.solution {ns nc : ℕ} (I : Instance ns nc) : zLF I ≤ rfSup I := by
  first
  | exact ((TwoEchelonVRP.theorem_2).1 _ _ I)
  | (intros; exact ((TwoEchelonVRP.theorem_2).1 _ _ I))
  | (apply TwoEchelonVRP.theorem_2 <;> first | assumption | infer_instance)

end TwoEchelonVRP
