-- Prove2me | Definitions.hex_40.hex_e3.Def_ConstOverheadCompile_Main_Supplement_HalvingQuery
-- name    : ConstOverheadCompile_Main_Supplement_HalvingQuery
-- status  : Definition
-- author  : @Robin Kothari
-- created : 2026-12-06T20:40:41.527692+00:00
-- url     : https://prove2.me/theorems/40e33dee-9cb7-5545-b9a0-912a358f1bd5
-- title:
--   Appendix B — phase-halving circuits with a separate rotation oracle
-- statement:
--   A finite adaptive circuit uses Clifford generators, paid T gates, and a tagged call to a supplied $R(2\theta)$ rotation. The same template can be run for every real $\theta$. Its branch budget specifies an exact number of oracle calls and an upper bound on paid T gates. Tagging the operation also handles an oracle rotation that happens to equal T. The channel comparison keeps the fourth, initially clean, wire as an output and allows an arbitrary reference system.
-- source:
--   Zhang, Tan, Kothari, Gosset and Gidney, Quantum circuit compilation with constant overhead, STOC 2027 submission 397. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/397.pdf Appendix B, Fig. 1 and Eq. (71), pp. 17–18.

import Mathlib
import Definitions.hex_77.hex_8f.Def_ConstOverheadCompile_Main_Gadgets
import Definitions.hex_d5.hex_8b.Def_ConstOverheadCompile_Main_Supplement_TCount

namespace ConstOverheadCompile.Main.Supplement
open QAlgorithms ConstOverheadCompile.Main

/-- Typed calls distinguish the single supplied rotation from the paid T gates even at
angles for which these have the same matrix. Measurement nodes include classical feed-forward. -/
inductive HalvingQuery (n : ℕ) where
  | stop : HalvingQuery n
  | gate (g : GateApp CliffordTS n) (rest : HalvingQuery n) : HalvingQuery n
  | oracle (wire : Fin n) (rest : HalvingQuery n) : HalvingQuery n
  | measure (wire : Fin n) (rest : Bool → HalvingQuery n) : HalvingQuery n

namespace HalvingQuery
variable {n : ℕ}

open Classical in
/-- On each branch require exactly q oracle calls and at most t paid T gates. -/
def budget : HalvingQuery n → ℕ → ℕ → Prop
  | .stop, q, _ => q = 0
  | .gate g rest, q, t =>
    if g.gate = tGate then 0 < t ∧ budget rest q (t - 1) else budget rest q t
  | .oracle _ rest, q, t => 0 < q ∧ budget rest (q - 1) t
  | .measure _ rest, q, t => ∀ b, budget (rest b) q t

noncomputable def run (θ : ℝ) : HalvingQuery n → AdaptiveCircuit Set.univ n
  | .stop => .done
  | .gate g k => .gate ⟨g.gate, Set.mem_univ _, g.wires⟩ (run θ k)
  | .oracle j k => .gate (app1 (rot (2 * θ)) (Set.mem_univ _) j) (run θ k)
  | .measure j k => .measure j (fun b => run θ (k b))

end HalvingQuery

/-- Embed the published unitary gate list into the published adaptive-circuit semantics. -/
def asAdaptive {S : Set Gate} {n : ℕ} (c : Circuit S n) : AdaptiveCircuit S n :=
  c.foldr AdaptiveCircuit.gate AdaptiveCircuit.done

/-- Tensor a referenced data input with one clean final qubit, retaining that qubit as an
output. This lets the gadget statement check its reset, even with other clean scratch wires. -/
def zeroLast {m n : ℕ} (ρ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ) :
    Matrix (Fin m × Qubits (n + 1)) (Fin m × Qubits (n + 1)) ℂ :=
  Matrix.of fun x y =>
    if x.2 (Fin.last n) = false ∧ y.2 (Fin.last n) = false then
      ρ (x.1, fun i => x.2 i.castSucc) (y.1, fun i => y.2 i.castSucc)
    else 0

end ConstOverheadCompile.Main.Supplement


