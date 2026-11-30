-- Prove2me | Definitions.hex_10.hex_46.Def_APSCounting893_Main_WeightedParameterCircuitBuilder
-- name    : APSCounting893_Main_WeightedParameterCircuitBuilder
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T16:56:14.718779+00:00
-- url     : https://prove2.me/theorems/10468352-b25b-589c-bb73-297474f47672
-- title:
--   A shared circuit for weighted algebraic-parameter constraints
-- statement:
--   Let C be a rational arithmetic circuit in r variables with m outputs, let c be a dense rational coefficient list, select an input coordinate j, and let E be a natural exponent. The weighted circuit is built to represent
--   $$
--   x\longmapsto\left(F(x),\ g(x_j),\ (g(x_j)x_i^E)_{i=1}^r\right),
--   $$
--   where g is the polynomial given by c.
--
--   First expose C's input coordinates as additional outputs. Construct a sparse output map that retains the m original outputs, evaluates g on the selected input, and appends every weighted input power. Compile that map by the existing shared sparse compiler and compose it with the input-exposing circuit.
--
--   The sparse monomial exponents add the parameter power and the weighted-coordinate power, including when both refer to the same coordinate. The canonical coefficient-list utility records every coefficient through the polynomial's natural degree. Correctness, APS equivalence and polynomial-time encoding are separate theorems.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, coefficient-field extension, and Theorem 3.11, printed p. 13. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is a shared-circuit implementation of the derived weighted coefficient-lifting reduction, whose APS equivalence is proved separately; no claim that the source literally gives these circuit constructors is made.

import Definitions.hex_77.hex_04.Def_APSCounting893_Main_CoefficientLiftCircuitBuilder
import Definitions.hex_de.hex_d2.Def_APSCounting893_Main_CircuitInputOutputs
set_option autoImplicit false
namespace APSCounting893.Main
/-- A dense polynomial coefficient list, with its canonical final nonzero position. -/
noncomputable def polynomialCoordinateList (f : Polynomial ℚ) : List ℚ :=
  (List.range (f.natDegree+1)).map f.coeff
def weightedPowerBasisSparse {r : ℕ} (cs : List ℚ) (j i : Fin r) (E : ℕ) :
    List (SparseTerm r) :=
  List.ofFn fun k : Fin cs.length =>
    ⟨[cs[k]],fun v => (if v=j then k.val else 0)+(if v=i then E else 0)⟩
/-- A sparse output map on a tuple consisting of original outputs and original inputs. -/
def weightedOutputSparse (m r : ℕ) (cs : List ℚ) (j : Fin r) (E : ℕ) :
    SparseSystem (m+r) :=
  List.ofFn (Fin.addCases
    (fun k : Fin m =>
      [{coefficient := [1],exponent := fun v => if v=Fin.castAdd r k then 1 else 0}])
    (Fin.addCases
      (fun _ : Fin 1 => powerBasisSparse cs (Fin.natAdd m j))
      (fun i : Fin r => weightedPowerBasisSparse cs (Fin.natAdd m j) (Fin.natAdd m i) E)))
@[simp] lemma weighted_output_sparse_length (m r : ℕ) (cs : List ℚ) (j : Fin r) (E : ℕ) :
    (weightedOutputSparse m r cs j E).length=m+(1+r) := List.length_ofFn ..
/-- Compile all weighted parameter outputs by sparse compilation and circuit composition. -/
def weightedParameterCircuit {r : ℕ} (C : ArithmeticCircuit r)
    (cs : List ℚ) (j : Fin r) (E : ℕ) : ArithmeticCircuit r :=
  composeCircuit (sparseToArithmeticCircuit (weightedOutputSparse C.outputs.length r cs j E))
    (circuitWithInputOutputs C)
end APSCounting893.Main


