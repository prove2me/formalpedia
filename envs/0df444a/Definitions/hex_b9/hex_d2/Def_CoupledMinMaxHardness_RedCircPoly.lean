-- Prove2me | Definitions.hex_b9.hex_d2.Def_CoupledMinMaxHardness_RedCircPoly
-- name    : CoupledMinMaxHardness_RedCircPoly
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T04:02:21.323615+00:00
-- url     : https://prove2.me/theorems/b9d20249-01f3-5940-aed1-575e44a7fe69
-- title:
--   Polynomial-time affine and bilinear circuit codes
-- statement:
--   Polynomial-time construction of the affine and bilinear circuits of the library `CoupledMinMaxHardness_RedCirc`, in the Turing-machine model of Bernasconi, Castiglioni, Celli and Farina (arXiv:2411.03248v3, Appendix A, p. 24).
--
--   Let $x$ range over the inputs of a polynomial-time map. Suppose that:
--
--   1. the number of circuit inputs $n(x)$ and of outputs $m(x)$ are computable in polynomial time in unary;
--   2. the coefficients $e_x(k,\ell)$ (given $x$, $k$ and $\ell$ in unary) and the constants $c_x(k)$ are rationals computable in polynomial time.
--
--   Then the binary code of the affine circuit with $k$-th output
--   $$
--   c_x(k) + \sum_{\ell<n(x)} e_x(k,\ell)\, z_\ell
--   $$
--   is computable from $x$ in polynomial time. Likewise, the binary code of the bilinear circuit with single output
--   $$
--   \sum_{i<m(x)} \Big(c^{(1)}_x(i) + \sum_{\ell} e^{(1)}_x(i,\ell)\, z_\ell\Big)\Big(c^{(2)}_x(i) + \sum_{\ell} e^{(2)}_x(i,\ell)\, z_\ell\Big)
--   $$
--   is computable from $x$ in polynomial time.
--
--   These certificates make the instance maps of the reductions computable in polynomial time. Each reduction writes down circuits for an objective $f$, its gradient, or an operator $F$, all affine or bilinear in the point.
--
--   **Formalization Note.** Polynomial time is the `ComputableTidilyInPolyTime` / `ComputableInPolyTime` calculus of complexitylib. Circuits are built at list level (gate tuples of the published codec `CoupledMinMaxHardness_RedCodec`) and identified with `Circ.affCirc` and `Circ.dotCirc` by the bridge lemmas `circOf_affCircL` and `circOf_dotCircL`, together with the congruence lemmas `affCirc_congr` and `dotCirc_congr`.
-- source:
--   Bernasconi, Castiglioni, Celli, Farina, Improved Hardness Results for Min-Max Optimization with Coupled Constraints, arXiv:2411.03248v3, Appendix A p. 24 (Turing model, circuits)

import Definitions.hex_ff.hex_41.Def_CoupledMinMaxHardness_RedCodec
import Definitions.hex_81.hex_37.Def_CoupledMinMaxHardness_RedCirc
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List

/-!
# Polynomial-time construction of affine and bilinear circuits

List-level forms of the circuits `Circ.affCirc` and `Circ.dotCirc` and polynomial-time
certificates (complexitylib calculus) for their binary codes `encCircuit`, as functions of the
dimensions (in unary) and of the coefficients (computed in polynomial time). Used by the
instance maps of the reductions of arXiv:2411.03248v3.
-/

set_option autoImplicit false

namespace CoupledMinMaxHardness.Circ
open CoupledMinMaxHardness.Codec Turing.MultiTapeTM

/-- Encoding of rationals. -/
abbrev ratE : ℚ ↪ List Bool := Encoding.encRat
/-- Encoding of rational lists. -/
abbrev rowE : List ℚ ↪ List Bool := Turing.MultiTapeTM.encList Encoding.encRat

/-! ### List-level circuits -/

/-- Scale/add pairs of an affine block at list level. -/
def stepsL (row : List ℚ) (N ins : ℕ) : List GateT :=
  (List.range ins).flatMap (fun l =>
    [((5 : ℕ), row.getD l 0, l, (0 : ℕ)), ((2 : ℕ), (0 : ℚ), N + 2 * l, N + 2 * l + 1)])

/-- An affine block at list level. -/
def blockL (ins : ℕ) (row : List ℚ) (c : ℚ) (N : ℕ) : List GateT :=
  ((1 : ℕ), c, (0 : ℕ), (0 : ℕ)) :: stepsL row N ins

/-- The input gates at list level. -/
def inputsL (ins : ℕ) : List GateT := (List.range ins).map (fun l => ((0 : ℕ), (0 : ℚ), l, (0 : ℕ)))

/-- The gates of an affine circuit at list level (rows given as lists). -/
def affGatesL (ins m : ℕ) (rowF : ℕ → List ℚ) (cF : ℕ → ℚ) : List GateT :=
  inputsL ins ++ (List.range m).flatMap (fun k => blockL ins (rowF k) (cF k) (ins + k * (2 * ins + 1)))

/-- An affine circuit at list level. -/
def affCircL (ins m : ℕ) (rowF : ℕ → List ℚ) (cF : ℕ → ℚ) : CircL :=
  (affGatesL ins m rowF cF, (List.range m).map (fun k => ins + k * (2 * ins + 1) + 2 * ins))

/-- A bilinear circuit at list level. -/
def dotCircL (ins m : ℕ) (row1 : ℕ → List ℚ) (c1 : ℕ → ℚ) (row2 : ℕ → List ℚ) (c2 : ℕ → ℚ) :
    CircL :=
  (affGatesL ins (m + m) (fun k => if k < m then row1 k else row2 (k - m))
      (fun k => if k < m then c1 k else c2 (k - m)) ++
    (List.range m).map (fun i => ((3 : ℕ), (0 : ℚ), ins + i * (2 * ins + 1) + 2 * ins,
      ins + (m + i) * (2 * ins + 1) + 2 * ins)) ++
    (((1 : ℕ), (0 : ℚ), (0 : ℕ), (0 : ℕ)) :: (List.range m).map (fun i => ((2 : ℕ), (0 : ℚ),
      ins + (m + m) * (2 * ins + 1) + m + i, ins + (m + m) * (2 * ins + 1) + i))),
   [ins + (m + m) * (2 * ins + 1) + m + m])

/-! ### Bridges to `affCirc` and `dotCirc` -/

theorem affSteps_eq (q : ℕ → ℚ) (N t : ℕ) : affSteps q N t =
    (List.range t).flatMap (fun l => [Gate.scale (q l) l, Gate.add (N + 2 * l) (N + 2 * l + 1)]) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [affSteps, ih, List.range_succ, List.flatMap_append]; simp

theorem affGates_eq (ins : ℕ) (M : ℕ → ℕ → ℚ) (c : ℕ → ℚ) (k : ℕ) : affGates ins M c k =
    (List.range ins).map Gate.input ++
      (List.range k).flatMap (fun k => affBlock ins (M k) (c k) (affBase ins k)) := by
  induction k with
  | zero => simp [affGates]
  | succ k ih => rw [affGates, ih, List.range_succ, List.flatMap_append]; simp

theorem affGatesL_map (ins m : ℕ) (rowF : ℕ → List ℚ) (cF : ℕ → ℚ) :
    (affGatesL ins m rowF cF).map gateOf = affGates ins (fun k l => (rowF k).getD l 0) cF m := by
  rw [affGates_eq]
  simp [affGatesL, inputsL, blockL, stepsL, affBlock, affSteps_eq, List.map_flatMap, gateOf,
    affBase, Function.comp_def]

theorem circOf_affCircL (ins m : ℕ) (rowF : ℕ → List ℚ) (cF : ℕ → ℚ) :
    circOf (affCircL ins m rowF cF) = affCirc ins m (fun k l => (rowF k).getD l 0) cF := by
  simp only [circOf, affCircL, affGatesL_map, affCirc]
  congr 1

theorem affSteps_congr (q q' : ℕ → ℚ) (N ins : ℕ) (h : ∀ l < ins, q l = q' l) :
    ∀ t ≤ ins, affSteps q N t = affSteps q' N t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih => intro ht; simp only [affSteps, ih (by omega), h t (by omega)]

theorem affGates_congr (ins m : ℕ) (M M' : ℕ → ℕ → ℚ) (c c' : ℕ → ℚ)
    (hM : ∀ k < m, ∀ l < ins, M k l = M' k l) (hc : ∀ k < m, c k = c' k) :
    ∀ k ≤ m, affGates ins M c k = affGates ins M' c' k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [affGates, affBlock, ih (by omega), hc k (by omega),
      affSteps_congr (M k) (M' k) _ ins (hM k (by omega)) ins le_rfl]

/-- `affCirc` depends only on the coefficients of its outputs and inputs. -/
theorem affCirc_congr (ins m : ℕ) (M M' : ℕ → ℕ → ℚ) (c c' : ℕ → ℚ)
    (hM : ∀ k < m, ∀ l < ins, M k l = M' k l) (hc : ∀ k < m, c k = c' k) :
    affCirc ins m M c = affCirc ins m M' c' := by
  simp only [affCirc, affGates_congr ins m M M' c c' hM hc m le_rfl]

theorem dotMuls_eq (ins m t : ℕ) : dotMuls ins m t =
    (List.range t).map (fun i => Gate.mul (affOut ins i) (affOut ins (m + i))) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [dotMuls, ih, List.range_succ, List.map_append]; rfl

theorem dotSums_eq (P m t : ℕ) : dotSums P m t =
    Gate.const 0 :: (List.range t).map (fun i => Gate.add (P + m + i) (P + i)) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [dotSums, ih, List.range_succ, List.map_append]; rfl

theorem circOf_dotCircL (ins m : ℕ) (row1 : ℕ → List ℚ) (c1 : ℕ → ℚ) (row2 : ℕ → List ℚ)
    (c2 : ℕ → ℚ) :
    circOf (dotCircL ins m row1 c1 row2 c2) =
      dotCirc ins m (fun k l => (row1 k).getD l 0) c1 (fun k l => (row2 k).getD l 0) c2 := by
  simp only [circOf, dotCircL, dotCirc, List.map_append, affGatesL_map, dotMuls_eq, dotSums_eq]
  congr 1
  have h1 : (fun k l => ((if k < m then row1 k else row2 (k - m)).getD l 0)) =
      stack m (fun k l => (row1 k).getD l 0) (fun k l => (row2 k).getD l 0) := by
    funext k l; unfold stack; split_ifs <;> rfl
  have h2 : (fun k => if k < m then c1 k else c2 (k - m)) = stack m c1 c2 := by
    funext k; unfold stack; split_ifs <;> rfl
  rw [h1, h2]
  simp [List.map_map, Function.comp_def, gateOf, affOut, affBase]

theorem dotCirc_congr (ins m : ℕ) (M1 M1' : ℕ → ℕ → ℚ) (c1 c1' : ℕ → ℚ) (M2 M2' : ℕ → ℕ → ℚ)
    (c2 c2' : ℕ → ℚ) (h1 : ∀ k < m, ∀ l < ins, M1 k l = M1' k l) (hc1 : ∀ k < m, c1 k = c1' k)
    (h2 : ∀ k < m, ∀ l < ins, M2 k l = M2' k l) (hc2 : ∀ k < m, c2 k = c2' k) :
    dotCirc ins m M1 c1 M2 c2 = dotCirc ins m M1' c1' M2' c2' := by
  have hM : ∀ k < m + m, ∀ l < ins, stack m M1 M2 k l = stack m M1' M2' k l := by
    intro k hk l hl; unfold stack; split_ifs with h
    · exact h1 k h l hl
    · exact h2 (k - m) (by omega) l hl
  have hc : ∀ k < m + m, stack m c1 c2 k = stack m c1' c2' k := by
    intro k hk; unfold stack; split_ifs with h
    · exact hc1 k h
    · exact hc2 (k - m) (by omega)
  simp only [dotCirc, affGates_congr ins (m + m) _ _ _ _ hM hc (m + m) le_rfl]

/-! ### Polynomial-time certificates -/

theorem blockL_tidy : ComputableTidilyInPolyTime
    (fun q : ((List ℚ × ℚ) × ℕ) × ℕ => blockL q.2 q.1.1.1 q.1.1.2 q.1.2)
    (encPair (encPair (encPair rowE ratE) Turing.MultiTapeTM.encNat) encUnary)
    (Turing.MultiTapeTM.encList gateE) := by
  unfold blockL stepsL gateE
  fun_prop

theorem inputsL_tidy :
    ComputableTidilyInPolyTime inputsL encUnary (Turing.MultiTapeTM.encList gateE) := by
  unfold inputsL gateE
  fun_prop

section
variable {γ : Type} {encIn : γ ↪ List Bool}

attribute [local irreducible] blockL in
theorem perK_tidy {ins : γ → ℕ} {rowF : γ → ℕ → List ℚ} {cF : γ → ℕ → ℚ}
    (hins : ComputableTidilyInPolyTime ins encIn encUnary)
    (hrow : ComputableTidilyInPolyTime (fun q : γ × ℕ => rowF q.1 q.2) (encPair encIn encUnary) rowE)
    (hc : ComputableTidilyInPolyTime (fun q : γ × ℕ => cF q.1 q.2) (encPair encIn encUnary) ratE) :
    ComputableTidilyInPolyTime
      (fun q : γ × ℕ => blockL (ins q.1) (rowF q.1 q.2) (cF q.1 q.2)
        (ins q.1 + q.2 * (2 * ins q.1 + 1)))
      (encPair encIn encUnary) (Turing.MultiTapeTM.encList gateE) := by
  have hU : ComputableTidilyInPolyTime (fun q : γ × ℕ => ins q.1 + q.2 * (2 * ins q.1 + 1))
      (encPair encIn encUnary) encUnary := by fun_prop
  have h3 := ComputableTidilyInPolyTime.unary_to_binary.comp hU
  have h4 : ComputableTidilyInPolyTime (fun q : γ × ℕ => ins q.1) (encPair encIn encUnary)
      encUnary := by fun_prop
  exact blockL_tidy.comp (((hrow.prod hc).prod h3).prod h4)

theorem affGatesL_tidy {ins m : γ → ℕ} {rowF : γ → ℕ → List ℚ} {cF : γ → ℕ → ℚ}
    (hins : ComputableTidilyInPolyTime ins encIn encUnary)
    (hm : ComputableTidilyInPolyTime m encIn encUnary)
    (hrow : ComputableTidilyInPolyTime (fun q : γ × ℕ => rowF q.1 q.2) (encPair encIn encUnary) rowE)
    (hc : ComputableTidilyInPolyTime (fun q : γ × ℕ => cF q.1 q.2) (encPair encIn encUnary) ratE) :
    ComputableTidilyInPolyTime (fun x => affGatesL (ins x) (m x) (rowF x) (cF x)) encIn
      (Turing.MultiTapeTM.encList gateE) := by
  have hlen : ComputableTidilyInPolyTime (fun x => List.range (m x)) encIn
      (Turing.MultiTapeTM.encList encUnary) := ComputableTidilyInPolyTime.range.comp hm
  have hg := ComputableTidilyInPolyTime.flatMapWithInput
    (f := fun (x : γ) (k : ℕ) => blockL (ins x) (rowF x k) (cF x k) (ins x + k * (2 * ins x + 1)))
    hlen (perK_tidy hins hrow hc)
  have hi : ComputableTidilyInPolyTime (fun x => inputsL (ins x)) encIn
      (Turing.MultiTapeTM.encList gateE) := inputsL_tidy.comp hins
  exact ComputableTidilyInPolyTime.listAppend' hi hg

theorem affCircL_tidy {ins m : γ → ℕ} {rowF : γ → ℕ → List ℚ} {cF : γ → ℕ → ℚ}
    (hins : ComputableTidilyInPolyTime ins encIn encUnary)
    (hm : ComputableTidilyInPolyTime m encIn encUnary)
    (hrow : ComputableTidilyInPolyTime (fun q : γ × ℕ => rowF q.1 q.2) (encPair encIn encUnary) rowE)
    (hc : ComputableTidilyInPolyTime (fun q : γ × ℕ => cF q.1 q.2) (encPair encIn encUnary) ratE) :
    ComputableTidilyInPolyTime (fun x => affCircL (ins x) (m x) (rowF x) (cF x)) encIn circE := by
  have ho : ComputableTidilyInPolyTime
      (fun x => (List.range (m x)).map (fun k => ins x + k * (2 * ins x + 1) + 2 * ins x)) encIn
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) := by
    have hU : ComputableTidilyInPolyTime
        (fun q : γ × ℕ => ins q.1 + q.2 * (2 * ins q.1 + 1) + 2 * ins q.1)
        (encPair encIn encUnary) encUnary := by fun_prop
    exact ComputableTidilyInPolyTime.mapWithInput
      (f := fun (x : γ) (k : ℕ) => ins x + k * (2 * ins x + 1) + 2 * ins x)
      (ComputableTidilyInPolyTime.range.comp hm) (ComputableTidilyInPolyTime.unary_to_binary.comp hU)
  exact (affGatesL_tidy hins hm hrow hc).prod ho

/-- The row `(e k 0, …, e k (ins-1))` of a coefficient function, computed in polynomial time. -/
theorem tabRow_tidy {ins : γ → ℕ} {e : γ → ℕ → ℕ → ℚ}
    (hins : ComputableTidilyInPolyTime ins encIn encUnary)
    (he : ComputableTidilyInPolyTime (fun q : (γ × ℕ) × ℕ => e q.1.1 q.1.2 q.2)
      (encPair (encPair encIn encUnary) encUnary) ratE) :
    ComputableTidilyInPolyTime (fun q : γ × ℕ => (List.range (ins q.1)).map (e q.1 q.2))
      (encPair encIn encUnary) rowE := by
  have hl : ComputableTidilyInPolyTime (fun q : γ × ℕ => List.range (ins q.1))
      (encPair encIn encUnary) (Turing.MultiTapeTM.encList encUnary) := by fun_prop
  exact ComputableTidilyInPolyTime.mapWithInput (f := fun (q : γ × ℕ) (l : ℕ) => e q.1 q.2 l) hl he

theorem getD_range_map (n l : ℕ) (f : ℕ → ℚ) (hl : l < n) :
    ((List.range n).map f).getD l 0 = f l := by
  simp [List.getD_eq_getElem?_getD, hl]

/-- **Polynomial-time affine circuits.** If the number of inputs and outputs are computed in
unary and the coefficients `e x k l` and constants `c x k` in polynomial time, then the code of the
affine circuit `affCirc (ins x) (m x) (e x) (c x)` is computed in polynomial time. -/
theorem encAffCirc_tidy {ins m : γ → ℕ} {e : γ → ℕ → ℕ → ℚ} {c : γ → ℕ → ℚ}
    (hins : ComputableTidilyInPolyTime ins encIn encUnary)
    (hm : ComputableTidilyInPolyTime m encIn encUnary)
    (he : ComputableTidilyInPolyTime (fun q : (γ × ℕ) × ℕ => e q.1.1 q.1.2 q.2)
      (encPair (encPair encIn encUnary) encUnary) ratE)
    (hc : ComputableTidilyInPolyTime (fun q : γ × ℕ => c q.1 q.2) (encPair encIn encUnary) ratE) :
    ComputableTidilyInPolyTime (fun x => CoupledMinMaxHardness.encCircuit
      (affCirc (ins x) (m x) (e x) (c x))) encIn encBits := by
  have heq : (fun x => CoupledMinMaxHardness.encCircuit (affCirc (ins x) (m x) (e x) (c x))) =
      fun x => encCircuitL (affCircL (ins x) (m x) (fun k => (List.range (ins x)).map (e x k))
        (c x)) := by
    funext x
    rw [← encCircuit_circOf, circOf_affCircL]
    congr 1
    exact affCirc_congr _ _ _ _ _ _ (fun k _ l hl => (getD_range_map _ _ _ hl).symm)
      (fun _ _ => rfl)
  rw [heq]
  exact encCircuitL_tidy.comp (affCircL_tidy hins hm (tabRow_tidy hins he) hc)

theorem encAffCirc_poly {ins m : γ → ℕ} {e : γ → ℕ → ℕ → ℚ} {c : γ → ℕ → ℚ}
    (hins : ComputableTidilyInPolyTime ins encIn encUnary)
    (hm : ComputableTidilyInPolyTime m encIn encUnary)
    (he : ComputableTidilyInPolyTime (fun q : (γ × ℕ) × ℕ => e q.1.1 q.1.2 q.2)
      (encPair (encPair encIn encUnary) encUnary) ratE)
    (hc : ComputableTidilyInPolyTime (fun q : γ × ℕ => c q.1 q.2) (encPair encIn encUnary) ratE) :
    ComputableInPolyTime (fun x => CoupledMinMaxHardness.encCircuit
      (affCirc (ins x) (m x) (e x) (c x))) encIn encBits :=
  .of_tidy (encAffCirc_tidy hins hm he hc)

theorem dotCircL_tidy {ins m : γ → ℕ} {row1 row2 : γ → ℕ → List ℚ} {c1 c2 : γ → ℕ → ℚ}
    (hins : ComputableTidilyInPolyTime ins encIn encUnary)
    (hm : ComputableTidilyInPolyTime m encIn encUnary)
    (hrow1 : ComputableTidilyInPolyTime (fun q : γ × ℕ => row1 q.1 q.2) (encPair encIn encUnary) rowE)
    (hc1 : ComputableTidilyInPolyTime (fun q : γ × ℕ => c1 q.1 q.2) (encPair encIn encUnary) ratE)
    (hrow2 : ComputableTidilyInPolyTime (fun q : γ × ℕ => row2 q.1 q.2) (encPair encIn encUnary) rowE)
    (hc2 : ComputableTidilyInPolyTime (fun q : γ × ℕ => c2 q.1 q.2) (encPair encIn encUnary) ratE) :
    ComputableTidilyInPolyTime (fun x => dotCircL (ins x) (m x) (row1 x) (c1 x) (row2 x) (c2 x))
      encIn circE := by
  have hmm : ComputableTidilyInPolyTime (fun x => m x + m x) encIn encUnary := by fun_prop
  have hlt : ComputableTidilyInPolyTime (fun q : γ × ℕ => decide (q.2 < m q.1))
      (encPair encIn encUnary) encBool := by fun_prop
  have hsub : ComputableTidilyInPolyTime (fun q : γ × ℕ => (q.1, q.2 - m q.1))
      (encPair encIn encUnary) (encPair encIn encUnary) := by fun_prop
  have hrow : ComputableTidilyInPolyTime
      (fun q : γ × ℕ => if q.2 < m q.1 then row1 q.1 q.2 else row2 q.1 (q.2 - m q.1))
      (encPair encIn encUnary) rowE :=
    ComputableTidilyInPolyTime.ite_decide hlt hrow1 (hrow2.comp hsub)
  have hc : ComputableTidilyInPolyTime
      (fun q : γ × ℕ => if q.2 < m q.1 then c1 q.1 q.2 else c2 q.1 (q.2 - m q.1))
      (encPair encIn encUnary) ratE :=
    ComputableTidilyInPolyTime.ite_decide hlt hc1 (hc2.comp hsub)
  have hA := affGatesL_tidy (rowF := fun x k => if k < m x then row1 x k else row2 x (k - m x))
    (cF := fun x k => if k < m x then c1 x k else c2 x (k - m x)) hins hmm hrow hc
  have hMu : ComputableTidilyInPolyTime (fun x => (List.range (m x)).map (fun i => ((3 : ℕ), (0 : ℚ),
      ins x + i * (2 * ins x + 1) + 2 * ins x, ins x + (m x + i) * (2 * ins x + 1) + 2 * ins x)))
      encIn (Turing.MultiTapeTM.encList gateE) := by
    have ha : ComputableTidilyInPolyTime (fun q : γ × ℕ => ins q.1 + q.2 * (2 * ins q.1 + 1) + 2 * ins q.1)
        (encPair encIn encUnary) encUnary := by fun_prop
    have hb : ComputableTidilyInPolyTime
        (fun q : γ × ℕ => ins q.1 + (m q.1 + q.2) * (2 * ins q.1 + 1) + 2 * ins q.1)
        (encPair encIn encUnary) encUnary := by fun_prop
    have ha' := ComputableTidilyInPolyTime.unary_to_binary.comp ha
    have hb' := ComputableTidilyInPolyTime.unary_to_binary.comp hb
    have hg : ComputableTidilyInPolyTime (fun q : γ × ℕ => ((3 : ℕ), (0 : ℚ),
        ins q.1 + q.2 * (2 * ins q.1 + 1) + 2 * ins q.1,
        ins q.1 + (m q.1 + q.2) * (2 * ins q.1 + 1) + 2 * ins q.1))
        (encPair encIn encUnary) gateE := by
      unfold gateE
      exact (ComputableTidilyInPolyTime.const 3).prod
        ((ComputableTidilyInPolyTime.const 0).prod (ha'.prod hb'))
    exact ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp hm) hg
  have hSu : ComputableTidilyInPolyTime (fun x => ((1 : ℕ), (0 : ℚ), (0 : ℕ), (0 : ℕ)) ::
      (List.range (m x)).map (fun i => ((2 : ℕ), (0 : ℚ),
        ins x + (m x + m x) * (2 * ins x + 1) + m x + i, ins x + (m x + m x) * (2 * ins x + 1) + i)))
      encIn (Turing.MultiTapeTM.encList gateE) := by
    have ha : ComputableTidilyInPolyTime
        (fun q : γ × ℕ => ins q.1 + (m q.1 + m q.1) * (2 * ins q.1 + 1) + m q.1 + q.2)
        (encPair encIn encUnary) encUnary := by fun_prop
    have hb : ComputableTidilyInPolyTime
        (fun q : γ × ℕ => ins q.1 + (m q.1 + m q.1) * (2 * ins q.1 + 1) + q.2)
        (encPair encIn encUnary) encUnary := by fun_prop
    have ha' := ComputableTidilyInPolyTime.unary_to_binary.comp ha
    have hb' := ComputableTidilyInPolyTime.unary_to_binary.comp hb
    have hg : ComputableTidilyInPolyTime (fun q : γ × ℕ => ((2 : ℕ), (0 : ℚ),
        ins q.1 + (m q.1 + m q.1) * (2 * ins q.1 + 1) + m q.1 + q.2,
        ins q.1 + (m q.1 + m q.1) * (2 * ins q.1 + 1) + q.2))
        (encPair encIn encUnary) gateE := by
      unfold gateE
      exact (ComputableTidilyInPolyTime.const 2).prod
        ((ComputableTidilyInPolyTime.const 0).prod (ha'.prod hb'))
    have hl := ComputableTidilyInPolyTime.mapWithInput (f := fun (x : γ) (i : ℕ) => ((2 : ℕ), (0 : ℚ),
        ins x + (m x + m x) * (2 * ins x + 1) + m x + i, ins x + (m x + m x) * (2 * ins x + 1) + i))
      (ComputableTidilyInPolyTime.range.comp hm) hg
    exact ComputableTidilyInPolyTime.cons' (ComputableTidilyInPolyTime.const _) hl
  have hO : ComputableTidilyInPolyTime
      (fun x => [ins x + (m x + m x) * (2 * ins x + 1) + m x + m x]) encIn
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) := by
    have ha : ComputableTidilyInPolyTime
        (fun x => ins x + (m x + m x) * (2 * ins x + 1) + m x + m x) encIn encUnary := by fun_prop
    exact ComputableTidilyInPolyTime.cons' (ComputableTidilyInPolyTime.unary_to_binary.comp ha)
      (ComputableTidilyInPolyTime.const [])
  exact (ComputableTidilyInPolyTime.listAppend' (ComputableTidilyInPolyTime.listAppend' hA hMu) hSu).prod hO

/-- **Polynomial-time bilinear circuits.** The code of
`dotCirc (ins x) (m x) (e₁ x) (c₁ x) (e₂ x) (c₂ x)` is computed in polynomial time when the
dimensions are computed in unary and the coefficients in polynomial time. -/
theorem encDotCirc_tidy {ins m : γ → ℕ} {e1 e2 : γ → ℕ → ℕ → ℚ} {c1 c2 : γ → ℕ → ℚ}
    (hins : ComputableTidilyInPolyTime ins encIn encUnary)
    (hm : ComputableTidilyInPolyTime m encIn encUnary)
    (he1 : ComputableTidilyInPolyTime (fun q : (γ × ℕ) × ℕ => e1 q.1.1 q.1.2 q.2)
      (encPair (encPair encIn encUnary) encUnary) ratE)
    (hc1 : ComputableTidilyInPolyTime (fun q : γ × ℕ => c1 q.1 q.2) (encPair encIn encUnary) ratE)
    (he2 : ComputableTidilyInPolyTime (fun q : (γ × ℕ) × ℕ => e2 q.1.1 q.1.2 q.2)
      (encPair (encPair encIn encUnary) encUnary) ratE)
    (hc2 : ComputableTidilyInPolyTime (fun q : γ × ℕ => c2 q.1 q.2) (encPair encIn encUnary) ratE) :
    ComputableTidilyInPolyTime (fun x => CoupledMinMaxHardness.encCircuit
      (dotCirc (ins x) (m x) (e1 x) (c1 x) (e2 x) (c2 x))) encIn encBits := by
  have heq : (fun x => CoupledMinMaxHardness.encCircuit
      (dotCirc (ins x) (m x) (e1 x) (c1 x) (e2 x) (c2 x))) =
      fun x => encCircuitL (dotCircL (ins x) (m x) (fun k => (List.range (ins x)).map (e1 x k))
        (c1 x) (fun k => (List.range (ins x)).map (e2 x k)) (c2 x)) := by
    funext x
    rw [← encCircuit_circOf, circOf_dotCircL]
    congr 1
    exact dotCirc_congr _ _ _ _ _ _ _ _ _ _ (fun k _ l hl => (getD_range_map _ _ _ hl).symm)
      (fun _ _ => rfl) (fun k _ l hl => (getD_range_map _ _ _ hl).symm) (fun _ _ => rfl)
  rw [heq]
  exact encCircuitL_tidy.comp
    (dotCircL_tidy hins hm (tabRow_tidy hins he1) hc1 (tabRow_tidy hins he2) hc2)

theorem encDotCirc_poly {ins m : γ → ℕ} {e1 e2 : γ → ℕ → ℕ → ℚ} {c1 c2 : γ → ℕ → ℚ}
    (hins : ComputableTidilyInPolyTime ins encIn encUnary)
    (hm : ComputableTidilyInPolyTime m encIn encUnary)
    (he1 : ComputableTidilyInPolyTime (fun q : (γ × ℕ) × ℕ => e1 q.1.1 q.1.2 q.2)
      (encPair (encPair encIn encUnary) encUnary) ratE)
    (hc1 : ComputableTidilyInPolyTime (fun q : γ × ℕ => c1 q.1 q.2) (encPair encIn encUnary) ratE)
    (he2 : ComputableTidilyInPolyTime (fun q : (γ × ℕ) × ℕ => e2 q.1.1 q.1.2 q.2)
      (encPair (encPair encIn encUnary) encUnary) ratE)
    (hc2 : ComputableTidilyInPolyTime (fun q : γ × ℕ => c2 q.1 q.2) (encPair encIn encUnary) ratE) :
    ComputableInPolyTime (fun x => CoupledMinMaxHardness.encCircuit
      (dotCirc (ins x) (m x) (e1 x) (c1 x) (e2 x) (c2 x))) encIn encBits :=
  .of_tidy (encDotCirc_tidy hins hm he1 hc1 he2 hc2)

end

end CoupledMinMaxHardness.Circ


