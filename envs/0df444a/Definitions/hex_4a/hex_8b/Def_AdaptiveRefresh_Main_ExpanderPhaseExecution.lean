-- Prove2me | Definitions.hex_4a.hex_8b.Def_AdaptiveRefresh_Main_ExpanderPhaseExecution
-- name    : AdaptiveRefresh_Main_ExpanderPhaseExecution
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-12T02:12:26.486315+00:00
-- url     : https://prove2.me/theorems/4a8b4889-5f56-5cbd-b441-4ae662225bb8
-- title:
--   Execution of additive phases for decremental expander sparsification
-- statement:
--   A completed snapshot either contains exactly the live graph or carries an additive error guarantee relative to the starting maximum degree of a phase that has retained at least half its edges. The execution obligation includes the adaptive failure probability, support, termination or loss of the input promise, and all charged bounds.
-- source:
--   Auxiliary phase construction for https://arxiv.org/pdf/2612.15095#page=7

import Definitions.hex_33.hex_9f.Def_AdaptiveRefresh_Main_ReductionSpecification

set_option autoImplicit false
open Matrix MeasureTheory SpectralSparsify.Sampling WeightedSpectralSketch.LowerBound
open scoped BigOperators

namespace AdaptiveRefresh.Main.Reduction

noncomputable def phaseAccuracy (D q : ℕ) (scale eps : ℝ) : ℝ :=
  eps / ((D : ℝ) * scale ^ (8 + 2 * q))

def ExpanderPhaseFrame (n : ℕ) (phi rho eta : ℝ) (frame : Snapshot) : Prop :=
  ValidGraph n frame.G ∧ (frame.H.Perm frame.G ∨
    ∃ birth : Graph, ValidGraph n birth ∧ ExpanderInputs n phi rho birth ∧
      ExpanderInputs n phi rho frame.G ∧ frame.G.Sublist birth ∧
      birth.length ≤ 2 * frame.G.length ∧ 0 ≤ initialMaxDegree n birth ∧
      opNorm (laplacian n frame.H - laplacian n frame.G) ≤ eta * initialMaxDegree n birth)

noncomputable def SuccessfulExpanderPhases (P : OnlineProgram) (B : ResourceBounds)
    (n m T : ℕ) (eps phi rho eta : ℝ) (G : Graph) (S : Strategy) (tape : ℕ → ℝ) : Prop :=
  ∃ k : ℕ,
    let state := interaction P n m 0 T eps G true S tape k
    (state.done = true ∨ ¬ ExpanderInputs n phi rho state.G) ∧
    ∃ first rest, state.outputs = first :: rest ∧
      (first.work : ℝ) ≤ initBudget B n m eps ∧
      ∀ j (o : Snapshot), state.outputs[j]? = some o →
        ReweightedSubgraph n o.G o.H ∧ ExpanderPhaseFrame n phi rho eta o ∧
        (o.H.length : ℝ) ≤ sizeBudget B n m eps ∧
        (o.work : ℝ) - first.work ≤ updateBudget B m j eps

noncomputable def PhasedAdditiveExecution : Prop :=
  ∀ (h : ℕ) (c K R : ℝ) (q : ℕ), 0 < c → 1 ≤ K → 1 ≤ R →
    ∃ (D : ℕ) (P : OnlineProgram) (B : ResourceBounds),
      4 * K ^ 2 * R ^ 2 ≤ (D : ℝ) ∧ PositiveBounds B ∧
      ∀ (n m T : ℕ) (eps : ℝ) (G : Graph) (S : Strategy),
        let phi := (K * logCapacity m ^ 4)⁻¹
        let rho := R * logCapacity m ^ q
        let eta := phaseAccuracy D q (2 + ((max 2 m).log2 : ℝ)) eps
        0 < eps → eps < 1 / 2 → ValidGraph n G → G.length ≤ m →
        ExpanderInputs n phi rho G → T ≤ (n + m + 2) ^ h → Measurable S →
        successLowerBound m c ≤ continuousTapeLaw
          {ω | SuccessfulExpanderPhases P B n m T eps phi rho eta G S ω}

end AdaptiveRefresh.Main.Reduction


