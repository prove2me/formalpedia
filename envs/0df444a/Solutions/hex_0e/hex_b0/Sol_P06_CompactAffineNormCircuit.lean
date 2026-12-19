-- Prove2me | solution 1 for P06_CompactAffineNormCircuit
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T18:15:30.006439+00:00
-- url     : https://prove2.me/submissions/3f99d07a-d473-4fc1-bfad-41d792083937

import Definitions.hex_53.hex_6d.Def_P06_CompactAffineNormCircuitModel
import Theorems.hex_7a.hex_35.Thm_P06_AffineNormDescendsToF2

open P06CompactNormCircuit P06CompactNormCircuit.Internal P06TwoTreeCircuit
  P06AffineCoefficient MvPolynomial

/-- The normalized basis is selected noncomputably; this theorem does not claim
uniform algorithmic constructibility. The degree-factor in the circuit bound
is cubic, due to the multiplication-coordinate table. -/
theorem solution
    {E : Type} [Field E] [Finite E] [Algebra (ZMod 2) E] {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) :
    ∃ c : FiniteDAG (Fin n) (ZMod 2),
      MvPolynomial.map (algebraMap (ZMod 2) E)
        (c.eval (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin n) (ZMod 2)) X) =
          P06AffineDescent.normPolynomial b ∧
      c.size ≤ (1 + (n + 1) * (3 + 4 * (n + 1))) *
        (Module.finrank (ZMod 2) E + Module.finrank (ZMod 2) E *
          (3 + 6 * (Module.finrank (ZMod 2) E * Module.finrank (ZMod 2) E))) := by
  refine ⟨affineNormCoordinateCircuit b, ?_, ?_⟩
  · let A : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
      Matrix.of fun i j => (b j) ^ (2 ^ i.val)
    let source := affineProductSource A
    let D := normCoordinates E
    let one := normOneCoordinate E
    let hone : D.basis one = 1 := (normalizedSystem (ZMod 2) E).property
    have hsource : source.eval (algebraMap E (MvPolynomial (Fin n) E)) X =
        P06AffineDescent.normPolynomial b := by
      rw [affineProductSource_polynomial]
      rfl
    have hcoeff : ∀ d : Fin n →₀ ℕ,
        ∃ c : ZMod 2,
          coeff d (source.nodes.run MvPolynomial.C MvPolynomial.X source.output) =
            algebraMap (ZMod 2) E c := by
      intro d
      have hd := (P06_AffineNormDescendsToF2 b).1 d
      rw [← hsource] at hd
      rcases hd with h0 | h1
      · exact ⟨0, by simpa [FiniteDAG.eval, FiniteDAG.evalAt] using h0⟩
      · exact ⟨1, by simpa [FiniteDAG.eval, FiniteDAG.evalAt] using h1⟩
    have hdesc := translateCoordinateProgram_descent D one hone
      source.nodes source.output hcoeff
    change MvPolynomial.map (algebraMap (ZMod 2) E)
      ((affineNormCoordinateCircuit b).eval
        (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin n) (ZMod 2)) X) = _
    simp only [affineNormCoordinateCircuit]
    change MvPolynomial.map (algebraMap (ZMod 2) E)
      ((translateCoordinateProgram D
        (scalarCoordinateInputs D one hone (Fin n)) source.nodes).program.run
          MvPolynomial.C MvPolynomial.X
          ((translateCoordinateProgram D
            (scalarCoordinateInputs D one hone (Fin n)) source.nodes).output source.output one)) = _
    rw [← hsource]
    simpa [FiniteDAG.eval, FiniteDAG.evalAt] using hdesc
  · exact affineNormCoordinateCircuit_size_le b

#print axioms solution
