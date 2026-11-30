-- Prove2me | Definitions.hex_5d.hex_fd.Def_CityLWE_SearchExperiment
-- name    : CityLWE_SearchExperiment
-- status  : Definition
-- author  : @axhoover
-- created : 2026-11-27T19:14:31.77772+00:00
-- url     : https://prove2.me/theorems/5dfd9d6e-4a87-44fc-9155-37a09cbba997
-- title:
--   Search LWE with exact-secret recovery
-- statement:
--   Sample a uniform matrix, a single uniform secret, and independent errors from a specified modular law. Run a valid uniform probabilistic polynomial-time machine on the security parameter and the public transcript. Recovery requires its output string to equal the canonical encoding of the secret. Search hardness requires negligible recovery probability for every such machine and every unary polynomial-time sample schedule. The final predicate gives the existential prime-modulus discrete-Gaussian parameter regime from Cryptology City, with eventual noise inequalities. A City width of $s$ is converted to the platform scale $s/\sqrt{2\pi}$.
-- source:
--   Cryptology City, Learning with errors, Assumption and Search LWE. https://cryptology.city/Assumptions/learning-with-errors

import Definitions.hex_3b.hex_11.Def_PPSLattice_LWEHard

set_option autoImplicit false
open scoped BigOperators
open QAlgorithms.Complexity PPSLattice

namespace CityLWE

abbrev Vec (q d : ℕ) := Fin d → ZMod q

abbrev Mat (q n m : ℕ) := Matrix (Fin n) (Fin m) (ZMod q)

abbrev Transcript (q n m : ℕ) := Mat q n m × Vec q m

def rhs {q n m : ℕ} (A : Mat q n m) (s : Vec q n) (e : Vec q m) : Vec q m :=
  fun j => (∑ i, s i * A i j) + e j

noncomputable def joint (q n m : ℕ) (χ : PMF (ZMod q)) :
    PMF (Vec q n × Transcript q n m) :=
  (uniformMat q n m).bind fun A =>
    (iidVec (uniformZq q) n).bind fun s =>
      (iidVec χ m).map fun e => (s, A, rhs A s e)

noncomputable def searchProb (q n m param : ℕ) (χ : PMF (ZMod q))
    (S : RestrictedDec.Adversary) : ℝ :=
  (((joint q n m χ).bind fun witness =>
    let s := witness.1
    let view := witness.2
    let input := BeyondDS.tup [encMat q view.1, encVec q view.2]
    (S.activate param [] input).map fun out =>
      decide (out.2 = encVec q s)) true).toReal

def SearchHard (dim modulus : ℕ → ℕ) (error : (t : ℕ) → PMF (ZMod (modulus t))) : Prop :=
  ∀ m : ℕ → ℕ, PolyTimeOn (fun t : ℕ => encNat t) (fun t => encNat (m t)) →
    ∀ S : RestrictedDec.Adversary, S.Valid →
      NoisyOWMPC.Negligible fun t =>
        searchProb (modulus t) (dim t) (m t) t (error t) S

noncomputable def cityGaussian (q : ℕ) (w : ℝ) : PMF (ZMod q) :=
  dGaussZq q (w / Real.sqrt (2 * Real.pi))

def PrimeGaussianSearchLWE : Prop :=
  ∃ (dim modulus : ℕ → ℕ) (α : ℕ → ℝ) (c : ℝ),
    0 < c ∧
    PolyTimeOn (fun t : ℕ => encNat t) (fun t => encNat (dim t)) ∧
    PolyTimeOn (fun t : ℕ => encNat t) (fun t => encNat (modulus t)) ∧
    (∀ t, (modulus t).Prime) ∧
    (∃ C k : ℕ, ∀ t, modulus t ≤ C * (dim t + 1) ^ k) ∧
    (∃ N : ℕ, ∀ t ≥ N, 0 < dim t ∧
      2 * Real.sqrt (dim t : ℝ) ≤ α t * (modulus t : ℝ) ∧
      α t ≤ (dim t : ℝ) ^ (-c)) ∧
    SearchHard dim modulus (fun t => cityGaussian (modulus t) (α t * (modulus t : ℝ)))

end CityLWE


