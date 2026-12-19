-- Prove2me | Definitions.hex_62.hex_0d.Def_CVQKD_Invariant_PairAlgebra
-- name    : CVQKD_Invariant_PairAlgebra
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:23.936758+00:00
-- url     : https://prove2.me/theorems/620d3c9a-ae24-5ecc-832f-82522fc54bbc
-- title:
--   CVQKD definitions for Invariant / PairAlgebra
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Invariant.PairAlgebra` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `PairIndex`, `pairEmbedding`, `pairEmbedding_monomial`, `pairRetraction` (4 declarations in total).
--
--   Mathematically, these definitions belong to the unitary and symplectic invariance lemmas on multi-mode bosonic spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Invariant.PairAlgebra` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/PairAlgebra.lean#L12-L53

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.MvPolynomial.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial

abbrev PairIndex := Fin 2 × Fin 2

/-- The actual four contractions, with no quotient or altered inner product. -/
def pairEmbedding (n : ℕ) : MvPolynomial PairIndex ℂ →ₐ[ℂ]
    MvPolynomial (PhysicalModes n) ℂ :=
  aeval (fun ij => pairPolynomial n ij.1 ij.2)

/-- The section C=(I₂,0) and D=(M,0), as a polynomial substitution. -/
def pairRetraction (n : ℕ) : MvPolynomial (PhysicalModes n) ℂ →ₐ[ℂ]
    MvPolynomial PairIndex ℂ :=
  aeval (Sum.elim (fun ri => if ri.1.val = ri.2.val then 1 else 0)
    (fun rj => if h : rj.1.val < 2 then X (⟨rj.1.val, h⟩, rj.2) else 0))

theorem pairEmbedding_monomial (n : ℕ) (m : PairMultiplicity) :
    pairEmbedding n (monomial (Finsupp.equivFunOnFinite.symm m) 1) =
      ∏ ij : PairIndex, pairPolynomial n ij.1 ij.2 ^ m ij := by
  simp only [pairEmbedding, aeval_monomial, map_one, one_mul]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

end CVQKD.Invariant


