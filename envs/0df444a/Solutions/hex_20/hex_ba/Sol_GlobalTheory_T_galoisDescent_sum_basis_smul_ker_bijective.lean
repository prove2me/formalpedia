-- Prove2me | solution 1 for GlobalTheory.T.galoisDescent_sum_basis_smul_ker_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:10:53.106432+00:00
-- url     : https://prove2.me/submissions/4e768d62-4286-4674-ad2e-b1d2345a97af

import Mathlib
import Definitions.hex_bf.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentSemilinearBijective
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentSemilinearBijectiveStatement
import Theorems.hex_70.hex_04.Thm_GlobalTheory_Shin_galoisDescent_semilinear_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F'] (s : F' ≃ₐ[F] F'), (∀ t : F' ≃ₐ[F] F', t ∈ Subgroup.zpowers s) → ∀ (V : Type) [AddCommGroup V] [Module F' V] [Module F V] [IsScalarTower F F' V] (T : Module.End F V), (∀ (c : F') (v : V), T (c • v) = s c • T v) → T ^ Module.finrank F F' = 1 → ∀ (ι : Type) [Fintype ι] (b : Module.Basis ι F F'), Function.Bijective (fun v : ι → LinearMap.ker (T - 1) => ∑ i, b i • (v i : V)) := by
  first | (exact @GlobalTheory.Shin.galoisDescent_semilinear_bijective) | (exact GlobalTheory.Shin.galoisDescent_semilinear_bijective) | (intros; apply GlobalTheory.Shin.galoisDescent_semilinear_bijective  <;> assumption)
end _root_.GlobalTheory.T
