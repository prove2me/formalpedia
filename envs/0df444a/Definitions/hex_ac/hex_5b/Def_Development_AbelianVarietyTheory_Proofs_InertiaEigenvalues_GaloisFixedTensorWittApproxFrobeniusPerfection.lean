-- Prove2me | Definitions.hex_ac.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedTensorWittApproxFrobeniusPerfection
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedTensorWittApproxFrobeniusPerfection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:13:44.512703+00:00
-- url     : https://prove2.me/theorems/ac5b773f-020b-5852-a7f4-a2beb5dc1ee6
-- title:
--   Galois Fixed Tensor Witt Approx Frobenius Perfection
-- statement:
--   Definitions and structural lemmas for Galois Fixed Tensor Witt Approx Frobenius Perfection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisFixedTensorWittApproxFrobeniusPerfection.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fe.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleEmbeddingFrobeniusGaloisCompatStatement
import Definitions.hex_11.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltInvariantApproxByEpsilonRootsClosureStatement
import Definitions.hex_ac.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerEpsilonRootsMemFrobeniusPerfectionModStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Decompl
open scoped TensorProduct
namespace GlobalTheory.DecomplDense
section Perf
variable {E R : Type} [CommRing E] [CommRing R] (ι : E →+* R) (φ : R →+* R) (p : ℕ)
def InPerf (x : R) : Prop := ∃ (n : ℕ) (e : E) (r : R), φ^[n] x = ι e + (p : R) * r
variable {ι φ p}
end Perf
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.DecomplDense


