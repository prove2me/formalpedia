-- Prove2me | Definitions.hex_0b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InBasisIffPointValuesLinearIndependentSpan
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InBasisIffPointValuesLinearIndependentSpan
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T15:51:22.733446+00:00
-- url     : https://prove2.me/theorems/0bdfb481-fd26-46ca-ae4e-e9140e29fa3c
-- title:
--   In Basis Iff Point Values Linear Independent Span
-- statement:
--   Definitions and structural lemmas for In Basis Iff Point Values Linear Independent Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/InBasisIffPointValuesLinearIndependentSpan.lean

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_3c.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DescentStatementPf
import Definitions.hex_6a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GenericSectionsPolynomialDictionaryStatement
import Definitions.hex_5a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IndepSpanRankTransferLargeFieldComplexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps GlobalTheory.Shares
namespace GlobalTheory.Shares.BasisVals
section Abs
variable {K K' V V' Q : Type} [Field K] [Field K'] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K' V']
def SameLin (K K' : Type) {V V' Q : Type} [Field K] [Field K'] [AddCommGroup V] [Module K V] [AddCommGroup V']
    [Module K' V'] (W : Q → Prop) (f : Q → V) (g : Q → V') : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : ι → Q), (∀ i, W (p i)) →
    (LinearIndependent K (fun i => f (p i)) ↔ LinearIndependent K' (fun i => g (p i))) ∧
    ∀ q, W q → (f q ∈ Submodule.span K (Set.range fun i => f (p i)) ↔
      g q ∈ Submodule.span K' (Set.range fun i => g (p i)))
end Abs
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (R : Rdg X)
  (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL) (t : Idx D j N → ℂ)
def secPoly (i : Fin (WeightFamilies.dimY D j + 1)) : MvPolynomial (Idx D j N) X.Forms :=
  ∑ k, MvPolynomial.X (i, k) * MvPolynomial.C (X.inc wL (w k))
theorem pow_mul_mem (u : WeightFamilies.Wt D j) (k : ℕ) (g : ↥(Vw X la N u)) :
    sec X la w 0 ^ k * g ∈ Vw X la N (addL u wL k) := by
  have := sec_pow_mul_mem X la w 0 u 0 k (v := g) (by rw [addL_zero]; exact g.2)
  rwa [zero_add] at this
end GlobalTheory.Shares.BasisVals
namespace GlobalTheory.Shares
open BasisVals
end GlobalTheory.Shares


