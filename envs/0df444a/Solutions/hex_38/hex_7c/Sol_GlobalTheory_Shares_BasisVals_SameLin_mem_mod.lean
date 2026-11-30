-- Prove2me | solution 1 for GlobalTheory.Shares.BasisVals.SameLin.mem_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:18:18.616465+00:00
-- url     : https://prove2.me/submissions/f50f9fdf-637c-4aef-b62b-b7983bf089dd

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_3c.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DescentStatementPf
import Definitions.hex_6a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GenericSectionsPolynomialDictionaryStatement
import Definitions.hex_5a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IndepSpanRankTransferLargeFieldComplexStatement
import Definitions.hex_0b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InBasisIffPointValuesLinearIndependentSpan
import Theorems.hex_65.hex_90.Thm_GlobalTheory_Shares_BasisVals_sub_mem_iff
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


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
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.BasisVals
variable {K K' V V' Q : Type} [Field K] [Field K'] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K' V']
namespace GlobalTheory.Shares.BasisVals
namespace SameLin
theorem _root_.solution {W : Q → Prop} {f : Q → V} {g : Q → V'} (h : SameLin K K' W f g) {n : ℕ} {ι : Type}
    [Fintype ι] (q : Q) (a : Fin n → Q) (b : ι → Q) (hq : W q) (ha : ∀ i, W (a i)) (hb : ∀ i, W (b i)) :
    (∃ c : Fin n → K, f q - ∑ i, c i • f (a i) ∈ Submodule.span K (Set.range fun i => f (b i))) ↔
    (∃ c : Fin n → K', g q - ∑ i, c i • g (a i) ∈ Submodule.span K' (Set.range fun i => g (b i))) := by
  rw [sub_mem_iff, sub_mem_iff]
  have := (h (Fin n ⊕ ι) (Sum.elim a b) (by rintro (i | i); exacts [ha i, hb _])).2 q hq
  have e1 : (fun i => f (Sum.elim a b i)) = Sum.elim (fun i => f (a i)) (fun i => f (b i)) := by
    funext i; cases i <;> rfl
  have e2 : (fun i => g (Sum.elim a b i)) = Sum.elim (fun i => g (a i)) (fun i => g (b i)) := by
    funext i; cases i <;> rfl
  rwa [e1, e2] at this
end SameLin
end GlobalTheory.Shares.BasisVals
