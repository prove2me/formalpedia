-- Prove2me | Definitions.hex_61.hex_a4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccCExistsPs
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccCExistsPs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T16:45:00.962877+00:00
-- url     : https://prove2.me/theorems/61a4f973-44fb-5a1c-bbb6-d02224c83d70
-- title:
--   Occ CExists Ps
-- statement:
--   Definitions and structural lemmas for Occ CExists Ps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/OccCExistsPs.lean

import Definitions.hex_fa.hex_3b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccATensWordMem
import Definitions.hex_59.hex_0f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccBLowKShiftF
import Definitions.hex_8d.hex_8f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccurrencePhiSmoothL2
import Theorems.hex_20.hex_df.Thm_ReciprocityTheory_ChartRestriction_DS_projection_preserves_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Matrix
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
def occPsOK (dual : Bool) (ε : Fin n → Bool) (M M' : Submodule ℂ (smD ε (rreg ε)))
    (ps : (Fin n → smD ε (rreg ε)) →ₗ[ℂ] smD ε (rreg ε)) : Prop :=
  (∀ f ∈ tensSub M, ps f ∈ M') ∧
    (∀ a b, ∀ f ∈ tensSub M, ps (tensF dual (smE ε (rreg ε)) a b f) = smE ε (rreg ε) a b (ps f)) ∧
    ∀ k ∈ Kset ε, ∀ f ∈ tensSub M, ∀ f' ∈ tensSub M,
      (fun c => ((f' c : smD ε (rreg ε)) : L2 ε)) = kDiag dual (rreg ε) k (fun c => ((f c : smD ε (rreg ε)) : L2 ε)) →
      ((ps f' : smD ε (rreg ε)) : L2 ε) = rreg ε k ((ps f : smD ε (rreg ε)) : L2 ε)
section Psi
variable {ε : Fin n → Bool} {lam lam' : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)} {T' : S7.KType ε (lowK ε lam')}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {Ψ' : Matrix (Fin n) (Fin n) ℂ → (T'.V →L[ℂ] T'.V)}
  {v₀ : T.V} {v₀' : T'.V}
theorem occC_proj_smD (hgap' : StdGap ε lam') (hP' : IsPsiFor ε lam' T' Ψ') (hv₀' : v₀' ≠ 0) (x : L2 ε)
    (hx : x ∈ smD ε (rreg ε)) : ((Hlam ε Ψ' v₀').orthogonalProjectionOnto x : L2 ε) ∈ smD ε (rreg ε) := by
  exact projection_preserves_smooth hgap' hP' hv₀' x hx
end Psi
end ReciprocityTheory.ChartRestriction.DS


