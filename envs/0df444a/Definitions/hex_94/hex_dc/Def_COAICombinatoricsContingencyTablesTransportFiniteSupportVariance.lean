-- Prove2me | Definitions.hex_94.hex_dc.Def_COAICombinatoricsContingencyTablesTransportFiniteSupportVariance
-- name    : COAICombinatoricsContingencyTablesTransportFiniteSupportVariance
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T04:57:17.184194+00:00
-- url     : https://prove2.me/theorems/94dc2ccc-009f-55ed-a0d6-19a9815188f5
-- title:
--   Contingency COAICombinatoricsContingencyTablesTransportFiniteSupportVariance
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_80.hex_44.Def_COAICombinatoricsContingencyTablesTransportFiniteExposureVariance

namespace OAI

/-! # Removing zero-weight states preserves finite weighted variance -/

namespace ContingencyTables.FiniteExposureVariance

open scoped BigOperators Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- An injective encoding may omit only states of weight zero. -/
theorem sum_support_embedding (e : X → Y) (he : Function.Injective e)
    (w : Y → ℝ) (hw : ∀ y ∉ Set.range e,w y=0) (H : Y → ℝ) :
    (∑ x,w (e x)*H (e x))=∑ y,w y*H y := by
  apply Fintype.sum_of_injective e he _ _
  · intro y hy
    rw [hw y hy,zero_mul]
  · intro x
    rfl

theorem mean_support_embedding (e : X → Y) (he : Function.Injective e)
    (w : Y → ℝ) (hw : ∀ y ∉ Set.range e,w y=0) (H : Y → ℝ) :
    mean (fun x => w (e x)) (fun x => H (e x))=mean w H := by
  have hm : (∑ x,w (e x))=∑ y,w y :=
    Fintype.sum_of_injective e he _ _ hw (fun _ => rfl)
  unfold mean
  rw [sum_support_embedding e he w hw H,hm]

theorem variance_support_embedding (e : X → Y) (he : Function.Injective e)
    (w : Y → ℝ) (hw : ∀ y ∉ Set.range e,w y=0) (H : Y → ℝ) :
    variance (fun x => w (e x)) (fun x => H (e x))=variance w H := by
  unfold variance
  rw [mean_support_embedding e he w hw H]
  exact sum_support_embedding e he w hw (fun y => (H y-mean w H)^2)

omit [Fintype Y] in
/-- In particular, restriction to the strictly positive support does not
change any weighted variance, including the empty-support case. -/
theorem variance_positive_support (w H : X → ℝ) (hw : ∀ x,0 ≤ w x) :
    variance (fun x : {x // 0 < w x} => w x.val)
      (fun x => H x.val)=variance w H := by
  apply variance_support_embedding Subtype.val Subtype.val_injective w
  intro x hx
  have hn : ¬0 < w x := by
    intro hp
    exact hx ⟨⟨x,hp⟩,rfl⟩
  exact le_antisymm (le_of_not_gt hn) (hw x)

end ContingencyTables.FiniteExposureVariance

end OAI


