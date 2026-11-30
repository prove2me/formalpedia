-- Prove2me | Definitions.hex_fa.hex_25.Def_OAI_Combinatorics_Sensitivity_FixedCoordinates
-- name    : OAI_Combinatorics_Sensitivity_FixedCoordinates
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-15T01:46:28.537475+00:00
-- url     : https://prove2.me/theorems/fa2572e0-579d-46a0-b68d-817e8992a39b
-- title:
--   Functions with prescribed values on a set of coordinates correspond to functions on its complement
-- statement:
--   Let $\alpha$ and $\beta$ be finite sets, let $s \subseteq \alpha$, and let $v : \alpha \to \beta$ be a fixed function. The functions $g : \alpha \to \beta$ that agree with $v$ on $s$ are in bijection with the functions on the complement $\alpha \setminus s$:
--   $$
--   \{\, g : \alpha \to \beta \ :\ g(i) = v(i) \text{ for all } i \in s \,\} \;\longleftrightarrow\; \beta^{\,\alpha \setminus s} .
--   $$
--   The forward map restricts $g$ to $\alpha \setminus s$; the inverse map sends $h : \alpha \setminus s \to \beta$ to the function that equals $v(i)$ for $i \in s$ and $h(i)$ for $i \notin s$.
--
--   Consequently, exactly $|\beta|^{|\alpha| - |s|}$ functions $\alpha \to \beta$ take prescribed values on $s$. This exact count is used to count the edge labelings of a tournament that are target-constant on a given vertex set, since these are precisely the labelings with prescribed values on the internal edges of that set.
--
--   **Formalization Note** The definition is the equivalence `fixedCoordinatesEquiv s v` from the subtype `{f : α → β // ∀ i ∈ s, f i = v i}` to functions on the subtype `{i : α // i ∉ s}`; it uses `DecidableEq α` to form the piecewise inverse. The counting statement `card_fixedCoordinates` is proved separately. The two private lemmas `dite_eq_left` and `dite_eq_right` restate `dif_pos` and `dif_neg` for the local simplifications.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/Sensitivity/FixedCoordinates.lean

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/Sensitivity/FixedCoordinates.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the SensitivitySeparation mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Definitions.hex_a3.hex_09.Def_OAI_Combinatorics_Sensitivity_HammingBase
import Definitions.hex_6e.hex_9c.Def_OAI_Combinatorics_Sensitivity_RecursiveProfiles
import Definitions.hex_ff.hex_a6.Def_OAI_Combinatorics_Sensitivity_Basic
import Definitions.hex_d1.hex_db.Def_OAI_Combinatorics_Sensitivity_InitialPredicates
import Definitions.hex_c0.hex_16.Def_OAI_Combinatorics_Sensitivity_Tournament
import Definitions.hex_ce.hex_e4.Def_OAI_Combinatorics_Sensitivity_RecursiveDefinitions
import Definitions.hex_e2.hex_89.Def_OAI_Combinatorics_Sensitivity_RecursiveBlocks
import Definitions.hex_15.hex_88.Def_OAI_Combinatorics_Sensitivity_RecursiveSets
import Definitions.hex_13.hex_7e.Def_OAI_Combinatorics_Sensitivity_TournamentCounts
import Definitions.hex_42.hex_12.Def_OAI_Combinatorics_Sensitivity_RecursiveFailures
import Definitions.hex_0e.hex_c9.Def_OAI_Combinatorics_Sensitivity_RecursiveCandidates
import Definitions.hex_58.hex_9f.Def_OAI_Combinatorics_Sensitivity_Tower
import Definitions.hex_e4.hex_8d.Def_OAI_Combinatorics_Sensitivity_TowerProfiles
import Definitions.hex_c7.hex_b8.Def_OAI_Combinatorics_Sensitivity_ProfileArithmetic
import Definitions.hex_3b.hex_85.Def_OAI_Combinatorics_Sensitivity_Composition
import Definitions.hex_15.hex_27.Def_OAI_Combinatorics_Sensitivity_Or
import Definitions.hex_9d.hex_73.Def_OAI_Combinatorics_Sensitivity_Reindex
import Definitions.hex_61.hex_f2.Def_OAI_Combinatorics_Sensitivity_Construction

-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
private theorem dite_eq_left.{u} {c : Prop} {h : Decidable c} (hc : c) {α : Sort u} {t : c → α} {e : ¬c → α} : (dite c t e) = t hc := @dif_pos c h hc α t e
private theorem dite_eq_right.{u} {c : Prop} {h : Decidable c} (hc : ¬c) {α : Sort u} {t : c → α} {e : ¬c → α} : (dite c t e) = e hc := @dif_neg c h hc α t e

namespace OAI

/-! Exact finite counting when a specified set of coordinates is fixed. -/

noncomputable section
open scoped Classical

namespace Paper320

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]

def fixedCoordinatesEquiv (s : Finset α) (v : α → β) :
    {f : α → β // ∀ i ∈ s, f i = v i} ≃ ({i : α // i ∉ s} → β) where
  toFun f i := f.val i.val
  invFun f := ⟨fun i => if h : i ∈ s then v i else f ⟨i,h⟩, by
    intro i hi
    simp only [dite_eq_left hi]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · simp only [dite_eq_left hi]
      exact (f.property i hi).symm
    · simp only [dite_eq_right hi]
  right_inv f := by
    funext i
    simp only [dite_eq_right i.property]

end Paper320

end

end OAI


