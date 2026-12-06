-- Prove2me | Definitions.hex_0d.hex_25.Def_SscHamBoundaries
-- name    : SscHamBoundaries
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:24.936639+00:00
-- url     : https://prove2.me/theorems/0d258485-4fc5-5cbb-bffd-c16466a2be7b
-- title:
--   Minimum partial matchings and boundary relations
-- statement:
--   A partial directed edge set has at most one arc with a given tail or head. It is a minimum representative if, for some boundary relation, it is a least-weight connected extension among partial matchings with the same tail and head sets.

import Definitions.hex_b9.hex_7c.Def_SscHamCuts
import Definitions.hex_9e.hex_cb.Def_SscFamilies
import Mathlib.Data.Finset.Max

namespace Ssc.HamCuts

def arcRelation {m n : ℕ} (src dst : Fin m → Fin n) (S : Finset (Fin m)) : EdgeRelation (Fin n) :=
  fun x y => ∃ i ∈ S, src i=x ∧ dst i=y

def Valid {m n : ℕ} (src dst : Fin m → Fin n) (G S : Finset (Fin m)) : Prop :=
  S⊆G ∧ Set.InjOn src S ∧ Set.InjOn dst S

def BoundaryMinimum {m n : ℕ} (src dst : Fin m → Fin n) (root : Fin n)
    (G S : Finset (Fin m)) : Prop :=
  Valid src dst G S ∧ ∃ R : EdgeRelation (Fin n),
    Connected root (joined (arcRelation src dst S) R) ∧
    ∀ T, Valid src dst G T → T.image src=S.image src → T.image dst=S.image dst →
      Connected root (joined (arcRelation src dst T) R) → S.sum indexWeight≤T.sum indexWeight

end Ssc.HamCuts


