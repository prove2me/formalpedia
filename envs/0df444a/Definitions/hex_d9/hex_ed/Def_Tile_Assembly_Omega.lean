-- Prove2me | Definitions.hex_d9.hex_ed.Def_Tile_Assembly_Omega
-- name    : Tile_Assembly_Omega
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:16:43.13621+00:00
-- url     : https://prove2.me/theorems/d9edd70e-553e-4868-b83e-5b1c7d1e74dd
-- title:
--   Tile.Assembly.Omega
-- statement:
--   Pointwise limits of irreversible configuration chains.
--
--   Definition layer of module `Tile.Assembly.Omega` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Assembly/Omega.lean

import Definitions.hex_b1.hex_be.Def_Tile_Assembly_Configuration
import Definitions.hex_61.hex_73.Def_Tile_Geometry_Reachability
import Mathlib.Data.Set.Finite.Basic

namespace Tile

namespace Configuration

/-- A `Nat`-indexed chain of immutable partial configurations. -/
structure OmegaChain (location payload : Type*) where
  state : Nat → Configuration location payload
  mono_succ : ∀ n, IsSubconfiguration (state n) (state (n + 1))

namespace OmegaChain

variable {location payload : Type*}

/-- Earlier stages extend into all later stages. -/
theorem mono (chain : OmegaChain location payload) {m n : Nat} (h : m ≤ n) :
    IsSubconfiguration (chain.state m) (chain.state n) := by
  exact Nat.le_induction (isSubconfiguration_refl (chain.state m))
    (fun k _ ih => ih.trans (chain.mono_succ k)) n h

/-- The first occupied stage at each cell supplies the pointwise union value.
The minimum is used only to make the definition deterministic; all occupied
stages carry the same value by chain compatibility. -/
noncomputable def limit (chain : OmegaChain location payload) :
    Configuration location payload := by
  classical
  exact fun p =>
    if h : ∃ n, chain.state n p ≠ none then
      chain.state (Nat.find h) p
    else
      none

/-- Every stage embeds into the pointwise limit. -/
theorem stage_le_limit (chain : OmegaChain location payload) (n : Nat) :
    IsSubconfiguration (chain.state n) chain.limit := by
  classical
  intro p value hvalue
  have hexists : ∃ k, chain.state k p ≠ none :=
    ⟨n, by simp [hvalue]⟩
  rw [limit, dif_pos hexists]
  have hfirst : chain.state (Nat.find hexists) p ≠ none :=
    Nat.find_spec hexists
  have hle : Nat.find hexists ≤ n :=
    Nat.find_min' hexists (by simp [hvalue])
  cases hfirstValue : chain.state (Nat.find hexists) p with
  | none => exact (hfirst hfirstValue).elim
  | some firstValue =>
      have hatN : chain.state n p = some firstValue :=
        chain.mono hle p firstValue hfirstValue
      have heq : firstValue = value := value_unique hatN hvalue
      simp [heq]

/-- A limit value is present exactly when it occurs at a finite stage. -/
theorem limit_eq_some_iff (chain : OmegaChain location payload)
    (p : location) (value : payload) :
    chain.limit p = some value ↔
      ∃ n, chain.state n p = some value := by
  constructor
  · intro hlimit
    classical
    unfold limit at hlimit
    split at hlimit
    next hexists => exact ⟨Nat.find hexists, hlimit⟩
    next => contradiction
  · rintro ⟨n, hvalue⟩
    exact chain.stage_le_limit n p value hvalue

/-- Occupied support of the limit is the union of the stage supports. -/
theorem support_limit (chain : OmegaChain location payload) :
    chain.limit.support = ⋃ n, (chain.state n).support := by
  ext p
  constructor
  · intro hp
    cases hlimit : chain.limit p with
    | none => exact (hp hlimit).elim
    | some value =>
        rcases (chain.limit_eq_some_iff p value).mp hlimit with ⟨n, hn⟩
        rw [Set.mem_iUnion]
        exact ⟨n, by simp [support, hn]⟩
  · intro hp
    rw [Set.mem_iUnion] at hp
    rcases hp with ⟨n, hn⟩
    cases hstage : chain.state n p with
    | none => exact (hn hstage).elim
    | some value =>
        have hlimit := chain.stage_le_limit n p value hstage
        simp [support, hlimit]

/-- Nonemptiness of any stage, in particular the seed stage, persists to the
limit. -/
theorem limit_support_nonempty (chain : OmegaChain location payload)
    {n : ℕ} (h : (chain.state n).support.Nonempty) :
    chain.limit.support.Nonempty :=
  h.mono (chain.stage_le_limit n).support_mono

/-- Connectivity in a fixed relation is preserved by a monotone omega union.
Two limit vertices occur together at a finite common stage, whose finite path
then embeds into the limit support. -/
theorem connectedWithin_limit (chain : OmegaChain location payload)
    {relation : location → location → Prop}
    (hconnected : ∀ n,
      Geometry.ConnectedWithin relation (chain.state n).support) :
    Geometry.ConnectedWithin relation chain.limit.support := by
  intro p hp q hq
  rw [chain.support_limit, Set.mem_iUnion] at hp hq
  rcases hp with ⟨m, hm⟩
  rcases hq with ⟨n, hn⟩
  let k := max m n
  have hmk : m ≤ k := Nat.le_max_left m n
  have hnk : n ≤ k := Nat.le_max_right m n
  have hpAtK : p ∈ (chain.state k).support :=
    (chain.mono hmk).support_mono hm
  have hqAtK : q ∈ (chain.state k).support :=
    (chain.mono hnk).support_mono hn
  have hpath := hconnected k hpAtK hqAtK
  apply Relation.ReflTransGen.mono _ p q hpath
  intro x y hxy
  exact ⟨(chain.stage_le_limit k).support_mono hxy.1,
    (chain.stage_le_limit k).support_mono hxy.2.1, hxy.2.2⟩

end OmegaChain

end Configuration

end Tile


