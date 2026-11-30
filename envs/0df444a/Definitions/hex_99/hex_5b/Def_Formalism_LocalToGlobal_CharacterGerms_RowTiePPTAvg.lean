-- Prove2me | Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
-- name    : Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T10:13:14.856778+00:00
-- url     : https://prove2.me/theorems/995b7d50-2f41-4e8a-991e-c68a83b12e77
-- title:
--   Row Tie PPTAvg
-- statement:
--   Definitions and structural lemmas for Row Tie PPTAvg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTAvg.lean

import Definitions.hex_16.hex_19.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTFBSt
import Definitions.hex_ad.hex_03.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieGermI
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
variable {C : Type} [Field C]
def VLim (V : VF C) {N : Type} (m : ℕ → ℕ → N → C) (m' : ℕ → N → C) : Prop :=
  ∀ (K : ℝ) (s : ℕ) (n : N), ∃ k0 : ℕ, ∀ k ≥ k0, V.Ge K (m' s n - m k s n)
def OActTySt : Prop :=
  ∀ (C : Type) [Field C] [CharZero C] (V : VF C) (O : Type) [CommRing O] [StarRing O] (dd : ℕ)
    (Y : FBChart C V O dd) (d : ℕ) [NeZero d] (I : Fin 2 → Type) [∀ g, Fintype (I g)] (p : PairData Y d I)
    (g : Fin 2) (α : O) (x : ℕ → I g ⊕ JJ I g → C), x ∈ (Y.raw p).TySet V g →
    (fun s n => p.em g ((Y.raw p).tyC g n) α * x s n) ∈ (Y.raw p).TySet V g
def LimTySt : Prop :=
  AllFB fun C _ V _ I _ _ X => ∀ (g : Fin 2) (x : ℕ → ℕ → I g ⊕ JJ I g → C) (x' : ℕ → I g ⊕ JJ I g → C),
    (∀ k, x k ∈ X.TySet V g) → VLim V x x' → x' ∈ X.TySet V g
def IndSt : Prop :=
  ∀ (C : Type) [Field C] [CharZero C] (V : VF C) (O : Type) [CommRing O] [StarRing O] (dd : ℕ)
    (Y : FBChart C V O dd) (d : ℕ) [NeZero d] (I : Fin 2 → Type) [∀ g, Fintype (I g)] (p : PairData Y d I)
    (g : Fin 2) (N : Type) (ty : N → ZMod d) (M : Set (ℕ → N → C)),
    1 ∈ M → (∀ m m', m ∈ M → m' ∈ M → m + m' ∈ M) → (∀ m, m ∈ M → -m ∈ M) →
    (∀ m m', m ∈ M → m' ∈ M → m * m' ∈ M) →
    (∀ c : C, V.Ge 0 c → (fun s (_ : N) => c ^ (V.l ^ s)) ∈ M) →
    (∀ α : O, (fun (_ : ℕ) n => p.em g (ty n) α) ∈ M) →
    (∀ (m : ℕ → ℕ → N → C) (m' : ℕ → N → C), (∀ k, m k ∈ M) → VLim V m m' → m' ∈ M) →
    ∀ a : ZMod d, (fun (s : ℕ) (n : N) => if ty n = a + (s : ZMod d) then (1 : C) else 0) ∈ M
end Formalism.L2.FormalSeriesBounds


