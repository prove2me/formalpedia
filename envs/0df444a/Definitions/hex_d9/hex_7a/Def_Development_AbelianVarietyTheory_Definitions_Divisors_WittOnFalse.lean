-- Prove2me | Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:17:06.791006+00:00
-- url     : https://prove2.me/theorems/d97a4209-99fa-5b0b-80ad-cc3f8ba21614
-- title:
--   Witt On False
-- statement:
--   Definitions and structural lemmas for Witt On False, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/WittOnFalse.lean

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory
namespace GlobalTheory
namespace PDivGroup
open PDiv
variable {p : ℕ} {k : Type} [CommRing k]
def IsConn (G : PDivGroup p k) : Prop := ∀ n, ∀ a ∈ augIdeal k (G.A n), IsNilpotent a
def IsEt (G : PDivGroup p k) : Prop := ∀ n, IsReduced (G.A n)
end PDivGroup
def WittOn (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (P : PDivGroup p k → Prop) : Prop :=
  ∃ (M : {G // P G} → ModuleCat.{0} (WittVector p k))
    (map : ∀ G H : {G // P G}, (G.1 ⟶ H.1) →+ (M H →ₗ[WittVector p k] M G))
    (red : ∀ G : {G // P G},
      M G →ₛₗ[(WittVector.constantCoeff : WittVector p k →+* k)] G.1.RigExt),
    (∀ G : {G // P G}, Module.Free (WittVector p k) (M G) ∧ Module.Finite (WittVector p k) (M G) ∧
      Function.Surjective (red G) ∧ (∀ m, red G m = 0 ↔ ∃ n, m = p • n) ∧
      map G G (𝟙 G.1) = LinearMap.id) ∧
    (∀ (G H K : {G // P G}) (f : G.1 ⟶ H.1) (g : H.1 ⟶ K.1),
      map G K (f ≫ g) = map G H f ∘ₗ map H K g) ∧
    ∀ (G H : {G // P G}) (f : G.1 ⟶ H.1) (m : M H),
      red G (map G H f m) = PDivGroup.rigExtMap f (red H m)
end GlobalTheory


