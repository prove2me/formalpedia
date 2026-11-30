-- Prove2me | Definitions.hex_e4.hex_f2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv
-- name    : Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:19:32.13908+00:00
-- url     : https://prove2.me/theorems/e4f24504-b7fe-4c81-9985-27d9d2714139
-- title:
--   Exists Left Inv
-- statement:
--   Definitions and structural lemmas for Exists Left Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsLeftInv.lean

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ModelDimension.Near
open Formalism.L2.Pj Filter Topology
def Prim {V : Type} [CommRing V] {n r : ℕ} (u : Matrix (Fin n) (Fin r) V) : Prop :=
  ∀ (p : V) (a : Fin r → V) (cv : Fin n → V), p ≠ 0 → u.mulVec a = p • cv → ∃ a', a = p • a'
section Lin
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {n r : ℕ}
variable {K : Type} [Field K] [Algebra V K] [IsFractionRing V K]
end Lin
section Close
variable (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {K : Type} [Field K] [Algebra V K]
  [IsFractionRing V K] {S : Type} [CommRing S] (ψ : S →+* K)
def closeF : Filter (S →+* K) where
  sets := {P | ∃ (F : Finset S) (n : ℕ), ∀ ψ' : S →+* K,
    (∀ s ∈ F, ψ' s = ψ s ∨ (n : ℤ) ≤ vV V (ψ' s - ψ s)) → ψ' ∈ P}
  univ_sets := ⟨∅, 0, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨F, n, h⟩ hs => ⟨F, n, fun ψ' h' => hs (h ψ' h')⟩
  inter_sets := by
    classical
    rintro P Q ⟨F, n, h⟩ ⟨F', n', h'⟩
    refine ⟨F ∪ F', max n n', fun ψ' hh => ⟨h ψ' fun s hs => ?_, h' ψ' fun s hs => ?_⟩⟩
    · exact (hh s (Finset.mem_union_left _ hs)).imp id fun q => le_trans (by exact_mod_cast le_max_left _ _) q
    · exact (hh s (Finset.mem_union_right _ hs)).imp id fun q => le_trans (by exact_mod_cast le_max_right _ _) q
def Tend (a : (S →+* K) → K) (b : K) : Prop :=
  ∀ c : K, c ≠ 0 → ∀ᶠ ψ' in closeF V ψ, valV V (a ψ' - b) < valV V c
variable {V ψ}
open Classical in

def ext (h : S) (χ₀ : Localization.Away h →+* K) (ψ' : S →+* K) : Localization.Away h →+* K :=
  if hh : ψ' h = 0 then χ₀ else IsLocalization.Away.lift h (Ne.isUnit hh)
end Close
end ModelDimension.Near


