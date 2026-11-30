-- Prove2me | Definitions.hex_03.hex_eb.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LGenflagFld
-- name    : Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LGenflagFld
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:13:58.675357+00:00
-- url     : https://prove2.me/theorems/03eb08e2-9c61-5571-9976-a8c7e48643b2
-- title:
--   LGenflag Fld
-- statement:
--   Definitions and structural lemmas for LGenflag Fld, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LGenflagFld.lean

import Definitions.hex_b7.hex_e9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LGenflagLU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar Matrix
namespace PositivityTheory.UnitarySelfGeneration.GF
variable {S : Type} {r : S → ℕ} {Ω : Type} [Field Ω]
abbrev Idx (r : S → ℕ) : Type := Σ σ, {lk : Fin (r σ) × Fin (r σ) // lk.2 < lk.1}
abbrev ent {F : Type} (u : ∀ σ, Matrix (Fin (r σ)) (Fin (r σ)) F) : Idx r → F := fun q => u q.1 q.2.1.1 q.2.1.2
noncomputable def gen (Ω : Type) [Field Ω] (r : S → ℕ) (σ : S) :
    Matrix (Fin (r σ)) (Fin (r σ)) (MvPolynomial (Idx r) Ω) :=
  Matrix.of fun l k => if h : k < l then MvPolynomial.X ⟨σ, ⟨(l, k), h⟩⟩ else if l = k then 1 else 0
end PositivityTheory.UnitarySelfGeneration.GF


