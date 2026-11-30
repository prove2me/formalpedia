-- Prove2me | Definitions.hex_ae.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AddIff
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AddIff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T20:27:02.511741+00:00
-- url     : https://prove2.me/theorems/ae307973-70e3-5d97-b24e-86402a8d1312
-- title:
--   Add Iff
-- statement:
--   Definitions and structural lemmas for Add Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/AddIff.lean

import Definitions.hex_13.hex_48.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_ZeroPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite
namespace UpperTheory.Ru.crystallineComparison
variable {C : Type 1} [Category.{0} C]
def pre {A : C} (S : Fam A) : Presieve (op A : Cᵒᵖ) :=
  Presieve.ofArrows (fun i => op (S.B i)) (fun i => (S.f i).op)
def cov (Pa : Parts C) : Coverage Cᵒᵖ where
  coverings X := {R | ∃ S : Fam X.unop, Pa.Cov S ∧ R = pre S}
  pullback := by
    rintro X Y f R ⟨S, hS, rfl⟩
    obtain ⟨B', f', ψ, hc, hcomm⟩ := Pa.pull f.unop S hS
    refine ⟨_, ⟨⟨S.ι, B', f'⟩, hc, rfl⟩, ?_⟩
    rintro Z g ⟨i⟩
    refine ⟨op (S.B i), (ψ i).op, (S.f i).op, Presieve.ofArrows.mk i, ?_⟩
    apply Quiver.Hom.unop_inj
    simpa using hcomm i
abbrev Jt (Pa : Parts C) : GrothendieckTopology Cᵒᵖ := (cov Pa).toGrothendieck
end UpperTheory.Ru.crystallineComparison


