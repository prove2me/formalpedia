-- Prove2me | Definitions.hex_e2.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_SubstitutionPreservesOfGenerators
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_SubstitutionPreservesOfGenerators
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:52:08.917712+00:00
-- url     : https://prove2.me/theorems/e2249812-a58d-55b4-a3c3-29b75cb06ca8
-- title:
--   Substitution Preserves Of Generators
-- statement:
--   Definitions and structural lemmas for Substitution Preserves Of Generators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SubstitutionPreservesOfGenerators.lean

import Definitions.hex_83.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PropertySubmoduleWeightEntryComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
section bwd
variable {R : Type} [Field R] {ι : Type} [Fintype ι] (LL : Letters ι) {n : ℕ} (S : Set ι)
  {L : Type} [Field L] (φ : R →+* L) (W : Submodule R (MvPolynomial (ι × Fin n) R))
def scalarExtension : Submodule L (MvPolynomial (ι × Fin n) L) :=
  Submodule.span L ((MvPolynomial.map φ) '' (W : Set (MvPolynomial (ι × Fin n) R)))
def SubstitutionPreservesExtension (h h' : Matrix (Fin n) (Fin n) L) : Prop :=
  ∀ x ∈ scalarExtension φ W, matrixSubst LL S (RingHom.id L) h h' x ∈ scalarExtension φ W
end bwd
end Formalism.MainNotions.G.GLWeightTheory


