-- Prove2me | Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T04:25:24.964708+00:00
-- url     : https://prove2.me/theorems/4edf289c-d4ca-411a-ae86-4af31a7a2407
-- title:
--   Mem Stab GLAdele Iff
-- statement:
--   Definitions and structural lemmas for Mem Stab GLAdele Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemStabGLAdeleIff.lean

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
namespace GlobalTheory.LatticeStabLocal
section Gen
variable {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E] {n : Type}
  {R : Type} [CommRing R] [Algebra F R] (T : Subring R) (N : Submodule (𝓞 E) (n → E))
  {k : ℕ} (s : Fin k → N)
def IsComb (u : n → E ⊗[F] R) : Prop :=
  ∃ a : Fin k → R, (∀ j, a j ∈ T) ∧ ∀ i, u i = ∑ j, (s j : n → E) i ⊗ₜ[F] a j
variable {T N s}
end Gen
section Adelic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : Type}
  (N : Submodule (𝓞 E) (n → E))
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
end Adelic
end GlobalTheory.LatticeStabLocal


