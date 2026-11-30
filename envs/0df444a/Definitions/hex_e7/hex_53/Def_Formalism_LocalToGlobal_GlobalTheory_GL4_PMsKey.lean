-- Prove2me | Definitions.hex_e7.hex_53.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsKey
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PMsKey
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T15:54:24.198913+00:00
-- url     : https://prove2.me/theorems/e753cf98-8a77-5fe6-848b-ad874f2a42da
-- title:
--   PMs Key
-- statement:
--   Definitions and structural lemmas for PMs Key, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsKey.lean

import Definitions.hex_86.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsDual
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
section Keys
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def keyOf (S : HSpace E) (b : Module.Basis (Fin S.rank) E S.V) (L : Submodule (𝓞 E) S.V) :
    Matrix (Fin S.rank) (Fin S.rank) E × Submodule (𝓞 E) (Fin S.rank → E) :=
  (fun i j => S.hT (b i) (b j), L.map ((b.equivFun : S.V →ₗ[E] (Fin S.rank → E)).restrictScalars (𝓞 E)))
def KeyBound (S : HSpace E) (q : ℕ) (B : ℝ) : Prop :=
  ∃ K : Finset (Matrix (Fin S.rank) (Fin S.rank) E × Submodule (𝓞 E) (Fin S.rank → E)),
    Real.log K.card ≤ B ∧
    ∀ L : Submodule (𝓞 E) S.V, Submodule.IsLattice E L → LatT S q L →
      ∃ b : Module.Basis (Fin S.rank) E S.V, keyOf S b L ∈ K
end Keys
section KeysRecord
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end KeysRecord
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


