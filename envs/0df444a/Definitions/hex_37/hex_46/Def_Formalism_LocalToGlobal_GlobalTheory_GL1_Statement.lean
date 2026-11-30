-- Prove2me | Definitions.hex_37.hex_46.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_Statement
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL1_Statement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:39:25.566164+00:00
-- url     : https://prove2.me/theorems/374688bf-e056-55f9-8d22-d446b19f3ac5
-- title:
--   Statement
-- statement:
--   Definitions and structural lemmas for Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL1/Statement.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion
open NumberField IsDedekindDomain TensorProduct
def CompactFixesLattice : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (k : ℕ),
  letI := Formalism.MainNotions.UnusedSlot33.tensTop (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
  ∀ U : Subgroup (GL (Fin k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)),
    IsCompact (U : Set (GL (Fin k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))) →
    ∃ Λ : Submodule (𝓞 E) (Fin k → E), Module.Finite (𝓞 E) Λ ∧
      Submodule.span E (Λ : Set (Fin k → E)) = ⊤ ∧
      U ≤ Formalism.UG.stabGL (Formalism.UG.latS (F := F) (FiniteAdeleRing (𝓞 F) F)
        (Formalism.UG.tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (Formalism.UG.intOE E) (Formalism.UG.intAd F)) Λ)
def AdelicLatticeLink : Prop :=
  ∀ D : Formalism.BasicNotions.D7, CompactFixesLattice → Formalism.MainNotions.UnusedSlot33.division_rows_rational_lattice D
def AdelicLatticeLinkFamily : Prop :=
  ∀ (eps : ℝ) (Fm : Formalism.MainNotions.FamP eps), CompactFixesLattice →
    ∀ x : ℝ, Fm.x1 < x → ∀ i : Fm.Ix x, Formalism.MainNotions.UnusedSlot33.division_rows_rational_lattice (Fm.D x i)
end Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion
end


