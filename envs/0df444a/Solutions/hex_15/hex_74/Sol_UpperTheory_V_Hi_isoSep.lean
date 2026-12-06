-- Prove2me | solution 1 for UpperTheory.V.Hi.isoSep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:29:00.81749+00:00
-- url     : https://prove2.me/submissions/6bd3cf15-831c-4d83-996f-d81b177e2a25

import Definitions.hex_d2.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CoefficientRepTrivialOnUnramified
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib
import Definitions.hex_aa.hex_b1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsoSeparation
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IsoSep
import Theorems.hex_3c.hex_f2.Thm_UpperTheory_Reformulated_B_IsoSeparation_isoSep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V UpperTheory.V.Hi
namespace UpperTheory.V.Hi
theorem _root_.solution :
    ∀ {H M : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup M] [Module ℂ M]
        {ρ : Representation ℂ H M} {Y : Submodule ℂ M} {σ : SmIrr H}, IsoSum ρ Y σ → ∀ {F : M}, F ∈ Y → F ≠ 0 →
        ∃ p : M →ₗ[ℂ] σ.V, (∀ g, ∀ y ∈ Y, p (ρ g y) = σ.ρ g (p y)) ∧ p F ≠ 0 :=
  _root_.UpperTheory.Reformulated.B.IsoSeparation.isoSep
end UpperTheory.V.Hi
