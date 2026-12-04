-- Prove2me | Definitions.hex_f8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralActsOnHeckeEigenspaceOfTypeSections
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralActsOnHeckeEigenspaceOfTypeSections
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T20:54:27.881886+00:00
-- url     : https://prove2.me/theorems/f818de16-c866-5d5c-90a5-6cb8f801422c
-- title:
--   Central Acts On Hecke Eigenspace Of Type Sections
-- statement:
--   Definitions and structural lemmas for Central Acts On Hecke Eigenspace Of Type Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralActsOnHeckeEigenspaceOfTypeSections.lean

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_4a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeSpaceProjectionEigenOfLocalisedFormsSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
noncomputable section
namespace GlobalTheory.PendOf.EigSpanProof
section GroupAlg
variable {R : Type} [CommRing R] {G : Type} [Group G] [Fintype G]
def conjSum (w : MonoidAlgebra R G) : MonoidAlgebra R G :=
  ∑ h : G, MonoidAlgebra.of R G h * w * MonoidAlgebra.of R G h⁻¹
end GroupAlg
section Forms
variable {D : D7}
def ptPart (D : D7) (i : D.nd.Loc) : Submodule ℂ (D.what₂.Mt (D.nd.mu i) (D.nd.j i)) :=
  ⨆ (o : Option (D.nd.X i)) (_ : o ≠ none), typeSum D i o
end Forms
section Main
variable {D : D7}
end Main
end GlobalTheory.PendOf.EigSpanProof


