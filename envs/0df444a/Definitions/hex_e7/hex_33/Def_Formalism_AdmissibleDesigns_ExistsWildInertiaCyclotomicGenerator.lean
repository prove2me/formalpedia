-- Prove2me | Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
-- name    : Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T18:36:23.120895+00:00
-- url     : https://prove2.me/theorems/e733379b-5454-58cd-9b28-17e0f3b8c86e
-- title:
--   Exists Wild Inertia Cyclotomic Generator
-- statement:
--   Definitions and structural lemmas for Exists Wild Inertia Cyclotomic Generator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/ExistsWildInertiaCyclotomicGenerator.lean

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_12.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_AddPreservesExpCongruence
import Definitions.hex_3b.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_ExpCongruenceExtendsToSum
import Definitions.hex_0c.hex_98.Def_Formalism_AdicCompletionExports_AdicCompleteRingEquiv_IsAdicCompleteOfRingEquiv
import Definitions.hex_83.hex_96.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FactorizationConductorLeLocalLevel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d4.hex_f2.Thm_PI_UnitaryGroupMassFormula_FinExtTop_fracB_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
namespace Formalism.MainNotions.N.K.Topo
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
open Formalism.NG (uElt)
section Gen
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
def unif : O := Classical.choose (IsDiscreteValuationRing.exists_irreducible O)
theorem unif_irr : Irreducible (unif O) := Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible O)
@[reducible] def fracTopology : TopologicalSpace (FractionRing O) :=
  (PI.UnitaryGroupMassFormula.FinExtTop.fracB_basis (unif_irr O)).topology
section TopO
variable [TopologicalSpace O]
variable {X' d : Type} [Fintype d] [DecidableEq d]
@[reducible] def rTopology (R' : Subalgebra O (X' → Matrix d d (FractionRing O))) : TopologicalSpace R' :=
  moduleTopology O R'
end TopO
end Gen
section Ring
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X d G : Type} [Finite X]
  [Fintype d] [DecidableEq d] [Group G] {t : ℕ} {bl : d → Fin (t + 1)} {T : Subalgebra O (X → O)}
  {r₀ : G →* (X → Matrix d d O)} {π : X} {χ₁ ε : G →* Oˣ} {g₀ : G} {eB e₁ s : X → Matrix d d O}
  {Dd : RingData O X d G t bl}
end Ring
section Entries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
  [TopologicalSpace (FractionRing O)] [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
variable {X' d : Type} [Fintype d] [DecidableEq d]
end Entries
section Rec
open Formalism.RepresentationBoundsCohomology.FIN (IsCycG)
variable {D : D7} (i : D.nd.Loc)
def yU (u : ℤ_[D.nd.l i]ˣ) : (D.nd.O i)ˣ := Units.map (algebraMap ℤ_[D.nd.l i] (D.nd.O i)).toMonoidHom u
variable (dc : Formalism.MainNotions.TruncatedSeriesCountingIdentities.Decl D i)
end Rec
section RecRing
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (π : D.nd.X i)
  (g0 : GE D.nd) (eB e₁ s : D.nd.X i → MatN D.nd i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
end RecRing
end Formalism.MainNotions.N.K.Topo
end


