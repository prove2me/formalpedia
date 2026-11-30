-- Prove2me | Definitions.hex_20.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChiCrysOfConstituent
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChiCrysOfConstituent
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:22:23.47264+00:00
-- url     : https://prove2.me/theorems/20498bb0-442e-485e-abcf-cc64ddd806e1
-- title:
--   Chi Crys Of Constituent
-- statement:
--   Definitions and structural lemmas for Chi Crys Of Constituent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChiCrysOfConstituent.lean

import Mathlib
import Definitions.hex_9a.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_UnramifiedLatticeEmbeddings
import Definitions.hex_31.hex_4c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_CrystallineWindowLifts
import Definitions.hex_8c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodDataDeRhamAdmissible
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.WordJumpsCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.HTW GlobalTheory.IndefiniteRowSideFullHecke
section Clauses
variable (D : D7)
variable (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
variable (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
def ChiCrys : Prop :=
  IsCrys (Br.PD D.loc D.nbr i w hw) (charRep (Br.locChi D.nbr i w hw (chiU D.nd i 1)))
end Clauses
section Constituent
variable (D : D7) (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E))
  (hw : w ∈ placesOver D.host.E (D.nd.l i))
variable (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
end Constituent
section At
variable (D : D7) (L : SizeData₂ D) (ε : ℤˣ) (i : D.nd.Loc)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
def FirstAt : Prop :=
  GoodR D.nd i r → CrystallineWindowLifts.UnramifiedInE D (D.nd.l i) → (∀ k, D.nd.l i ≠ D.host.g k) →
    CrystallineWindowLifts.CrystallineInput D i w hw r → CrystallineWindowLifts.JumpInput D i w hw r ε →
      CrystallineWindowLifts.WordJumpsAt D L ε i w hw r
def SecondAt (C : Prop) : Prop :=
  GoodR D.nd i r → UnramifiedCrystallineInputs.UnramifiedIn D.host.E (D.nd.l i) → D.nd.l i ≠ D.host.g 0 →
    D.nd.l i ≠ D.host.g 1 → C → UnramifiedCrystallineInputs.CrysInput D i w hw r → UnramifiedCrystallineInputs.JumpInput D i w hw r ε →
      UnramifiedCrystallineInputs.WordAt D i w hw r L ε
end At
end GlobalTheory.WordJumpsCompare


