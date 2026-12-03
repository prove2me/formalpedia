-- Prove2me | Definitions.hex_6a.hex_ad.Def_Formalism_AdmissibleDesigns_RowLatticeFiniteFree
-- name    : Formalism_AdmissibleDesigns_RowLatticeFiniteFree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T18:54:28.247151+00:00
-- url     : https://prove2.me/theorems/6aadfa4f-5988-5b8a-9619-85ae7a83d6b8
-- title:
--   Row Lattice Finite Free
-- statement:
--   Definitions and structural lemmas for Row Lattice Finite Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RowLatticeFiniteFree.lean

import Definitions.hex_d3.hex_54.Def_Formalism_AdmissibleDesigns_IdempotentPartRepresentationAt
import Definitions.hex_74.hex_b5.Def_Formalism_AdmissibleDesigns_IdempotentPartFiniteAndFree
import Definitions.hex_76.hex_00.Def_Formalism_AdmissibleDesigns_PiEquiv2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core] [hH0Fin : Fact Formalism.MainNotions.N.K.H0.FinCore]
noncomputable section
set_option linter.style.haveILetI false
open Classical Formalism.BasicNotions
namespace Formalism.MainNotions.N.KRowA
open Formalism.MainNotions.N.KHf Module Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.RepresentationBoundsCohomology.FIN Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
section Ms
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
end Ms
section Rec
attribute [local instance 2000] K.Topo.fracTopology K.Topo.rTopology
open Formalism.MainNotions.N.K Formalism.MainNotions.N.K.St
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (π : D.nd.X i)
  (dc : TruncatedSeriesCountingIdentities.Decl D i) (g0 : GE D.nd) (eB e₁ s : D.nd.X i → MatN D.nd i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  (hD : RingDef (D.nd.O i) (D.nd.T i) (RepresentationBoundsCohomology.repX D.nd r) π (chiU D.nd i 1) (epsU D.nd i) g0 eB e₁ s Dd)
include hD
variable [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)] (hc : TruncatedSeriesCountingIdentities.FamilyContinuous (D := D) i r)
end Rec
end Formalism.MainNotions.N.KRowA
end


