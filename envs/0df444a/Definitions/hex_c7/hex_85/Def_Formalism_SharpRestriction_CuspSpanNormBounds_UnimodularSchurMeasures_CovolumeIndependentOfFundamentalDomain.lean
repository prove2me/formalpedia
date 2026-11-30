-- Prove2me | Definitions.hex_c7.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CovolumeIndependentOfFundamentalDomain
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CovolumeIndependentOfFundamentalDomain
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:20:06.966413+00:00
-- url     : https://prove2.me/theorems/c7856459-3eaf-46f3-8180-6b589081f07b
-- title:
--   Covolume Independent Of Fundamental Domain
-- statement:
--   Definitions and structural lemmas for Covolume Independent Of Fundamental Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CovolumeIndependentOfFundamentalDomain.lean

import Definitions.hex_44.hex_24.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelConditionsIffWithoutRegularRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
def LocFinF (X : CData) : Prop := IsLocallyFiniteMeasure X.μf
example (X : CData) [SecondCountableTopology X.I.Gf] : BorelSpace X.I.GA := inferInstance
example (X : CData) : IsTopologicalGroup X.I.GA := inferInstance
example (X : CData) [SecondCountableTopology X.I.Gf] : SecondCountableTopology X.I.GA := inferInstance
example (X : CData) : IsLocallyFiniteMeasure (Measure.pi fun v => Formalism.REAL.muG (X.I.ε v)) := inferInstance
example (X : CData) : (Measure.pi fun v => Formalism.REAL.muG (X.I.ε v)).IsHaarMeasure := inferInstance
example (X : CData) : LocallyCompactSpace X.I.Ginf := inferInstance
example (X : CData) : BorelSpace X.I.Ginf := inferInstance
example (X : CData) : T2Space X.I.Ginf := inferInstance
end Formalism.MainNotions.LeviCoordinates
end


