-- Prove2me | Definitions.hex_b1.hex_a7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcLineFunctions_ArcDatumIsArcPointBasis
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcLineFunctions_ArcDatumIsArcPointBasis
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T19:48:28.660174+00:00
-- url     : https://prove2.me/theorems/b1a7b758-a5bf-5090-84a2-d6020fd6767b
-- title:
--   Arc Datum Is Arc Point Basis
-- statement:
--   Definitions and structural lemmas for Arc Datum Is Arc Point Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/ArcLineFunctions/ArcDatumIsArcPointBasis.lean

import Definitions.hex_78.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcLineFunctions_FunDef
import Definitions.hex_2e.hex_40.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridge
import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_fe.hex_ab.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidArc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj.QAt
open CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open scoped TensorProduct
variable {D : D7} {T : Core D}
structure ArcDatumAt (T : Core D) (j : ℕ) (K₁ : Type) [Field K₁] [Algebra T.Q.c.F K₁]
    [Algebra T.Q.c.F (ArcS (T.Q.Dw j) K₁)] where

  Wp : ValuationSubring ℂ
  Y : Model (T.Q.Xo j) T.Q.c (T.Q.c.V Wp).subtype
  a : ArcIn (T.Q.Dw j) T.Q.l (RingHom.id T.Q.c.F) K₁ (algebraMap T.Q.c.F K₁)
  χ : Sp (PowerSeries K₁) ⟶ Y.X

  chiOver : χ ≫ Y.s = spMap ((PowerSeries.C (R := K₁)).comp
    ((algebraMap T.Q.c.F K₁).comp (T.Q.c.V Wp).subtype))
  W : ArcWit Y (a.restrict (T.Q.c.V Wp).subtype) (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := K₁))
    PowerSeries.X χ
  e : ∀ τ, Fin ((T.Q.Dw j).mult τ) →
    ReciprocityTheory.ChartRestriction.G.Out.GtPt (a.restrict (T.Q.c.V Wp).subtype).D₀ (epsR K₁)
  yF : FrPt (T.Q.Xo j) T.Q.c (ArcS (T.Q.Dw j) K₁)

  th : (a.restrict (T.Q.c.V Wp).subtype).D₀.P.L.Sec
  arcDatum_isArc_point_basis : IsArcPointPowerSeries Y (a.restrict (T.Q.c.V Wp).subtype) χ W e yF
  isArc3 : IsArcPt3At Y (a.restrict (T.Q.c.V Wp).subtype) χ W yF th
  μ : ArcLt (T.Q.Dw j) →₀ ℕ
  jj : ℤ
end Formalism.L2.Pj.QAt


