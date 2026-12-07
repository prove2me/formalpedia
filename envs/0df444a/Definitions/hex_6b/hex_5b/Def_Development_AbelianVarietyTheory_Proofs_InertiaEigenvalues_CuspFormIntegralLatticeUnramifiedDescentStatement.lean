-- Prove2me | Definitions.hex_6b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormIntegralLatticeUnramifiedDescentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormIntegralLatticeUnramifiedDescentStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:34:20.376611+00:00
-- url     : https://prove2.me/theorems/6b5be1d9-bbb8-5a72-96a5-2bc1383dc7ee
-- title:
--   Cusp Form Integral Lattice Unramified Descent Statement
-- statement:
--   Definitions and structural lemmas for Cusp Form Integral Lattice Unramified Descent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspFormIntegralLatticeUnramifiedDescentStatement.lean

import Mathlib
import Definitions.hex_18.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormIntegralLatticeUnramifiedDescent
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.GoodPts


