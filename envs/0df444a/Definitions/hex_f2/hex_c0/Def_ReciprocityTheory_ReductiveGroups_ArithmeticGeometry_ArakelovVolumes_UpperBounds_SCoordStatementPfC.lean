-- Prove2me | Definitions.hex_f2.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfC
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfC
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:44:08.923286+00:00
-- url     : https://prove2.me/theorems/f2c08158-6264-4934-aa21-747a085e708c
-- title:
--   SCoord Statement Pf C
-- statement:
--   Definitions and structural lemmas for SCoord Statement Pf C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/SCoordStatementPfC.lean

import Definitions.hex_60.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.SCoC
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.AR.Up.SCoA
noncomputable section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {ιB : Type} [Fintype ιB]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
def coef (y : ιB → Ω) (a : Ω) (P : Polynomial (MvPolynomial ιB K)) (b : ιB) : Ω :=
  -(xTerm (aeval y : MvPolynomial ιB K →ₐ[K] Ω).toRingHom a b P) /
    (Polynomial.derivative P).eval₂ (aeval y : MvPolynomial ιB K →ₐ[K] Ω).toRingHom a
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.SCoC


