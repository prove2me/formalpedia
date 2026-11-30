-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.mem_latticeHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:52:02.675554+00:00
-- url     : https://prove2.me/submissions/102cb047-ba4c-4ae0-bc92-bd6d5e051081

import Mathlib
import Definitions.hex_51.hex_e6.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicIndependent
import Definitions.hex_27.hex_21.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicUnivAdd
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
import Definitions.hex_46.hex_6a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualWeil
import Definitions.hex_a8.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicIsogeny

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian KaehlerDifferential
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable (L₁ L₂ : PeriodPair)
variable {L₁ L₂}
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {α : ℂ} : α ∈ latticeHom L₁ L₂ ↔ ∀ l ∈ L₁.lattice, α * l ∈ L₂.lattice :=
  Iff.rfl
end GroundTheory.Global.Elliptic
