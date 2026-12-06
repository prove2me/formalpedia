-- Prove2me | solution 1 for GlobalTheory.TwistIsom.EF_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:51:45.972574+00:00
-- url     : https://prove2.me/submissions/69c1a53f-28bd-4fca-a51e-9293bc85c40a

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleSystemOfLatticeMapsStatement
import Definitions.hex_1a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormDivisibilityCriterionStatement
import Definitions.hex_c6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBasisModNStatement
import Definitions.hex_38.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModNStatement
import Definitions.hex_20.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimultaneousUnitsModNStatement
import Definitions.hex_de.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatibleLevelMaps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.TwistIsom
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E} (D : Datum H)
namespace GlobalTheory.TwistIsom
theorem _root_.solution (x : D.La) {n : ℕ} {y : D.La} (hy : D.ModN n y) : (n : ℤ) ∣ D.EF x y := by
  obtain ⟨b, rfl⟩ := hy
  exact ⟨D.EF x b, by rw [map_nsmul, nsmul_eq_mul]⟩
end GlobalTheory.TwistIsom
