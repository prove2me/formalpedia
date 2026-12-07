-- Prove2me | solution 2 for GlobalTheory.Mem.Chr.mem_unitIdl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:53:02.38249+00:00
-- url     : https://prove2.me/submissions/833624a9-b0fb-4c38-936e-9cc84e115f42

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
variable {L : Type} [Field L] [NumberField L]
theorem solution {a : Ideles L} :
    a ∈ unitIdl L ↔ ∀ v, Valued.v ((a : AdeleRing (𝓞 L) L).2 v) = 1 := by 
  exact Iff.rfl
