-- Prove2me | Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:08:42.292528+00:00
-- url     : https://prove2.me/theorems/d48b44ba-7faa-5b17-891e-d73a94b74e8f
-- title:
--   NZLev F
-- statement:
--   Definitions and structural lemmas for NZLev F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevF.lean

import Definitions.hex_18.hex_5b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevE
import Definitions.hex_ac.hex_11.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevA
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ae.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsLat
import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)
def L0 : ∀ v, Submodule (P.W v) (Fin (P.m + 1) → P.Qq v) :=
  fun v => colSpan (P.W v) (1 : Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) (P.Qq v))
def intP : Subring P.Xsp := (MvPolynomial.map (algebraMap O Kf)).range
def idPt : (Σ v : Fin P.nV, Fin (P.n' v) × (Fin (P.m + 1) × Fin (P.m + 1))) → Kf :=
  fun x => if x.2.2.1 = x.2.2.2 then 1 else 0
end Formalism.BasicNotions.Examples₂.NZ


