-- Prove2me | Definitions.hex_75.hex_e0.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevC
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_NZLevC
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:26:58.128424+00:00
-- url     : https://prove2.me/theorems/75e0c2df-f429-50d9-943b-b0cfdc77058f
-- title:
--   NZLev C
-- statement:
--   Definitions and structural lemmas for NZLev C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevC.lean

import Definitions.hex_24.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevB
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis
import Theorems.hex_d2.hex_c4.Thm_Formalism_GradedWeylDivisibility_sSIdxFinite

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
section Weyl
variable {O Kf : Type} [CommRing O] [IsDomain O] [Field Kf] [Algebra O Kf] [CharZero Kf]
end Weyl
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)
abbrev nuV (v : Fin P.nV) (s : Fin (P.n' v)) : Fin (P.m + 1) → ℕ := nuOf (lamAt (P.lam0 v) s)
abbrev IdxV (v : Fin P.nV) (s : Fin (P.n' v)) : Type := ↥(ssIdx (P.m + 1) (P.m + 1) (nuV P v s))
instance (v : Fin P.nV) (s : Fin (P.n' v)) : Finite (IdxV P v s) := (sSIdxFinite _ _ _).to_subtype
def bV (v : Fin P.nV) (s : Fin (P.n' v)) : IdxV P v s → MvPolynomial (Fin (P.m + 1) × Fin (P.m + 1)) Kf :=
  (sSBasis Kf (P.m + 1) (P.m + 1) (nuV P v s)).choose
def prodF (F : ∀ v, Fin (P.n' v) → MvPolynomial (Fin (P.m + 1) × Fin (P.m + 1)) Kf) : P.Xsp :=
  ∏ v, P.vEmb v (∏ s, blockEmb Kf s (F v s))
def BI (I : ∀ v s, IdxV P v s) : P.Xsp := prodF P fun v s => bV P v s (I v s)
def EV : P.Xsp := prodF P fun v s => hw Kf le_rfl (nuV P v s)
end Formalism.BasicNotions.Examples₂.NZ


