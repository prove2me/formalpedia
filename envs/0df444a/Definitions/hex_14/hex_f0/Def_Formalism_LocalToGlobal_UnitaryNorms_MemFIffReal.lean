-- Prove2me | Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
-- name    : Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T18:13:48.595662+00:00
-- url     : https://prove2.me/theorems/14f09113-d4c7-5d0f-afdc-4850d628c734
-- title:
--   Mem FIff Real
-- statement:
--   Definitions and structural lemmas for Mem FIff Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/MemFIffReal.lean

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
namespace Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
structure Frame {R : Ranks} (H : Formalism.BasicNotions.Host R) where

  j : H.E →ₐ[ℚ] Qb

  ι : Qb →+* ℂ

  phi0 : ∀ x : H.E, ι (j x) = H.φ₀ x
namespace Frame
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} (T : Frame H)
def iso : H.E ≃ₐ[ℚ] H.EQ := H.jOf T.j
def carry (σ : H.E ≃ₐ[ℚ] H.E) : H.EQ →ₐ[ℚ] Qb :=
  (T.j.comp (σ : H.E →ₐ[ℚ] H.E)).comp (T.iso.symm : H.EQ →ₐ[ℚ] H.E)
def sQ (g : R.GG) : H.EQ →ₐ[ℚ] Qb := T.carry (H.sigmaOf g)
end Frame
def realPl {R : Ranks} (H : Formalism.BasicNotions.Host R) (g : R.Psi) : InfinitePlace H.F :=
  InfinitePlace.mk ((H.emb g).comp H.F.subtype)
def RealPlBij {R : Ranks} (H : Formalism.BasicNotions.Host R) : Prop := Function.Bijective (realPl H)
structure HostTied (D : D7) where

  fr : Frame D.host

  jLL : D.what₂.LL →+* Qb

  embLL : ∀ y : D.what₂.LL, fr.ι (jLL y) = D.what₂.embLL y
namespace HostTied
variable {D : D7} (T : HostTied D)
def LLQ : Fld := T.jLL.toRatAlgHom.fieldRange
end HostTied
end Formalism.L2.Host


