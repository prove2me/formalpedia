-- Prove2me | Definitions.hex_63.hex_7b.Def_Formalism_PeriodIntegrals_EtaInfGen
-- name    : Formalism_PeriodIntegrals_EtaInfGen
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T08:25:29.555489+00:00
-- url     : https://prove2.me/theorems/637b35dd-05a8-4729-89d9-348c06f1f2d2
-- title:
--   Eta Inf Gen
-- statement:
--   Definitions and structural lemmas for Eta Inf Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/EtaInfGen.lean

import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
namespace PI
open Formalism.L2.Host
open Classical in
def EtaInfGen : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [NumberField F] [Algebra F L]
    (I : Type) [Fintype I] (φ : I → L →+* ℂ),
    (∀ w : InfinitePlace F, w.IsReal) →
    (∀ w : InfinitePlace F,
      (Finset.univ.filter (fun i => InfinitePlace.mk (φ i) ∈ aboveInf (L := L) F w)).card = 1) →
    ∀ (w : InfinitePlace F) (k : Fˣ),
      (∏ i ∈ Finset.univ.filter (fun i => InfinitePlace.mk (φ i) ∈ aboveInf (L := L) F w),
        (φ i ((upF F k : Lˣ) : L) / ((‖φ i ((upF F k : Lˣ) : L)‖ : ℝ) : ℂ)) ^ (1 : ℤ)) =
        ((etaInf F w k : ℂˣ) : ℂ)
end PI


