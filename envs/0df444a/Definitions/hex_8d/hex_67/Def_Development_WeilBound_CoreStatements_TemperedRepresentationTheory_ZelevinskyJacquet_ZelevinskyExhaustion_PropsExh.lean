-- Prove2me | Definitions.hex_8d.hex_67.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyExhaustion_PropsExh
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyExhaustion_PropsExh
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T05:00:13.098138+00:00
-- url     : https://prove2.me/theorems/8d671ef8-0b81-532b-851d-3ad318603d33
-- title:
--   Props Exh
-- statement:
--   Definitions and structural lemmas for Props Exh, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/ZelevinskyJacquet/ZelevinskyExhaustion/PropsExh.lean

import Mathlib
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
namespace Zc
def JacquetSubLeft (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : Prop :=
  ∀ x : IrrGL k, 0 < x.1 → ∃ (y : Fin 2 → IrrGL k) (hd : ∑ a, (y a).1 = x.1), (y 0).IsCusp ∧
    ∃ f : x.rep.IntertwiningMap (prodIrr y hd), Function.Injective f
def SocleL (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : Prop :=
  ∀ (x : IrrGL k) (y : Fin 2 → IrrGL k) (hd : ∑ a, (y a).1 = x.1), (y 0).IsCusp →
    (∃ 𝔫 : Multiset (Segment k), IsL 𝔫 (y 1).rep) →
    (∃ f : x.rep.IntertwiningMap (prodIrr y hd), Function.Injective f) → ∃ 𝔪 : Multiset (Segment k), IsL 𝔪 x.rep
end Zc
end


