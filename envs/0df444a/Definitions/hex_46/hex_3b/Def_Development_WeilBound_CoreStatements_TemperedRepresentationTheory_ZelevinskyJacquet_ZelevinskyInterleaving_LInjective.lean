-- Prove2me | Definitions.hex_46.hex_3b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyInterleaving_LInjective
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyInterleaving_LInjective
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T05:08:06.716687+00:00
-- url     : https://prove2.me/theorems/463b0358-18e8-5497-94dc-a246ee3db279
-- title:
--   LInjective
-- statement:
--   Definitions and structural lemmas for LInjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/ZelevinskyJacquet/ZelevinskyInterleaving/LInjective.lean

import Mathlib
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
import Definitions.hex_b6.hex_e6.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_PropsCos
import Definitions.hex_97.hex_0f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyInterleaving_Interleave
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
namespace Zc.M
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def decW (Δ : Segment k) : List (IrrGL k) := List.ofFn fun i : Fin Δ.len => Δ.term (Fin.rev i)
def wtW {h : ℕ} (Δ : Fin h → Segment k) : List (IrrGL k) :=
  (List.ofFn fun i : Fin h => decW (Δ (Fin.rev i))).flatten
def Wd {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
    (w : List (IrrGL k)) : Prop :=
  ∃ hd : ∑ a, (w.get a).1 = N, jm w.get hd π ≠ 0
def InShW (𝔪 : Multiset (Segment k)) (w : List (IrrGL k)) : Prop :=
  ∃ L : List (Segment k), (L : Multiset (Segment k)) = 𝔪 ∧ Comb.Shuffle (L.map decW) w
abbrev CuspT (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : Type 1 :=
  {x : IrrGL k // x.IsCusp}
def sNu (x : CuspT k) : CuspT k := ⟨x.1.nu 1, x.2.nu 1⟩
def toA (Δ : Segment k) : Comb.ASeg (CuspT k) := ⟨⟨Δ.first, Δ.isCusp_first⟩, Δ.len, Δ.len_pos⟩
def LInjective (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : Prop :=
  ∀ (𝔪 𝔫 : Multiset (Segment k)) (x : IrrGL k), IsL 𝔪 x.rep → IsL 𝔫 x.rep → 𝔪 = 𝔫
end Zc.M
end


