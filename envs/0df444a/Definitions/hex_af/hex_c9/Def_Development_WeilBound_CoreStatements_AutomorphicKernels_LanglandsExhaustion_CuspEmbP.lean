-- Prove2me | Definitions.hex_af.hex_c9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_CuspEmbP
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_CuspEmbP
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T06:28:28.411742+00:00
-- url     : https://prove2.me/theorems/afc96f6e-c560-5d08-8ce8-76446cc3a7d9
-- title:
--   Cusp Emb P
-- statement:
--   Definitions and structural lemmas for Cusp Emb P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LanglandsExhaustion/CuspEmbP.lean

import Mathlib
import Definitions.hex_33.hex_df.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyExhaustion_PeelDefs
import Definitions.hex_b6.hex_e6.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_PropsCos
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up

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
namespace PositivityTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def EmbL (x : IrrGL k) (l : List (IrrGL k)) : Prop :=
  ∃ hd : ∑ a, (l.get a).1 = x.1, ∃ f : x.rep.IntertwiningMap (prodIrr l.get hd), Function.Injective f
def SubqL (x : IrrGL k) (l : List (IrrGL k)) : Prop :=
  ∃ hd : ∑ a, (l.get a).1 = x.1, IsSubquotient x.rep (prodIrr l.get hd)
def up (Δ : Segment k) : Segment k := Segment.ofFirst Δ.first Δ.isCusp_first (Δ.len + 1) (Nat.succ_pos _)
variable (k)
def MidP : Prop := ∀ (x : IrrGL k) (A M B : List (IrrGL k)), EmbL x (A ++ M ++ B) → ∃ σ, SubqL σ M ∧ EmbL x (A ++ [σ] ++ B)
def RefineP : Prop := ∀ (x σ : IrrGL k) (A M B : List (IrrGL k)), EmbL σ M → EmbL x (A ++ [σ] ++ B) → EmbL x (A ++ M ++ B)
def SwapP : Prop := ∀ (x a b : IrrGL k) (A B : List (IrrGL k)) (Δ Γ : Segment k), IsLSeg Δ a.rep → IsLSeg Γ b.rep → ¬ Δ.Linked Γ →
  EmbL x (A ++ [a, b] ++ B) → EmbL x (A ++ [b, a] ++ B)
def CuspEmbP : Prop := ∀ x : IrrGL k, ∃ l : List (IrrGL k), (∀ ρ ∈ l, ρ.IsCusp) ∧ EmbL x l
def SuppP : Prop := ∀ (x a y : IrrGL k) (l : List (IrrGL k)) (𝔫 : Multiset (Segment k)), (∀ ρ ∈ l, ρ.IsCusp) → EmbL x l →
  EmbL x [a, y] → IsL 𝔫 y.rep → ∀ Δ ∈ 𝔫, Δ.first ∈ l
def JuxtP : Prop := ∀ (σ b : IrrGL k) (Δ : Segment k), IsLSeg Δ b.rep → SubqL σ [Δ.first.nu ((Δ.len : ℕ) : ℂ), b] →
  IsLSeg (up Δ) σ.rep ∨ EmbL σ [b, Δ.first.nu ((Δ.len : ℕ) : ℂ)]
def LinkP : Prop := ∀ (ρ : IrrGL k) (hρ : ρ.IsCusp) (Δ : Segment k), (Segment.single ρ hρ).Linked Δ →
  Δ.first = ρ.nu 1 ∨ ρ = Δ.first.nu ((Δ.len : ℕ) : ℂ)
def MinP : Prop := ∀ l : List (IrrGL k), l ≠ [] → (∀ ρ ∈ l, ρ.IsCusp) →
  ∃ ρ ∈ l, ∀ ρ' ∈ l, ∀ j : ℕ, 0 < j → ρ ≠ ρ'.nu (j : ℕ)
end PositivityTheory.Exh
end


