-- Prove2me | Definitions.hex_23.hex_a5.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_InPow
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_InPow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:00:14.279757+00:00
-- url     : https://prove2.me/theorems/23a5338c-1cba-53c3-805b-534833f4e2a8
-- title:
--   In Pow
-- statement:
--   Definitions and structural lemmas for In Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/InPow.lean

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
namespace UpperTheory.TNZ
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def InPow (c : ℕ) (x : k) : Prop :=
  ∃ y : 𝒪[k], y ∈ IsLocalRing.maximalIdeal 𝒪[k] ^ c ∧ algebraMap 𝒪[k] k y = x
def cond (ψ : 𝒪[k]ˣ →* ℂˣ) : ℕ :=
  sInf {c | ∀ u : 𝒪[k]ˣ, (u : 𝒪[k]) - 1 ∈ IsLocalRing.maximalIdeal 𝒪[k] ^ c → ψ u = 1}
abbrev res (μ : kˣ →* ℂˣ) : 𝒪[k]ˣ →* ℂˣ := μ.comp (unitIncl k)
def cc {s : ℕ} (μ : Fin s → kˣ →* ℂˣ) (a b : Fin s) : ℕ := cond (res (μ a / μ b))
variable (k) in

structure Grp (n : ℕ) where
  s : ℕ
  d : Fin s → ℕ
  pos : ∀ a, 0 < d a
  hd : ∑ a, d a = n
  μ : Fin s → kˣ →* ℂˣ
  smooth : ∀ a, IsSmoothChar (μ a)
  dist : ∀ a b, a ≠ b → res (μ a) ≠ res (μ b)
  ball : ∀ a a' b' b : Fin s, a ≤ a' → a' < b' → b' ≤ b → cc μ a' b' ≤ cc μ a b
namespace Grp
variable {n : ℕ} (G : Grp k n)
abbrev e : (Σ a, Fin (G.d a)) ≃ Fin n := stdBlocks G.d G.hd
abbrev bl (i : Fin n) : Fin G.s := (G.e.symm i).1
abbrev chi (i : Fin n) : kˣ →* ℂˣ := G.μ (G.bl i)
end Grp
end UpperTheory.TNZ


