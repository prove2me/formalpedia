-- Prove2me | Definitions.hex_06.hex_b7.Def_NS_LevinCover
-- name    : NS_LevinCover
-- status  : Definition
-- author  : @LG
-- created : 2026-12-11T01:03:07.005291+00:00
-- url     : https://prove2.me/theorems/06b7c419-0a27-5585-b079-403f4e5250ef
-- title:
--   Nielsen–Semita: LevinCover
-- statement:
--   A Levin cover on an instance type $X$ is a nested, exhaustive family of stages $U_k$. $\mathrm{UniformCollapse}$ asserts a single finite stage contains every instance. The Levin time-rank $r(\varphi)=\min\{k:\varphi\in U_k\}$ is defined classically via $\mathrm{Nat.find}$. $\mathrm{runtimeAtStage}\,K\,n=K(n+1)^K$ is the stage-$K$ polynomial runtime. $\mathrm{initialSegments}$ is the control cover $U_k=\{n:n\le k\}$ on $\mathbb{N}$.
-- source:
--   https://github.com/startigerjln/P-vs-NP-where-P-NP---Nielsen-with-work-from-Semita/blob/33798d46bd75d122a22790d7064f261ae3044382/NielsenSemita_P_eq_NP.lean#L261-L446

import Mathlib

namespace NielsenSemitaLogic
open Classical
structure LevinCover (X : Type) where
  stage : ℕ → Set X
  nested : ∀ k : ℕ, stage k ⊆ stage (k + 1)
  exhaustive : ∀ φ : X, ∃ k : ℕ, φ ∈ stage k

def UniformCollapse {X : Type} (L : LevinCover X) : Prop :=
  ∃ K : ℕ, ∀ φ : X, φ ∈ L.stage K

noncomputable def timeRank {X : Type} (L : LevinCover X) (φ : X) : ℕ :=
  Nat.find (L.exhaustive φ)

def runtimeAtStage (K n : ℕ) : ℕ :=
  K * (n + 1) ^ K

def initialSegments : LevinCover ℕ where
  stage k := {n : ℕ | n ≤ k}
  nested _ _ hn := Nat.le_succ_of_le hn
  exhaustive n := ⟨n, Nat.le_refl n⟩

end NielsenSemitaLogic


