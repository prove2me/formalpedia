-- Prove2me | Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T07:23:37.782051+00:00
-- url     : https://prove2.me/theorems/4034d88e-88cf-5cea-a072-88e67050bb84
-- title:
--   Avg Data
-- statement:
--   Definitions and structural lemmas for Avg Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/AvgData.lean

import Definitions.hex_aa.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_GlCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
namespace PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (k) in

def colEl (m N : ℕ) (h : m + 2 ≤ N) (x : Fin (m + 1) → k) : GL (Fin N) k :=
  blkAt k (m + 2) N h (unip k (m + 1) (Multiplicative.ofAdd x))
variable (k) in

def xi0 (m : ℕ) : Fin (m + 1) → k := Pi.single (Fin.last m) 1
def AvgData (ψ : AddChar k Circle) {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) (ξ : Fin (m + 1) → k) (A : AddSubgroup (Fin (m + 1) → k)) (v : V)
    (p : AddSubgroup (Fin (m + 1) → k) × Finset (Fin (m + 1) → k)) : Prop :=
  p.1 ≤ A ∧ IsOpen (p.1 : Set (Fin (m + 1) → k)) ∧ (∀ a ∈ p.1, π (colEl k m N h a) v = v) ∧ (∀ a ∈ p.1, ψ (ξ ⬝ᵥ a) = 1) ∧
    (∀ t ∈ p.2, t ∈ A) ∧ ∀ a ∈ A, ∃! t, t ∈ p.2 ∧ a - t ∈ p.1
open Classical in

def avg (ψ : AddChar k Circle) {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) (ξ : Fin (m + 1) → k) (A : AddSubgroup (Fin (m + 1) → k)) (v : V) : V :=
  if hd : ∃ p, AvgData ψ h π ξ A v p then
    ((hd.choose.2.card : ℂ)⁻¹) • ∑ t ∈ hd.choose.2, (starRingEnd ℂ ((ψ (ξ ⬝ᵥ t) : Circle) : ℂ)) • π (colEl k m N h t) v
  else 0
def IsLat {m : ℕ} (A : AddSubgroup (Fin (m + 1) → k)) : Prop :=
  IsCompact (A : Set (Fin (m + 1) → k)) ∧ IsOpen (A : Set (Fin (m + 1) → k))
def IsDens (ψ : AddChar k Circle) {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) (A₀ : AddSubgroup (Fin (m + 1) → k)) (B B' : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Prop :=
  ∀ v w, ∃ A₁, IsLat A₁ ∧ A₀ ≤ A₁ ∧ ∀ A, IsLat A → A₁ ≤ A →
    B' v w = ((A₀.relIndex A : ℕ) : ℂ) * B (avg ψ h π (xi0 k m) A v) w
def IsAtom {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) (B B₀ : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Prop :=
  ∀ v w, Filter.Tendsto (fun A : {A : AddSubgroup (Fin (m + 1) → k) // IsLat A} =>
      B (avg (1 : AddChar k Circle) h π 0 A.1 v) w) Filter.atTop (nhds (B₀ v w))
end PositivityTheory.RgUd.Form


