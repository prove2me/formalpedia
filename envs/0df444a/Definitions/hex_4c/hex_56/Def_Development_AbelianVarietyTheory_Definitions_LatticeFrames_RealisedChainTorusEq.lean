-- Prove2me | Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T17:25:03.103241+00:00
-- url     : https://prove2.me/theorems/4c568acd-8272-4146-8f21-139d1af96a34
-- title:
--   Realised Chain Torus Eq
-- statement:
--   Definitions and structural lemmas for Realised Chain Torus Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RealisedChainTorusEq.lean

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Core.Rk
open Formalism.BasicNotions
def RKShare (ρ : ℝ) (D : D7) (u : D.what₂.Word) : Prop :=
  0 < rkC (D.mem u).C (D.mem u).A (D.mem u).P ∧ ρ * (dU D u : ℝ) ≤ (rkC (D.mem u).C (D.mem u).A (D.mem u).P : ℝ)
def TIn (D : D7) (u : D.what₂.Word) (r s : ℝ) : Prop :=
  Real.log (D.mem u).A.Xu - r ≤ Real.log ((D.mem u).A.T : ℝ) ∧ Real.log ((D.mem u).A.T : ℝ) ≤ s
def TInAt (D : D7) (u : D.what₂.Word) (D' : D7) (u' : D'.what₂.Word) (r s : ℝ) : Prop :=
  Real.log (D.mem u).A.Xu - r ≤ Real.log ((D'.mem u').A.T : ℝ) ∧ Real.log ((D'.mem u').A.T : ℝ) ≤ s
def SameTops (D D' : D7) : Prop :=
  ∀ (τ : D.what₂.Tau) (τ' : D'.what₂.Tau) (t : D.host.TT) (t' : D'.host.TT) (h : 0 < D.R.k) (h' : 0 < D'.R.k),
    (D.eTau τ : D.R.GG) = D.R.tau1 t → (D'.eTau τ' : D'.R.GG) = D'.R.tau1 t' →
    (t : D.R.A).val = (t' : D'.R.A).val →
      (D.hc τ).u ⟨0, h⟩ = (D'.hc τ').u ⟨0, h'⟩ ∧
        (D.hc τ).u ⟨D.R.k - 1, by omega⟩ = (D'.hc τ').u ⟨D'.R.k - 1, by omega⟩
structure SameHost (D D' : D7) : Prop where

  R_eq : D.R = D'.R

  TT_eq : D.host.TT.image Formalism.HC.Frame.A.val = D'.host.TT.image Formalism.HC.Frame.A.val
  realisedChain_torus_eq : D.host.T2 = D'.host.T2
  q_eq : D.host.q = D'.host.q
  d_eq : D.host.d = D'.host.d
  g_eq : D.host.g = D'.host.g
  pde_eq : D.host.pde = D'.host.pde
  pde'_eq : D.host.pde' = D'.host.pde'

  QS_eq : D.host.QS = D'.host.QS

  art_eq : ∀ (p : ℕ) (h : Nat.Coprime p D.host.condN) (h' : Nat.Coprime p D'.host.condN),
    (D.host.art (ZMod.unitOfCoprime p h)).1 = (D'.host.art (ZMod.unitOfCoprime p h')).1 ∧
      (D.R.iotaInv (D.host.art (ZMod.unitOfCoprime p h)).2).val = (D'.R.iotaInv (D'.host.art (ZMod.unitOfCoprime p h')).2).val
theorem SameHost.condN_eq {D D' : D7} (h : SameHost D D') : D.host.condN = D'.host.condN := by
  show D.host.QS * D.host.q * D.host.d = D'.host.QS * D'.host.q * D'.host.d
  rw [h.QS_eq, h.q_eq, h.d_eq]
theorem SameHost.refl (D : D7) : SameHost D D := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
theorem SameHost.symm {D D' : D7} (h : SameHost D D') : SameHost D' D :=
  ⟨h.1.symm, h.2.symm, h.3.symm, h.4.symm, h.5.symm, h.6.symm, h.7.symm, h.8.symm, h.9.symm,
    fun p k k' => ⟨(h.art_eq p k' k).1.symm, (h.art_eq p k' k).2.symm⟩⟩
theorem SameHost.trans {D D' D'' : D7} (h : SameHost D D') (h' : SameHost D' D'') : SameHost D D'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2, h.3.trans h'.3, h.4.trans h'.4, h.5.trans h'.5, h.6.trans h'.6, h.7.trans h'.7, h.8.trans h'.8,
    h.9.trans h'.9, fun p k k'' =>
      have k' : Nat.Coprime p D'.host.condN := h.condN_eq ▸ k
      ⟨(h.art_eq p k k').1.trans (h'.art_eq p k' k'').1, (h.art_eq p k k').2.trans (h'.art_eq p k' k'').2⟩⟩
theorem SameTops.refl (D : D7) : SameTops D D := by
  intro τ τ' t t' h h' e e' ht
  have h1 : t = t' := Subtype.ext (Formalism.HC.Frame.A.val_injective _ ht)
  subst h1
  have h2 : τ = τ' := D.eTau.injective (Subtype.ext (e.trans e'.symm))
  subst h2
  exact ⟨rfl, rfl⟩
structure SameWord (D : D7) (u : D.what₂.Word) (D' : D7) (u' : D'.what₂.Word) : Prop where
  host : SameHost D D'
  unitVector_val_eq : D.host.u0.val = D'.host.u0.val
  hc_eq : ∀ (τ : D.what₂.Tau) (τ' : D'.what₂.Tau), HEq (D.eTau τ) (D'.eTau τ') → HEq (D.hcW u τ) (D'.hcW u' τ')
theorem SameWord.refl (D : D7) (u : D.what₂.Word) : SameWord D u D u :=
  ⟨SameHost.refl D, rfl, fun τ τ' h => by rw [D.eTau.injective (eq_of_heq h)]⟩
structure Pts where

  Ix : ℝ → Type

  D : ∀ x, Ix x → D7

  Ix_ne : ∀ y, ∃ x, y ≤ x ∧ Nonempty (Ix x)

  same : ∀ x (i i' : Ix x), SameHost (D x i) (D x i')
namespace Pts
theorem ne_of_forall {Ix : ℝ → Type} (h : ∀ x, Nonempty (Ix x)) : ∀ y, ∃ x, y ≤ x ∧ Nonempty (Ix x) :=
  fun y => ⟨y, le_rfl, h y⟩
def single (D : ℝ → D7) : Pts :=
  ⟨fun _ => Unit, fun x _ => D x, ne_of_forall fun _ => ⟨()⟩, fun _ _ _ => SameHost.refl _⟩
variable (F : Pts)
def SomeAt (Q : ℝ → ∀ D : D7, D.what₂.Word → Prop) : Prop :=
  ∃ x₀ : ℝ, ∀ x, x₀ ≤ x → ∀ (i₀ : F.Ix x) (u₀ : ℕ), u₀ < (F.D x i₀).R.n →
    ∃ i : F.Ix x, (F.D x i).host.u0.val = u₀ ∧ SameTops (F.D x i) (F.D x i₀) ∧ ∃ u, Q x (F.D x i) u
def RKAll : Prop := ∃ x₀ : ℝ, ∀ x, x₀ ≤ x → ∀ i : F.Ix x, ∃ u, RK (F.D x i) u
def RKWin : Prop := F.SomeAt fun _ D u => RK D u
def RKRoom (ε : ℝ) : Prop :=
  ∃ CR CT : ℝ, F.SomeAt fun x D u => TIn D u (CR * x ^ ε) (CT * D.R.m * x ^ ε) ∧ RK D u
def RKWeak (ε : ℝ) : Prop :=
  ∃ CT : ℝ, F.SomeAt fun x D u => TIn D u (x ^ (13 * ε)) (CT * D.R.m * x ^ ε) ∧ RKShare (x ^ (-(12 * ε))) D u
def RKRoomOver (Tr : ℝ → D7 → Prop) (ε : ℝ) : Prop :=
  ∃ CR CT : ℝ, F.SomeAt fun x D u => ∃ (D' : D7) (u' : D'.what₂.Word), Tr x D' ∧ SameWord D u D' u' ∧
    TInAt D u D' u' (CR * x ^ ε) (CT * D.R.m * x ^ ε) ∧ RK D' u'
def RKWeakOver (Tr : ℝ → D7 → Prop) (ε : ℝ) : Prop :=
  ∃ CT : ℝ, F.SomeAt fun x D u => ∃ (D' : D7) (u' : D'.what₂.Word), Tr x D' ∧ SameWord D u D' u' ∧
    TInAt D u D' u' (x ^ (13 * ε)) (CT * D.R.m * x ^ ε) ∧ RKShare (x ^ (-(12 * ε))) D' u'
def Within (Tr : ℝ → D7 → Prop) : Prop := ∃ x₀ : ℝ, ∀ x, x₀ ≤ x → ∀ i : F.Ix x, Tr x (F.D x i)
def Covered : Prop :=
  ∃ x₀ : ℝ, ∀ x, x₀ ≤ x → ∀ (i₀ : F.Ix x) (u₀ : ℕ), u₀ < (F.D x i₀).R.n →
    ∃ i : F.Ix x, (F.D x i).host.u0.val = u₀ ∧ SameTops (F.D x i) (F.D x i₀)
variable {F}
theorem SomeAt.exists {Q : ℝ → ∀ D : D7, D.what₂.Word → Prop} (h : F.SomeAt Q) :
    ∃ x₀ : ℝ, ∀ x, x₀ ≤ x → Nonempty (F.Ix x) → ∃ (i : F.Ix x) (u : (F.D x i).what₂.Word), Q x (F.D x i) u := by
  obtain ⟨x₀, h⟩ := h
  refine ⟨x₀, fun x hx ⟨i₀⟩ => ?_⟩
  obtain ⟨i, -, -, u, hu⟩ := h x hx i₀ 0 (F.D x i₀).R.ord_pos
  exact ⟨i, u, hu⟩
theorem SomeAt.exists_ge {Q : ℝ → ∀ D : D7, D.what₂.Word → Prop} (h : F.SomeAt Q) (y : ℝ) :
    ∃ x, y ≤ x ∧ ∃ (i : F.Ix x) (u : (F.D x i).what₂.Word), Q x (F.D x i) u := by
  obtain ⟨x₀, h⟩ := h.exists
  obtain ⟨x, hx, hne⟩ := F.Ix_ne (max x₀ y)
  exact ⟨x, le_of_max_le_right hx, h x (le_of_max_le_left hx) hne⟩
theorem not_rkRoomOver {ε : ℝ} {Tr : ℝ → D7 → Prop} (hT : ∀ x D u, Tr x D → ¬ RK D u) : ¬ F.RKRoomOver Tr ε := by
  rintro ⟨CR, CT, h⟩
  obtain ⟨x, -, i, u, D', u', h1, -, -, h2⟩ := h.exists_ge 0
  exact hT _ _ _ h1 h2
end Pts
namespace Pts
variable {F : Pts}
example (D : D7) : ¬ (single fun _ => D).Covered := by
  rintro ⟨x₀, h⟩
  have hn : 1 < D.R.n := by
    have h1 := (Nat.le_of_dvd D.host.QS_pos D.host.tower_dvd).trans D.host.QS_le
    have h2 : 1 < 2 ^ (D.R.e + 2) := Nat.one_lt_two_pow (by omega)
    by_contra hc
    have h3 : D.R.n ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  obtain ⟨_, h0, -⟩ := h x₀ le_rfl () 0 (lt_trans one_pos hn)
  obtain ⟨_, h1, -⟩ := h x₀ le_rfl () 1 hn
  exact zero_ne_one (h0.symm.trans h1)
example (D : D7) : (single fun _ => D).RKAll ↔ ∃ u, RK D u :=
  ⟨fun ⟨x₀, h⟩ => h x₀ le_rfl (), fun h => ⟨0, fun _ _ _ => h⟩⟩
example (ε : ℝ) : ¬ F.RKRoomOver (fun _ _ => False) ε := not_rkRoomOver fun _ _ _ h => h.elim
end Pts
section Hyp
variable (Fam : ℝ → Type 1) (Cl : ∀ ε, Fam ε → Prop) (pts : ∀ ε, Fam ε → Pts) (Form : ℝ → Pts → Prop)
def HypAll : Prop := ∀ ε : ℝ, 0 < ε → ε < 1 / 52 → ∀ F : Fam ε, Cl ε F → Form ε (pts ε F)
def HypEx : Prop := ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε < 1 / 52 ∧ ∃ F : Fam ε, Cl ε F ∧ Form ε (pts ε F)
def ClsInhabited : Prop := ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε < 1 / 52 ∧ ∃ F : Fam ε, Cl ε F
end Hyp
end GlobalTheory.Core.Rk
end


