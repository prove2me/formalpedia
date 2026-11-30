-- Prove2me | Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
-- name    : Formalism_SharpRestriction_FamCore
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T17:59:49.440827+00:00
-- url     : https://prove2.me/theorems/32eb1c9e-2dc0-53b5-9424-c33b8a65f576
-- title:
--   Fam Core
-- statement:
--   Definitions and structural lemmas for Fam Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/FamCore.lean

import Definitions.hex_8c.hex_46.Def_Formalism_SharpRestriction_DFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions
open Formalism.BasicNotions NumberField
def aWin {D : D7} (L : SizeData₂ D) (a : ℤ) : Prop :=
  L.sc.a ≤ (a : ℝ) ∧ (a : ℝ) ≤ L.sc.a + L.sc.a / ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2))
def wordBits (D : D7) (u : D.what₂.Word) (l : ℕ) : Bool :=
  if h : l < D.R.k - 2 then D.s.letter u ⟨l, h⟩ else false
def suppAt {D : D7} (L : SizeData₂ D) (p : ℕ) : Finset D.what₂.places.Pl :=
  L.supp.filter (fun w => D.what₂.places.resChar w = p)
def gainTot {D : D7} (L : SizeData₂ D) (p : ℕ) : ℝ :=
  ∑ w ∈ suppAt L p, SizeData₂.sz w ((∑ j ∈ SizeData₂.lifts D, L.gain j w) - L.tau w)
def ioTot {D : D7} (L : SizeData₂ D) (p : ℕ) : ℝ :=
  ∑ w ∈ suppAt L p, SizeData₂.sz w (L.io w)
def TTwVals {D : D7} (L : SizeData₂ D) (p : ℕ) : Finset (Finset ℕ) :=
  (suppAt L p).image (fun w => (L.TTw w).image (fun t : D.host.TT => (t : D.R.A).val))
def artNum {φ : Formalism.HC.Frame} (H : Formalism.HC.HostRaw φ) (p : ℕ) : Formalism.FrobeniusOrbits.G0 × ℕ :=
  if h : Nat.Coprime p H.condN then
    ((H.art (ZMod.unitOfCoprime p h)).1, (φ.iotaInv (H.art (ZMod.unitOfCoprime p h)).2).val) else (1, 0)
structure FamCore (eps : ℝ) where

  x1 : ℝ
  one_lt_family_threshold : 1 < x1

  Ix : ℝ → Type

  Win : Set ℝ
  Win_unb : ∀ y : ℝ, ∃ x ∈ Win, y ≤ x
  Ix_win : ∀ x ∈ Win, Nonempty (Ix x)
  Ix_zero : Nonempty (Ix 0)
  D : ∀ x, Ix x → D7
  L : ∀ x (i : Ix x), SizeData₂ (D x i)
  L_x : ∀ x i, x1 < x → (L x i).sc.x = x
  L_eps : ∀ x i, (L x i).sc.eps = eps

  J : ℝ
  L_J : ∀ x i, (L x i).sc.J = J

  R_eq : ∀ x (i i' : Ix x), (D x i).R = (D x i').R
  TTn : ℝ → Finset ℕ
  TT_eq : ∀ x i, (D x i).host.TT.image Formalism.HC.Frame.A.val = TTn x
  realisedChain_torus_eq : ∀ x (i i' : Ix x), (D x i).host.T2 = (D x i').host.T2
  q_eq : ∀ x (i i' : Ix x), (D x i).host.q = (D x i').host.q
  d_eq : ∀ x (i i' : Ix x), (D x i).host.d = (D x i').host.d

  QS_eq : ∀ x (i i' : Ix x), (D x i).host.QS = (D x i').host.QS
  art_eq : ∀ x (i i' : Ix x), artNum (D x i).host.toHostRaw = artNum (D x i').host.toHostRaw
  rd_eq : ∀ x (i i' : Ix x), (D x i).host.rdE = (D x i').host.rdE

  Co : ℝ
  o_le_Co : ∀ x i, x1 < x → ((D x i).R.o : ℝ) ≤ Co
  QS_le_Co : ∀ x i, x1 < x → ((D x i).host.QS : ℝ) ≤ Co * (D x i).R.n
  g_eq : ∀ x (i i' : Ix x), (D x i).host.g = (D x i').host.g
  pde_eq : ∀ x (i i' : Ix x), (D x i).host.pde = (D x i').host.pde ∧ (D x i).host.pde' = (D x i').host.pde'

  W : ℝ → Type
  eW : ∀ x (i : Ix x), (D x i).what₂.Word ≃ W x

  eW_code : ∀ x (i i' : Ix x) (u : (D x i).what₂.Word) (u' : (D x i').what₂.Word),
    eW x i u = eW x i' u' → wordBits (D x i) u = wordBits (D x i') u'

  CGam : ℝ
  CGam_eq : ∀ x i, (L x i).CGam = CGam

  Cc : ℝ
  Cc_eq : ∀ x i, (L x i).Cc = Cc
  Ct : ℝ
  Ct_eq : ∀ x i, (L x i).Ct = Ct
  CT2 : ℝ
  secondConstant_eq : ∀ x i, (D x i).host.CT2 = CT2

  bTop : ℝ → ℝ
  bTop_eq : ∀ x, x1 < x → ∀ i, bTop x = (L x i).sc.b' +
    2 * ((D x i).R.n : ℝ) * (L x i).sc.delta1 * x ^ eps * (L x i).LaG * (L x i).sc.b' / ((D x i).R.k : ℝ)

  bTop_ge : ∀ x, x1 < x → ∀ i, (L x i).sc.b' +
    2 * ((D x i).R.n : ℝ) * (L x i).sc.delta1 * x ^ (2 * eps) * (L x i).sc.b' / ((D x i).R.k : ℝ) ≤ bTop x

  bT_le : ∀ x, x1 < x → ∀ i (t : (D x i).host.TT), ((L x i).bT t : ℝ) ≤ bTop x

  coverS : ∀ x, x1 < x → ∀ (i0 : Ix x) (u0 : ℕ), u0 < (D x i0).R.n →
    ∃ i : Ix x, (D x i).host.u0.val = u0 ∧
      ∀ (t : (D x i).host.TT) (t0 : (D x i0).host.TT),
        (t : (D x i).R.A).val = (t0 : (D x i0).R.A).val →
          (L x i).aT t = (L x i0).aT t0 ∧ (L x i).bT t = (L x i0).bT t0
def FamCore.ez {eps : ℝ} (Fm : FamCore eps) : ℝ := eps / Fm.J
def FamCore.Windows {eps : ℝ} (Fm : FamCore eps) (la : ℝ) : Prop :=
  ∀ y : ℝ, ∃ Y : ℝ, y ≤ Y ∧ ∀ x : ℝ, Y ≤ x → x ≤ Y ^ la → x ∈ Fm.Win
def FamCore.CoverAll {eps : ℝ} (Fm : FamCore eps) : Prop :=
  ∀ x, Fm.x1 < x → ∀ (i0 : Fm.Ix x) (u0 : ℕ) (a b : ℕ → ℤ), u0 < (Fm.D x i0).R.n →
    (∀ t ∈ Fm.TTn x, aWin (Fm.L x i0) (a t) ∧ (Fm.L x i0).sc.b' ≤ (b t : ℝ) ∧ (b t : ℝ) ≤ Fm.bTop x) →
    ∃ i : Fm.Ix x, (Fm.D x i).host.u0.val = u0 ∧
      ∀ t : (Fm.D x i).host.TT, (Fm.L x i).aT t = a (t : (Fm.D x i).R.A).val ∧
        (Fm.L x i).bT t = b (t : (Fm.D x i).R.A).val
def DFamCore : Type 1 := ∀ ε : ℝ, 0 < ε → ε < 1 / 52 → FamCore ε
end Formalism.MainNotions
end


