-- Prove2me | Definitions.hex_b1.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T23:54:10.722959+00:00
-- url     : https://prove2.me/theorems/b1c0cc2e-6a6b-537b-ac4e-dabeeff6985e
-- title:
--   Set CApply Not Mem
-- statement:
--   Definitions and structural lemmas for Set CApply Not Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean

import Mathlib
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
noncomputable section
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH
namespace CellContract
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
def rem (I : ∀ k, Finset (ι k)) (p : Σ k, ι k) : ∀ k, Finset (ι k) :=
  Function.update I p.1 ((I p.1).erase p.2)
def addC (c : ∀ k, ι k) (I : ∀ k, Finset (ι k)) (k : K) : ∀ k, Finset (ι k) :=
  Function.update I k (insert (c k) (I k))
def setC (c : ∀ k, ι k) (T : Finset K) (I : ∀ k, Finset (ι k)) : ∀ k, Finset (ι k) :=
  fun j => if j ∈ T then {c j} else I j
variable {Ω : Type} [Field Ω]
def Good (y : (Σ k, ι k) → Ω) (I : ∀ k, Finset (ι k)) : Prop :=
  (∀ k, (I k).Nonempty) ∧ CellMeets y I
def Supp (y : (Σ k, ι k) → Ω) (f : (∀ k, Finset (ι k)) → Ω) : Prop :=
  ∀ I, ¬ Good y I → f I = 0
open Classical in

def dif (y : (Σ k, ι k) → Ω) (f : (∀ k, Finset (ι k)) → Ω) (I : ∀ k, Finset (ι k)) : Ω :=
  if Good y I then ∑ k, ∑ i ∈ I k, faceSign I k i • f (rem I ⟨k, i⟩) else 0
open Classical in

def coneOp (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (k : K) (f : (∀ k, Finset (ι k)) → Ω)
    (I : ∀ k, Finset (ι k)) : Ω :=
  if Good y I ∧ c k ∉ I k then faceSign (addC c I k) k (c k) • f (addC c I k) else 0
open Classical in

def projOp (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (T : Finset K) (f : (∀ k, Finset (ι k)) → Ω)
    (I : ∀ k, Finset (ι k)) : Ω :=
  if Good y I ∧ ∀ j ∈ T, (I j).card = 1 then f (setC c T I) else 0
variable {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k}
def homot (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (f : (∀ k, Finset (ι k)) → Ω) (I : ∀ k, Finset (ι k)) : Ω :=
  ∑ k, projOp y c (Finset.univ.filter (· < k)) (coneOp y c k f) I
open Classical in

def extC (m : ℕ) (t : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι m → Ω) (J : ∀ k, Finset (ι k)) : Ω :=
  if h : (∀ l, (J l).Nonempty) ∧ ∑ l, ((J l).card - 1) = m then t ⟨J, h⟩ else 0
variable (S : Type) [CommRing S] [Algebra S Ω]
end CellContract
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


