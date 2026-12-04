-- Prove2me | Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T16:29:07.759923+00:00
-- url     : https://prove2.me/theorems/40def7c9-8ae0-59f0-9fee-1756440b89dd
-- title:
--   Levi Action Commutes With Total Boundary
-- statement:
--   Definitions and structural lemmas for Levi Action Commutes With Total Boundary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithTotalBoundary.lean

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_4f.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OrderedCreationCommutesPastLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
open Formalism.REAL (GlRel KHighest IsWeight qdet Tm qminor)
open CompanionTheory.D.LK (Pos Cn ann cre lift bd cpt allT wt ev)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open GlobalTheory.CompanionTheory.RgCOBlock
noncomputable section
namespace GlobalTheory.CompanionTheory.RgCOBlock.LeviBd
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
def tc (i j k : Pos n) : ℂ := if i.1.2 = j.1.1 ∧ k.1.1 = i.1.1 ∧ k.1.2 = j.1.2 then 1 else 0
def S1 (E : Fin n → Fin n → Module.End ℂ V) : Module.End ℂ (Cn n V) :=
  ∑ i : Pos n, (lift n (E i.1.1 i.1.2) : Module.End ℂ (Cn n V)) * ann i
def Wt3 (V : Type) [AddCommGroup V] [Module ℂ V] (a b m : Pos n) : Module.End ℂ (Cn n V) := cre m * ann b * ann a
def S2 (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] : Module.End ℂ (Cn n V) :=
  ∑ i : Pos n, ∑ j : Pos n, ∑ k : Pos n, tc i j k • Wt3 V i j k
def Dc (p q : Fin n) (a b m : Pos n) : ℂ :=
  ∑ k : Pos n, tc a b k * adC p q k m - ∑ j : Pos n, tc a j m * adC p q b j - ∑ i : Pos n, tc i b m * adC p q a i
section Coeff
variable {lev : Fin n → ℕ} {p q : Fin n}
def cX (p q : Fin n) (a b m : Pos n) : ℂ :=
  if a.1.2 = b.1.1 ∧ q = a.1.1 ∧ m.1.1 = p ∧ m.1.2 = b.1.2 then 1 else 0
def cY (p q : Fin n) (a b m : Pos n) : ℂ :=
  if a.1.2 = b.1.1 ∧ b.1.2 = p ∧ m.1.1 = a.1.1 ∧ m.1.2 = q then 1 else 0
def cZ (p q : Fin n) (a b m : Pos n) : ℂ :=
  if a.1.2 = p ∧ q = b.1.1 ∧ m.1.1 = a.1.1 ∧ m.1.2 = b.1.2 then 1 else 0
end Coeff
end GlobalTheory.CompanionTheory.RgCOBlock.LeviBd


