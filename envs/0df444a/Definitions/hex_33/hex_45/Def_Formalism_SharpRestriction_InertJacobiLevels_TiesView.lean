-- Prove2me | Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
-- name    : Formalism_SharpRestriction_InertJacobiLevels_TiesView
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T06:13:17.10206+00:00
-- url     : https://prove2.me/theorems/334569f9-e8f0-4df8-9fe1-a8e0b95da3f6
-- title:
--   Ties View
-- statement:
--   Definitions and structural lemmas for Ties View, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesView.lean

import Definitions.hex_21.hex_12.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesCore
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits
def viewD (D : D7) : GC.GD := ⟨D.R, ⟨D.host.TT, D.host.T2, D.host.u0, D.host.cls⟩, G.hP D⟩
def viewL {D : D7} (L : SizeData₂ D) : GC.GParameters (viewD D) := ⟨L.sc, L.Sc, L.etaSz⟩
def viewX {D : D7} {L : SizeData₂ D} (X : G.Inst D L) : GC.Inst (viewD D) (viewL L) where
  bs := X.bs
  bs_orb := X.bs_orb
  bs_step := X.bs_step
  off := X.off
  off_top := X.off_top
  off_thin := X.off_thin
  off_thick := X.off_thick
  kapI := X.kapI
  ep := X.ep
section View
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (a b : G.HH D → ℤ)
end View
structure GAll where
  D : GC.GD
  L : GC.GParameters D
  X : GC.Inst D L
  a : GC.HH D → ℤ
  b : GC.HH D → ℤ
namespace GAll
variable (A : GAll) (K : G.Consts)
def Xpp : ℝ := A.L.sc.X'' A.D.R.n
def wPartV (j tv p e : ℕ) : ℝ := GC.fill A.X A.b j (GC.partner A.D p (A.D.R.ofNat tv) e)
def TTPv (p : ℕ) : Finset ℕ := (GC.TTP A.X K A.a A.b p).image Formalism.HC.Frame.A.val
open Classical in

def gainTotV (p : ℕ) : ℝ :=
  if (p : ℝ) ≤ A.Xpp then 2 * Real.log p *
    ((if GC.IsResidueClassZero A.D p ∨ GC.IsSg A.D p then ∑ j ∈ GC.GParameters.lifts A.D, GC.gainP A.X K A.a A.b p j else 0) -
      GC.tauP A.X K A.a A.b p)
  else 0
open Classical in

def ioTotV (p : ℕ) : ℝ := if (p : ℝ) ≤ A.Xpp then 2 * Real.log p * GC.ioP A.X K A.a A.b p else 0
end GAll
def allOf {D : D7} {L : SizeData₂ D} (X : G.Inst D L) : GAll := ⟨viewD D, viewL L, viewX X, G.aL L, G.bL L⟩
section Tied
variable {D : D7} (L0 : SizeData₂ D) (X0 : G.Inst D L0) (K : G.Consts) (dr : Set ℕ)
  (len : D.what₂.Word → D.what₂.places.Pl → ℚ) (hw : 1 ≤ L0.sc.w'' D.R.n)
  (hg : ∀ i, ¬ (G.IsResidueClassZero D (D.host.g i) ∨ G.IsSg D (D.host.g i)))
  (hu : ∀ w, D.what₂.muAt w = D.what₂.mu0 → ∀ j, 1 ≤ j → j ≤ D.R.m → Fval L0 j w = 0)
end Tied
end Formalism.MainNotions.Inhab
end


