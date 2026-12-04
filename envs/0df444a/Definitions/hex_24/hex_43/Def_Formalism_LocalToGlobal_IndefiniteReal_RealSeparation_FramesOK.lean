-- Prove2me | Definitions.hex_24.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_FramesOK
-- name    : Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_FramesOK
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T20:36:16.890232+00:00
-- url     : https://prove2.me/theorems/2443284f-995b-52a6-a057-e782dfbc73ec
-- title:
--   Frames OK
-- statement:
--   Definitions and structural lemmas for Frames OK, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/FramesOK.lean

import Definitions.hex_11.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NormalFrame0
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links NumberField
namespace Formalism.IndefR.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def betaY (Rl : RealDat3 D A3 Ks) (j : ℕ) : GL (Fin (D.sp.Y j).rank) (EAf D) :=
  if h : j ≤ D.R.m then
    (show GL (Fin (Yc D j).rank) (EAf D) = GL (Fin (D.sp.Y j).rank) (EAf D) by
      show GL (Fin (D.sp.Y (min j D.R.m)).rank) (EAf D) = _
      rw [Nat.min_eq_left h]) ▸ Rl.βY j
  else 1
def IsDPlaces (Sd : Finset (Pl D.host.E)) : Prop :=
  (∀ PP ∈ Sd, ¬ Lev.IsConjPl (D := D) PP PP ∧ ((D.host.d : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) ∧
  (∀ PP ∈ Sd, ∀ PP' ∈ Sd, Lev.IsConjPl (D := D) PP PP' → PP = PP') ∧
  ∀ PP : Pl D.host.E, ¬ Lev.IsConjPl (D := D) PP PP → ((D.host.d : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal →
    PP ∈ Sd ∨ ∃ PP' ∈ Sd, Lev.IsConjPl (D := D) PP PP'
open Classical in

def FramesOK (Rl : RealDat3 D A3 Ks) (Sd : Finset (Pl D.host.E)) : Prop :=
  ∃ (e ev : ∀ j : ℕ, ℕ → Fin (D.sp.Y j).rank → D.host.E) (z : ∀ j : ℕ, Fin (D.sp.Y j).rank → D.host.E)
    (κ : ℕ → ℕ → D.host.E) (s : ℕ → D.host.E),
    (∀ t : T, NormalFrames (betaY Rl) e ev z κ s (Rl.Pg ∪ Rl.Q t ∪ Sd) Rl.Pg ∧
      NormalFrame0 (betaY Rl 0) (Rl.Pg ∪ Rl.Q t ∪ Sd) Rl.Pg) ∧
    ∀ i : Fin D.R.m, ∃ (eW : Fin (D.sp.Y 0).rank ≃ Fin (D.sp.W ((i : ℕ) + 1)).rank)
      (ι : GL (Fin (D.sp.W ((i : ℕ) + 1)).rank) (EAf D)),
      VertexAt ((i : ℕ) + 1) (betaY Rl 0) (Rl.βW i) eW ι Rl.Pg
end Formalism.IndefR.Mi
end


