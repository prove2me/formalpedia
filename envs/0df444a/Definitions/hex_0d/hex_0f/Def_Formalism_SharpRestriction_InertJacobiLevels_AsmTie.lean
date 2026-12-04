-- Prove2me | Definitions.hex_0d.hex_0f.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmTie
-- name    : Formalism_SharpRestriction_InertJacobiLevels_AsmTie
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T04:19:40.418758+00:00
-- url     : https://prove2.me/theorems/0d0f09c4-6c1a-58e5-a274-449ac42d2f7d
-- title:
--   Asm Tie
-- statement:
--   Definitions and structural lemmas for Asm Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/AsmTie.lean

import Definitions.hex_71.hex_35.Def_Formalism_SharpRestriction_InertJacobiLevels_SecondTorsionCardPos
import Definitions.hex_93.hex_8f.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmErr
import Definitions.hex_ae.hex_78.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmKap
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK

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
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
structure CoreTie (R : Ranks) (H : Host R) (hc : ↥(R.Psi) → HCParam R) (sc : Scale) (Del : ℝ) (c : ℕ) : Prop where
  hw : 1 ≤ sc.w'' R.n
  c_le : (c : ℝ) ≤ 4 * ((R.k : ℝ) * (4 * Del))
  hcl : (R.k : ℝ) * (4 * Del) + ((R.k : ℝ) - 1) / 2 ≤ c
  hoff : ∀ g : ↥(R.Psi), (g : R.GG) ∉ H.topPlaces → ∀ i : Fin R.k,
    |(((hc g).u i : ℚ) : ℝ) - (((R.k : ℝ) - 1) / 2 - (i.1 : ℝ))| ≤ c
  hw1 : ∀ g, (c : ℝ) ≤ ej R (hc g) 1 - ((R.k : ℝ) + (2 * ((1 : ℕ) : ℝ) - 1) * ((R.t : ℝ) + 1)) / 2
  g_cls : ∀ i, H.cls (H.g i) = .splitK
def Core.Comparison₂ (X : Core) (sc : Scale) (Del : ℝ) (c : ℕ) : Prop := CoreTie X.1 X.2.1 X.2.2 sc Del c
structure RecMore (D : D7) (gatT : GatTies D) (sc : Scale) where

  mu_tw : ∀ w, D.what₂.muAt w = D.what₂.mu0 → ∀ L : SizeData₂ D, L.sc = sc → ∀ j, 1 ≤ j → j ≤ D.R.m → Fval L j w = 0

  Aj0 : ∀ w, D.what₂.muAt w = D.what₂.mu0 → ∀ j, 1 ≤ j → j ≤ D.R.m → D.what₂.Aj j w = 0

  S0 : Finset D.what₂.places.Pl

  mu_0 : ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → ((D.what₂.places.resChar w : ℕ) : ℝ) ≤ sc.X'' D.R.n ∨
    D.what₂.places.resChar w ∈ ({D.host.d, D.host.g 0, D.host.g 1} : Finset ℕ) ∨ w ∈ S0

  pos : ∀ (L : SizeData₂ D) (X : G.Inst D L), X.bs = bsA → L.sc = sc → PosHyp gatT X
end Formalism.MainNotions.Inhab
end


