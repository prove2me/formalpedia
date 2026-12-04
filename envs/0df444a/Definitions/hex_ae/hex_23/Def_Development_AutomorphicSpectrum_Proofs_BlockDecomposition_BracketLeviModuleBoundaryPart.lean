-- Prove2me | Definitions.hex_ae.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketLeviModuleBoundaryPart
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketLeviModuleBoundaryPart
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T16:41:48.616217+00:00
-- url     : https://prove2.me/theorems/ae23a881-c56f-5e32-a89f-84709b4faadb
-- title:
--   Bracket Levi Module Boundary Part
-- statement:
--   Definitions and structural lemmas for Bracket Levi Module Boundary Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BracketLeviModuleBoundaryPart.lean

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_5d.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionPreservesSupportDegree
import Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
import Definitions.hex_6f.hex_7c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionIsGlRepresentation
import Definitions.hex_7b.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketWedgeFormula
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_add_left
import Theorems.hex_df.hex_43.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_add_right
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_anti
import Theorems.hex_11.hex_ef.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_lift_dm
import Theorems.hex_6b.hex_f6.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_mul
import Theorems.hex_ee.hex_d6.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_smul_right
import Theorems.hex_89.hex_8f.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_sum_right
import Theorems.hex_42.hex_d0.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_bracket_wedge_formula
import Theorems.hex_41.hex_49.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_dm_a
import Theorems.hex_8e.hex_1d.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_dm_c
import Theorems.hex_2a.hex_6e.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_swap3
import Theorems.hex_50.hex_30.Thm_PI_PrimeLogOverPWork_l3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace GlobalTheory.CompanionTheory.PairMult.LeviQ
open CompanionTheory.D.LK (Pos)
open CompanionTheory.RgExh.U (adC)
variable {n : ℕ}
def tw (i j : Lt n) : ℂ := if keyL j < keyL i then -1 else 1
variable {V : Type} [AddCommGroup V] [Module ℂ V]
open GlobalTheory.CompanionTheory.RealMult.TorC (br Dm br_mul br_add_left br_add_right br_smul_right br_sum_right br_anti dm_a dm_c bracket_wedge_formula
  br_lift_dm)
def Mt (s : Bool) (p q : Fin n) (l m : Lt n) : ℂ := if m.1 = (s == l.1) then adC p q l.2 m.2 else 0
def Sq (l1 l2 l3 : Lt n) : ℂ :=
  if l3.1 = (l1.1 == l2.1) then GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.tc l1.2 l2.2 l3.2 else 0
def cubicBoundaryPart (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] : Module.End ℂ (Cq n V) :=
  ∑ l1 : Lt n, ∑ l2 : Lt n, ∑ l3 : Lt n, Sq l1 l2 l3 • (creq l3 * annq l2 * annq l1)
def moduleBoundaryPart (E1 E2 : Fin n → Fin n → Module.End ℂ V) : Module.End ℂ (Cq n V) :=
  ∑ l : Lt n, (liftq n (Tl E1 E2 l) : Module.End ℂ (Cq n V)) * annq l
section Ops
variable (E1 E2 : Fin n → Fin n → Module.End ℂ V)
end Ops
section Abs
variable {R ι : Type*} [Ring R] [Algebra ℂ R] [Fintype ι] [DecidableEq ι] {a c : ι → R}
open GlobalTheory.CompanionTheory.RealMult.TorC (swap3)
end Abs
def eps (s : Bool) : ℂ := if s then 1 else -1
section Rel
variable {E1 E2 : Fin n → Fin n → Module.End ℂ V}
end Rel
end GlobalTheory.CompanionTheory.PairMult.LeviQ
namespace GlobalTheory.CompanionTheory.PairMult
open GlobalTheory.CompanionTheory.PairMult.LeviQ
end GlobalTheory.CompanionTheory.PairMult


