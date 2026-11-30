-- Prove2me | Definitions.hex_03.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDeg
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDeg
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:10:21.846531+00:00
-- url     : https://prove2.me/theorems/03749980-4644-5949-a569-1e3ea62f678c
-- title:
--   Rows Deg
-- statement:
--   Definitions and structural lemmas for Rows Deg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean

import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Deg
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
open Classical in

def rows_KZ (D : D7) (u u' : D.what₂.Word) (Z : GramM D) : ℝ :=
  ∏ τ : D.what₂.Tau, if leadMinorE Z D.R.rS = 0 then 1 else
    (1 + ‖embS D τ (leadMinorE Z (D.R.rS + 1) / leadMinorE Z D.R.rS)‖ / Real.sqrt ((Tu D u : ℝ) * (Tu D u' : ℝ))) /
      Real.sqrt ((‖embS D τ (leadMinorE Z (D.R.rS + 1) / leadMinorE Z D.R.rS)‖ /
        Real.sqrt ((Tu D u : ℝ) * (Tu D u' : ℝ))) ^ 2 - 1)
def rows_KBound (Y : LoopTie D large₂ X u u' C1) (c : ℝ) : Prop :=
  ∀ t : D.s.Term u u', D.s.Gterm t ≠ 0 → D.s.relevant t →
    rows_Kt Y t ^ 2 ≤ 9 ^ D.R.f * HHZ D large₂.sc.b c (termGramMatrix X t) ^ 3
def rows_GamD (D : D7) (large₂ : SizeData₂ D) (Ca C2 : ℝ) : ℝ :=
  GamS D large₂ * Real.exp (C2 * (D.R.m : ℝ) ^ 6 * D.R.f * Real.log large₂.sc.b) ^ 2 * (Ca / D.R.k) ^ (D.R.k * D.R.f)
def rows_lam (D : D7) (large₂ : SizeData₂ D) (c Ca C2 Ch : ℝ) (q : ℕ) (Z : GramM D) : ℝ :=
  (HHZ D large₂.sc.b c Z ^ (c * (D.R.rS : ℝ) ^ 2)) ^ 2 *
    (GamS D large₂ * sizeZ D large₂.sc.b Ch Z ^ (C2 * (D.R.m : ℝ) ^ 2)) *
    (Real.exp (C2 * (D.R.m : ℝ) ^ 6 * D.R.f * Real.log large₂.sc.b) * sizeZ D large₂.sc.b Ch Z ^ (C2 * (D.R.m : ℝ) ^ 4)) ^ 2 *
    (Ca / D.R.k) ^ (D.R.k * D.R.f) * sizeZ D large₂.sc.b Ch Z ^ (-(2 * (q : ℝ) / ((D.R.rS : ℝ) + 1)))
def rows_alD (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (c Ca C2 Ch : ℝ) (q : ℕ) (Z : GramM D) : ℝ :=
  Real.sqrt (rows_lam D large₂ c Ca C2 Ch q Z /
    (wordPairGramNorm D u u' Z * rows_KZ D u u' Z ^ (2 * D.R.k) * (Tr D u)⁻¹ ^ (D.R.k * D.R.f)))
def rows_DeD (D : D7) (u u' : D.what₂.Word) (s : ℕ) (x y : GramM D) : ℝ :=
  (2 / gg D) ^ ((s - 2) * D.R.f) * Real.sqrt (wordPairGramProduct D u u' x * wordPairGramProduct D u u' y) * (Tr D u)⁻¹ ^ D.R.f *
    rows_KZ D u u' x * rows_KZ D u u' y
def rows_RD (D : D7) (large₂ : SizeData₂ D) (u : D.what₂.Word) (c Ca C2 Ch : ℝ) (s : ℕ) : ℝ :=
  (2 / gg D) ^ ((s - 2) * D.R.k * D.R.f) * ((D.R.k : ℝ) * D.host.v / (Real.exp 1 * Real.pi)) ^ (D.R.k * D.R.f) *
    (XiS D u (rows_P D large₂ c Ch ^ 2) c s *
      ((rows_P D large₂ c Ch ^ pairCountExponent D c s) ^ 2 * (rows_P D large₂ c Ch ^ (c * (D.R.rS : ℝ) ^ 2)) ^ 2 *
        (c * s * D.R.f) ^ (6 * s * D.R.f) * rows_GamD D large₂ Ca C2))
def rows_degB (D : D7) (large₂ : SizeData₂ D) (u : D.what₂.Word) (c Ca C2 Ch : ℝ) (s : ℕ) : ℝ :=
  rows_RD D large₂ u c Ca C2 Ch s * rows_Phi D large₂ c Ch ^ 2
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}
end Deg
end Formalism.MainNotions.BridgeLemma₂
end


