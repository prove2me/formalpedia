-- Prove2me | Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:48:39.799991+00:00
-- url     : https://prove2.me/theorems/071f5971-de3e-5fb2-8225-57a9e6499ed5
-- title:
--   Rows ND
-- statement:
--   Definitions and structural lemmas for Rows ND, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean

import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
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
section ND
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
def rows_l (D : D7) (large₂ : SizeData₂ D) (c C2 Ch : ℝ) (q : ℕ) (Z : GramM D) : ℝ :=
  (HHZ D large₂.sc.b c Z ^ (c * (D.R.rS : ℝ) ^ 2)) ^ 2 *
    (GamS D large₂ * sizeZ D large₂.sc.b Ch Z ^ (C2 * (D.R.m : ℝ) ^ 2)) *
    sizeZ D large₂.sc.b Ch Z ^ (-(2 * (q : ℝ) / ((D.R.rS : ℝ) + 1)))
def rows_P (D : D7) (large₂ : SizeData₂ D) (c Ch : ℝ) : ℝ := large₂.sc.b ^ pairCountExponentShift D c Ch
def rows_al (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (c C2 Ch δ : ℝ) (q : ℕ) (Z : GramM D) : ℝ :=
  Real.sqrt (rows_l D large₂ c C2 Ch q Z * ((1 + δ) * rDD D u') / wordPairGramNorm D u u' Z)
def rows_DeZ (D : D7) (u u' : D.what₂.Word) (s : ℕ) (x y : GramM D) : ℝ :=
  (2 / gg D) ^ ((s - 1) * D.R.f) * Real.sqrt (wordPairGramProduct D u u' x * wordPairGramProduct D u u' y)
def rows_R (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (c Ch δ : ℝ) (s : ℕ) : ℝ :=
  (2 / gg D) ^ ((s - 1) * D.R.k * D.R.f) * ((D.R.k : ℝ) * D.host.v / (Real.exp 1 * Real.pi)) ^ (D.R.k * D.R.f) *
    (XiS D u (rows_P D large₂ c Ch ^ 2) c s *
      ((rows_P D large₂ c Ch ^ pairCountExponent D c s) ^ 2 * (rows_P D large₂ c Ch ^ (c * (D.R.rS : ℝ) ^ 2)) ^ 2 *
        (c * s * D.R.f) ^ (6 * s * D.R.f) * GamS D large₂)) * ((1 + δ) * rDD D u')
def rows_Phi (D : D7) (large₂ : SizeData₂ D) (c Ch : ℝ) : ℝ := (41 ^ D.R.f * rows_P D large₂ c Ch ^ 3) ^ ((D.R.rS + 1) ^ 2)
def rows_ndB (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (c Ch δ : ℝ) (s : ℕ) : ℝ :=
  rows_R D large₂ u u' c Ch δ s * rows_Phi D large₂ c Ch ^ 2
structure rows_Hyps (Y : LoopTie D large₂ X u u' C1) (C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ) (q : ℕ) : Prop where
  hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A
  hC3 : UnitaryVolumeMass.MeanFlagPairCount D large₂ u u' C' Cl Cg cb Cu cT CT C0 A 3 c
  hHH : UnitaryVolumeMass.stHH D large₂ u u' C' Cl Cg cb Cu cT CT C0 A c
  hV : VanishingOnXAndXPlus.TermVolumeSmallCellBound D large₂ X u u' C1 Y C' Cl Cg cb Cu cT CT C0 A c
  hDEC : VanishingOnXAndXPlus.adm26 D large₂ C' Cl Cg cb Cu cT CT C0 A C1 Cpr Ca Ch δm
  ha : VanishingOnXAndXPlus.PlaneWaveLetters D
  hb : VanishingOnXAndXPlus.PlaneWaveIsometry D large₂ C' Cl Cg cb Cu cT CT C0
  hp : VanishingOnXAndXPlus.L2LossProductBound D large₂ C' Cl Cg cb Cu cT CT C0 A Ca C2 Ch
  hpp : VanishingOnXAndXPlus.AbsoluteLossProductBound D large₂ C' Cl Cg cb Cu cT CT C0 A Ca C2 Ch
  h6 : VanishingOnXAndXPlus.adm6 D large₂ C' Cl Cg cb Cu cT CT C0 δ
  hδ : 0 ≤ δ
  hThA : VanishingOnXAndXPlus.adm14 D u u'
  hT : TermPtsTie X Y
  hG0 : @LatticeDeterminantFactorization D X u u'
  hE : wordPairEntriesInLattice X u u'
  hc : 0 ≤ c
  hCh : 0 ≤ Ch
  hdim : 0 < dimPi (hc := D.hcW) u
  hq : (q : ℝ) ≤ Cpr * D.R.k * (D.R.m : ℝ) ^ 2
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}
end ND
end Formalism.MainNotions.BridgeLemma₂
end


