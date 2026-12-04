-- Prove2me | Definitions.hex_49.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueClassSumOfSeriesTotal
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueClassSumOfSeriesTotal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T22:52:31.572266+00:00
-- url     : https://prove2.me/theorems/490bba64-2da6-5053-b5f7-ec24293e2987
-- title:
--   Exists Unique Class Sum Of Series Total
-- statement:
--   Definitions and structural lemmas for Exists Unique Class Sum Of Series Total, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsUniqueClassSumOfSeriesTotal.lean

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Definitions.hex_f0.hex_bd.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_AdelicNormWeight
import Definitions.hex_8a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsNatMulInt
import Definitions.hex_30.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsValueBelow
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ClassSumCompare
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.AdelicNormWeight
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
def flip {X K : Type} [Neg X] (φ : X → K) : X → K := fun x => φ (-x)
section Reps
variable {n : ℕ}
def ords {ι : Type} (J : Subgroup (UA E n)) (h : ι → UA E n) : ι → ℕ := fun i => Nat.card (stab J (h i))
def lats {ι : Type} (h : ι → UA E n) : ι → GenLat E n := fun i => latOf (h i)
end Reps
section Sums
variable {n : ℕ} {ι : Type} [Fintype ι] {T : Type} [AddCommGroup T] [Module c.F T]
variable {Xo c}
def coverCoeff (d : DeltaDat Xo c n) (φ : (Fin n → ConjQ Dw l) → c.F) (φδ : (Fin n → LaJ Xo c d) → c.F) :
    (Fin n → LevQ Dw d.l₂) → c.F :=
  fun q => d.eF.symm (phiHat d.c₂ (flip (coverDatum d φ φδ)) q)
def twist (d : DeltaDat Xo c n) (g : Rul d.Xo₂ d.c₂) : DeltaDat Xo c n := { d with cδ := d.cδ * g }
abbrev Tested {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) : Prop :=
  FromTest (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) y
variable (Xo c)
end Sums
end GlobalTheory.ClassSumCompare


