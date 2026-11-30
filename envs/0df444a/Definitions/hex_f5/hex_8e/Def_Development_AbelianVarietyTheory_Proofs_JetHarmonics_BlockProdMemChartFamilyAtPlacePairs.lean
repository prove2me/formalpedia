-- Prove2me | Definitions.hex_f5.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BlockProdMemChartFamilyAtPlacePairs
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BlockProdMemChartFamilyAtPlacePairs
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:49:02.89739+00:00
-- url     : https://prove2.me/theorems/f58e930f-7178-40a5-a971-854204b2c30d
-- title:
--   Block Prod Mem Chart Family At Place Pairs
-- statement:
--   Definitions and structural lemmas for Block Prod Mem Chart Family At Place Pairs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BlockProdMemChartFamilyAtPlacePairs.lean

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapParts
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdDetMemHaO
import Definitions.hex_a6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FlagOfLetterNumberingRowData
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind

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
namespace GlobalTheory.MemPair
section Blocks
open scoped BigOperators
open Classical Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj GlobalTheory.RowAt
variable {C : Type} [Field C] {V : VF C} {d : ℕ} [NeZero d] {I J : Fin 2 → Type}
  [∀ g, Fintype (I g)] [∀ g, Fintype (J g)] (X : RowData C V d I J) (F : RF.Flag X)
end Blocks
section Letters
open scoped BigOperators
open Classical Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj GlobalTheory.RowAt
variable {Ty : Type} (r : Ty → ℕ) {Orb : Type} {d : ℕ} (tau : Orb → Fin 2 → ZMod d → Ty)
abbrev Ix (o : Orb) (g : Fin 2) : Type := Σ a : ZMod d, Fin (r (tau o g a))
def toRow (w : WVO (Ix r tau)) : Σ τ : Ty, Fin (r τ) := ⟨tau w.1 w.2.1 w.2.2.1, w.2.2.2⟩
def toLet {n : ℕ} (x : Fin n × WVO (Ix r tau)) : Formalism.L2.Pj.Letter Ty r n :=
  ⟨tau x.2.1 x.2.2.1 x.2.2.2.1, x.2.2.2.2, x.1⟩
variable {C : Type} [Field C] {V : VF C} [NeZero d] [Fintype Orb]
def ind (C : Type) [Field C] {N n : ℕ} (col : Fin N → Fin n) (k : ℕ) (ρ : Fin k) (b : Fin n) : C :=
  if h : ρ.val < N then (if b = col ⟨ρ.val, h⟩ then 1 else 0) else 0
end Letters
section Main
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
end Main
end GlobalTheory.MemPair


