-- Prove2me | Definitions.hex_7b.hex_ea.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueInjectivityChar
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueInjectivityChar
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T16:04:21.251261+00:00
-- url     : https://prove2.me/theorems/7bea13fd-4a86-56c4-b1d3-1599eaf9bff3
-- title:
--   Residue Injectivity Char
-- statement:
--   Definitions and structural lemmas for Residue Injectivity Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/ResidueInjectivityChar.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
namespace GlobalTheory.IndefiniteRowSideFullHecke.ResidueInjectivityChar
section
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def VanishesOnLowest {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (U : MMap M) : Prop :=
  ∀ v : ∀ ρ, lowT M ρ, U (fun ρ => (v ρ : M.sm ρ)) = 0
def ResInjAt (R : RealDat D A Ks) : Prop :=
  ∀ i : Fin D.R.m, ∀ U ∈ R.Wall i (sg0 D A), VanishesOnLowest (R.MW i (sg0 D A)) U → U = 0
end
def ResInj : Prop :=
  ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks),
    R.toLevCh.Is A.μ0 → R.models_inf → R.models_order → ResInjAt R
section Basic₂
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
end Basic₂
end GlobalTheory.IndefiniteRowSideFullHecke.ResidueInjectivityChar
end


