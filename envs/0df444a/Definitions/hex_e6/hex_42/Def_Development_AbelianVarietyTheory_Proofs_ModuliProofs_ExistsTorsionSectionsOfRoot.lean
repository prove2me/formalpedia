-- Prove2me | Definitions.hex_e6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionSectionsOfRoot
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionSectionsOfRoot
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T10:18:08.926765+00:00
-- url     : https://prove2.me/theorems/e6428212-b3eb-5461-a360-52edee0a4668
-- title:
--   Exists Torsion Sections Of Root
-- statement:
--   Definitions and structural lemmas for Exists Torsion Sections Of Root, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsTorsionSectionsOfRoot.lean

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_29.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenOfIsLocallyNoetherian
import Definitions.hex_f4.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelCoverField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
namespace GlobalTheory.TorsionSections
open GlobalTheory.LevCover
section Lattice
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
  {k : Type} [Field k] {Q : Type} [Group Q] {act : 𝓞 E → Q → Q} {pr : ℕ → Q → Q → kˣ → Prop}
def PtCond (I : TateIso D k Q act pr) (M : ℕ) (w : kˣ) (e f : 𝓞 E) {J : Type} (rep : J → D.La) (a b : D.La)
    (y : Q) : Prop :=
  y ^ M = 1 ∧ act e y = I.ev M (e • a) ∧ ∀ j, pr M y (I.ev M (f • rep j)) (w ^ D.EF b (f • rep j))
variable (I : TateIso D k Q act pr) {M : ℕ} (hM : 0 < M) {w : kˣ} (hw : IsPrimitiveRoot w M) {e f t : 𝓞 E}
  (ht : e * (1 - e) = M * t) (hf : ∀ x c, D.EF x (f • c) = D.EF ((1 - e) • x) c) {J : Type} {rep : J → D.La}
  (hrep : ∀ a, ∃ j d, a = rep j + M • d)
end Lattice
section Clopen
variable {S : Scheme.{0}}
end Clopen
section Object
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {B F : Type} [CommRing B] [Field F] {b : Base l B} {S : Scheme.{0}} {s : S ⟶ Sp B}
def SecCond (o : Obj D l b s) (sF : S ⟶ Sp F) (z : Fˣ) (e f : 𝓞 E) {J : Type} (rep : J → D.La) (a a' : D.La)
    (T : Over S) (y : T ⟶ o.t.G) : Prop :=
  y ^ l.M = 1 ∧ y ≫ o.t.act.act e = toUnit T ≫ o.eta (e • a) ∧
    ∀ j, Out.WeilIs o.t.G o.t.PP.L l.M y (toUnit T ≫ o.eta (f • rep j))
      (Units.map (fnOn (T.hom ≫ sF)).toMonoidHom (z ^ D.EF a' (f • rep j)))
end Object
end GlobalTheory.TorsionSections
namespace GlobalTheory
open LevCover TorsionSections
end GlobalTheory


