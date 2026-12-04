-- Prove2me | Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T20:35:52.954253+00:00
-- url     : https://prove2.me/theorems/b5765a2b-1d42-558c-b57a-120684c3d65f
-- title:
--   Links Exist W
-- statement:
--   Definitions and structural lemmas for Links Exist W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinksExistW.lean

import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Gen
open Formalism.IndefR.PeterssonHilbertSpace
variable {X : Type} [AddCommGroup X] [Module ℂ X]
end Gen
def IdemClass {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {D : D7} (A : FamIn D.what₂.LL G Pl0 T D.R.m) : Prop :=
  ∀ a b : G, (idemOf A.X).coeff (a * b * a⁻¹) = (idemOf A.X).coeff b
section Main
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.PeterssonHilbertSpace Formalism.IndefR.Eqv
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
end Main
section Weak
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull Formalism.IndefR.Fin Formalism.IndefR.Eqv
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {F : Face D A}
namespace RealDat
variable {R : RealDat D A Ks}
end RealDat
end Weak
end Formalism.IndefR.Links
end


