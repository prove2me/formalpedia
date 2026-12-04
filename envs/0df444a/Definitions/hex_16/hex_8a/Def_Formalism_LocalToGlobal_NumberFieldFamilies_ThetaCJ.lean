-- Prove2me | Definitions.hex_16.hex_8a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCJ
-- name    : Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCJ
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T12:34:59.539489+00:00
-- url     : https://prove2.me/theorems/168aeb74-cdba-544f-80f8-c33b780dfe1c
-- title:
--   Theta CJ
-- statement:
--   Definitions and structural lemmas for Theta CJ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCJ.lean

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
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
open scoped TensorProduct ContDiff
namespace Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
end Gen
variable {D : D7}
variable {V W : HSp D}
theorem actHom_add (g : GA D V) (h : GA D W) (x y : WA V W) :
    actHom V W g h (x + y) = actHom V W g h x + actHom V W g h y := by
  unfold actHom
  split_ifs <;> rw [Matrix.mul_add, Matrix.add_mul]
variable (D) in

def iE : AE D := mkAE (fun _ => Complex.I) 0
def fockJ (s : GA D V) (t : GA D W) : WA V W →+ WA V W :=
  AddMonoidHom.mk' (fun x => iE D • actHom V W s t x) fun x y => by rw [actHom_add, smul_add]
end Formalism.L2.Fam.ThC
end


