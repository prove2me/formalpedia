-- Prove2me | Definitions.hex_92.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_BoundaryKernel_Formal
-- name    : Development_EtaleCohomology_EtaleSheaves_BoundaryKernel_Formal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:51:54.652096+00:00
-- url     : https://prove2.me/theorems/92f67e4d-eb6e-59dc-bfdd-d4845b8a5361
-- title:
--   Formal
-- statement:
--   Definitions and structural lemmas for Formal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BoundaryKernel/Formal.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite
namespace LateralTheory.E.H0Kernel
universe w v u
section Hom
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
open DerivedCategory HomologicalComplex
end Hom
section Sh
variable {S : Type u} [Category.{0} S] (J : GrothendieckTopology S) (R : Type 1) [Ring R]
abbrev FP : S ⥤ Sᵒᵖ ⥤ ModuleCat.{1} R :=
  yoneda ⋙ (Functor.whiskeringRight Sᵒᵖ (Type 0) (ModuleCat.{1} R)).obj (uliftFunctor.{1, 0} ⋙ ModuleCat.free R)
variable {R} in

def gen {U V : S} (a : V ⟶ U) : ((FP R).obj U).obj (op V) := ModuleCat.freeMk (R := R) (ULift.up a)
end Sh
end LateralTheory.E.H0Kernel


