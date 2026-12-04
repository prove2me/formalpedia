-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Tr.inertTie_imp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:34:49.197604+00:00
-- url     : https://prove2.me/submissions/914490ea-7e35-4efa-bf32-1abd34d0c45e

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceModelImp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.L2.Pj Formalism.L2.Host
open GlobalTheory GlobalTheory.Mem
open GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {C : Cols B} {a : Late B C} (b : Late B C)
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
set_option linter.unusedVariables false
namespace GlobalTheory.Mem.R3.Tr
theorem _root_.solution : ∀ G i1 i2 P I Ty T m A x1 x2 x3, @Bridge.InertTie a.D G i1 i2 P I Ty T m A x1 x2 x3 → @Bridge.InertTie b.D G i1 i2 P I Ty T m ((A)) ((x1)) ((x2)) ((x3)) := fun G i1 i2 P I Ty T m A x1 x2 x3 h =>
  { plI_inj := (h.plI_inj)
    okI := (h.okI) }
end GlobalTheory.Mem.R3.Tr
