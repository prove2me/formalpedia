-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Tr.itW_imp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:23:06.967299+00:00
-- url     : https://prove2.me/submissions/aace5782-7827-4775-9406-5b7466a38b15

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
theorem _root_.solution : ∀ V W S S' θ M M' ω pt It, @IsItW a.D V W S S' θ M M' ω pt It → @IsItW b.D ((V)) ((W)) ((S)) ((S')) ((θ)) ((ds b M)) ((ds b M')) ((ω)) ((pt)) ((It)) := fun V W S S' θ M M' ω pt It h =>
  { ne := (h.ne)
    bdd := (h.bdd)
    eqK := (h.eqK)
    eqg := (h.eqg)
    invK := (h.invK)
    invg := (h.invg) }
end GlobalTheory.Mem.R3.Tr
