-- Prove2me | solution 1 for GlobalTheory.PrimIn.TiesA.of_dat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:30:38.503373+00:00
-- url     : https://prove2.me/submissions/ddfac585-9608-432d-b12d-9fd048dc28d6

import Mathlib
import Definitions.hex_9c.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlacesOfCondition
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_11.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodTypesOfTypesTrue
import Definitions.hex_bb.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertJunkColIn3
import Definitions.hex_e9.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfDat
import Theorems.hex_71.hex_7e.Thm_GlobalTheory_Hk3_inertJunk_colIn3
import Theorems.hex_4f.hex_d9.Thm_GlobalTheory_LiftRows_Inh_goodTypes_of_typesTrue
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PrimIn
variable {X : Stages} {px : PreX X.B.toPre} {I : ColIn X.B px} {hX : X.B.fields.Ok} {Tw : Top.TwDat X.B}
  {Wt : Set X.B.places.Pl}
theorem solution (z : Dat X I hX Tw Wt)
    (ok : (famR X I hX (usedOf I Tw Wt) z.Xg z.tr).fam3.Ok3 1) (hex : z.R.toRealDat.ExAt)
    (host : Formalism.IndefR.Links.HostHyp X.toD7) (par : ∃ L : SizeData₂ X.toD7, Nonempty (ParameterChoice' X.toD7 L))
    (ty : GlobalTheory.Mem.Top.TypesTrue X.toD7.ntypes z.R.C.P z.R.C.W) (ser : SerClause X.toD7)
    (w1 : ∀ w, (z.R.toCx3 z.F).W1 z.F.cr (z.R.num z.F 0 0) w → w ∈ z.R.twPl)
    (nV : 8 * X.toD7.R.f * X.toD7.R.r + 4 ≤ X.toD7.R.nV) : TiesA z.R z.F := by
  exact ⟨ok, z.pins.char, hex, host, par, X.B.ccK_top, z.pins.keep.guard,
    GlobalTheory.LiftRows.Inh.goodTypes_of_typesTrue z.pins.char.base.lev ty, ser,
    GlobalTheory.Hk3.inertJunk_colIn3 _ _ _ hX _ _ _ _ _ _, z.pins.trSem, z.pins.keep.std, z.pins.phs, w1, nV⟩
