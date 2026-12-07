-- Prove2me | solution 1 for UpperTheory.GalC.Tr.large_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:21:10.916212+00:00
-- url     : https://prove2.me/submissions/4f32fa0b-e98e-49df-a461-b2db0f40cc18

import Definitions.hex_63.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_OptInEqSome
import Definitions.hex_40.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_InCongruenceModuleJeReCutTOfRestrict
import Definitions.hex_eb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsGiveDimensionStatement
import Definitions.hex_ab.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_Tie0CutOfTie0
import Theorems.hex_98.hex_e9.Thm_UpperTheory_GalC_Tr_z_iff
import Theorems.hex_1a.hex_68.Thm_UpperTheory_GalC_Tr_hypO_cut
import Theorems.hex_20.hex_45.Thm_UpperTheory_GalC_Tr_live_of
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_d4.hex_98.Thm_UpperTheory_GalC_isChoice_cut
import Theorems.hex_63.hex_02.Thm_UpperTheory_GalC_setting_cut
import Theorems.hex_f4.hex_e1.Thm_UpperTheory_GalC_span_cut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Tr
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.NRows
variable {D : D7} {c : CutD D}
namespace UpperTheory.GalC.Tr
theorem _root_.solution (h : GlobalTheory.CoefDuty.Large D) : GlobalTheory.CoefDuty.Large (cut D c) := by
  refine ⟨hypO_cut h.1, fun i x => h.2.1 i.1 x.1, fun i hl => ?_⟩
  obtain ⟨r, ρ, hr, A, i1, i2, i3, i4, i5, i6, i7, TA, repA, ρA, χA, hE, hS, hC⟩ := h.2.2 i.1 (live_of hl)
  haveI : Nonempty (c.Xs i.1) := (c.ne i.1 i.2).to_subtype
  refine ⟨fun x => r x.1, fun x => ρ x.1, fun x => hr x.1, A, i1, i2, i3, i4, i5, i6, i7, Alg.cutT TA (c.Xs i.1),
    fun x => repA x.1, fun x => ρA x.1, χA,
    ⟨hE.1, span_cut (O := D.nd.O i.1) (TO := D.nd.T i.1) (c.Xs i.1) hE.2.1, fun x => hE.2.2.1 x.1, fun x hx => hE.2.2.2.1 x.1 ((z_iff i x).1 hx), hE.2.2.2.2⟩,
    setting_cut _ (fun y hy => (z_iff i y).1 hy) hS, fun π hπ => ?_⟩
  obtain ⟨g0, L, eB, e1, X0, a, b, d⟩ := hC π.1 ((z_iff i π).1 hπ)
  exact ⟨g0, L, fun y => eB y.1, fun y => e1 y.1, fun y => X0 y.1, a, isChoice_cut _ b, fun x => d x.1⟩
end UpperTheory.GalC.Tr
