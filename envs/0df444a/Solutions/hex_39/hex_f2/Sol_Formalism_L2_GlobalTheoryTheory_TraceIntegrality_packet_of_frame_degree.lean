-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.packet_of_frame_degree
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:52:06.875973+00:00
-- url     : https://prove2.me/submissions/62e7f982-703f-4e85-863c-e343d2a344bf

import Definitions.hex_f9.hex_c3.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_NfAllSelfEq
import Definitions.hex_f4.hex_cb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PacketOfFrameDegree
import Theorems.hex_c1.hex_ca.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_classMapT_of
import Theorems.hex_72.hex_0c.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_packetFamily_of_classMapT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col Formalism.BasicNotions.SkeletonIndexLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution (h : ∀ D, QFrameDeg D) : KudlaFamilyOfMinkowskiTransference := by
  exact packetFamily_of_classMapT fun D => classMapT_of (h D)
