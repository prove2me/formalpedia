-- Prove2me | solution 2 for GlobalTheory.Mem.Base.OtoLL_intE
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:57:46.49795+00:00
-- url     : https://prove2.me/submissions/0a6bb9b5-e19d-48bb-b616-1dffc109c108

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
attribute [instance] Pre.wordFin
attribute [instance] Base.instLL Base.nfLL Base.starLL Base.galLL
open GlobalTheory.Mem.Base
variable (B : Base)
theorem solution (x : 𝓞 B.host.E) : B.OtoLL (B.intE x) = B.embE (x : B.host.E) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
