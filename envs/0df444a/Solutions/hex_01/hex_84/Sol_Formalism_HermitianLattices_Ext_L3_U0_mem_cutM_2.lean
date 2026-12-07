-- Prove2me | solution 2 for Formalism.HermitianLattices.Ext.L3.U0.mem_cutM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:37:54.375185+00:00
-- url     : https://prove2.me/submissions/dc363955-8192-4f15-82cb-29f57cf779ac

import Definitions.hex_96.hex_93.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsPrimitiveNorm
import Definitions.hex_5e.hex_ee.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsIsomScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.U0
open WA
variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
variable {S : Subring K} {π : K} {h : V →ₗ⋆[K] V →ₗ[K] K} {W : Submodule K V} {M : AddSubgroup V}
theorem solution {X v : V} : v ∈ cutM h M X ↔ v ∈ M ∧ h X v = 0 := by 
  exact Iff.rfl
