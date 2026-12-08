-- Prove2me | solution 3 for Formalism.HermitianLattices.Ext.L3.HermitianSublattices.mem_entSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:30:29.144886+00:00
-- url     : https://prove2.me/submissions/b5c226e8-aedb-46b1-85f5-597a9e16f72d

import Mathlib
import Definitions.hex_79.hex_db.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CardFiberMulCardRange
import Definitions.hex_f5.hex_37.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CardLiftMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.HermitianSublattices
open Matrix
variable {A A' : Type*} [CommRing A] [StarRing A] [CommRing A'] [StarRing A']
variable {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]
theorem solution {J : Ideal A} {Y : Matrix m r A} : Y ∈ entSub m r J ↔ ∀ i j, Y i j ∈ J := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold entSub; first | tauto | simp_all | grind | aesop)
