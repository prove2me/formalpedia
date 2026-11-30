-- Prove2me | Definitions.hex_e9.hex_2f.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_SymOfMul
-- name    : Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_SymOfMul
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:24:14.58012+00:00
-- url     : https://prove2.me/theorems/e92feb14-0b51-5b53-b321-bd347259a2cc
-- title:
--   Sym Of Mul
-- statement:
--   Definitions and structural lemmas for Sym Of Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/RealTraceClifford/SymOfMul.lean

import Mathlib
import Definitions.hex_d3.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifMod
import Definitions.hex_cb.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_CfBasic
import Definitions.hex_07.hex_b9.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_SgSmul
import Definitions.hex_90.hex_19.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_DominantRearrangementProperties
import Theorems.hex_6d.hex_95.Thm_UpperTheory_RealTr_cfBasic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD UpperTheory.RealTr
open Formalism.REAL (GlRel IsWeight KHighest Cas)
theorem ex_add' {n : ℕ} (x y : Wt n) : ex (x + y) = ex x * ex y := (UpperTheory.RealTr.cfBasic n).1 x y
theorem ex_zero' {n : ℕ} : ex (0 : Wt n) = 1 := (UpperTheory.RealTr.cfBasic n).2.1
def tw {n : ℕ} (w : Equiv.Perm (Fin n)) : FR n →ₐ[ℂ] FR n :=
  AddMonoidAlgebra.lift ℂ (FR n) (Wt n)
    { toFun := fun x => ex (x.toAdd ∘ w)
      map_one' := ex_zero'
      map_mul' := fun x y => by rw [← ex_add']; rfl }


