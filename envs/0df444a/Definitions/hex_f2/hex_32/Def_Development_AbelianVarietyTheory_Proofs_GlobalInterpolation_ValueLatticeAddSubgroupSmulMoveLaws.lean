-- Prove2me | Definitions.hex_f2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValueLatticeAddSubgroupSmulMoveLaws
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValueLatticeAddSubgroupSmulMoveLaws
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T08:11:47.944164+00:00
-- url     : https://prove2.me/theorems/f2328361-f377-4033-82ff-44b5b5ed1dac
-- title:
--   Value Lattice Add Subgroup Smul Move Laws
-- statement:
--   Definitions and structural lemmas for Value Lattice Add Subgroup Smul Move Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValueLatticeAddSubgroupSmulMoveLaws.lean

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LvT.ValEq
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
section Local
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
end Local
section Coeff
open Formalism.UG.P
def roundL {n : ℕ} (l : DomWeight n) (g : GL (Fin n) ℂ) :
    MvPolynomial (Fin n × Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ :=
  detPow ℂ n g (-l.detShift) • (Formalism.UG.dwAct ℂ n n g).toLinearMap
variable {D : D7}
def embO (D : D7) (w : D.what₂.places.Pl) : Ow D w →+* ℂ := D.what₂.embLL.comp (Ow D w).subtype
end Coeff
section Main
variable {D : D7} {u : D.what₂.Word} {X : Ch D u} {i : ℕ} {M : PtModel X i} (Co : M.Coord)
end Main
end GlobalTheory.LvT.ValEq


