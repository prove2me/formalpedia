-- Prove2me | Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:55:46.962525+00:00
-- url     : https://prove2.me/theorems/984e3823-df41-59f7-9eff-b0a931657fce
-- title:
--   Is Homogeneous Aeval Of Weighted
-- statement:
--   Definitions and structural lemmas for Is Homogeneous Aeval Of Weighted, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_2f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbCompEq
import Definitions.hex_23.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbeddingStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer
open Formalism.BasicNotions.DivX (md)
namespace GlobalTheory.HodgeTateGlobal
section General
end General
section Poly
variable {D : D7} {N : ℕ}
def liePow (j k : ℕ) : EmbC D → MvPolynomial (Vm D.what₂.Tau N) ℚ
  | Sum.inl τ => ∑ i ∈ univ.filter (fun i : Fin N => (i : ℕ) < j), X (Sum.inl (false, (τ, i))) ^ k
  | Sum.inr τ => ∑ i ∈ univ.filter (fun i : Fin N => j ≤ (i : ℕ)), (-X (Sum.inl (false, (τ, i)))) ^ k
def divDiff (k : ℕ) (r : Rt D.what₂.Tau N) : MvPolynomial (Vm D.what₂.Tau N) ℚ :=
  ∑ a ∈ range k, X (Sum.inl (false, r)) ^ a * X (Sum.inl (true, r)) ^ (k - 1 - a)
variable {p : ℕ} [Fact p.Prime] {rk : Emb D p → ℕ} (M : Mdl D p N rk) (rt : Bool × Rt D.what₂.Tau N → M.Z.LB)
end Poly
section Galois
variable {D : D7}
variable {p : ℕ} [Fact p.Prime]
end Galois
section Model
variable {D : D7} {XD : DivX D} (T : Loc D XD) {S : letI := D.host.cmStar; HSpace D.host.E} {κ : XD.Lev}
  (hS : HidaSetting D XD S κ) {p : ℕ} [Fact p.Prime] (la : XD.PlP p) (z : XD.Mp S κ p la)
include hS
end Model
variable {D : D7} {XD : DivX D} {P : Formalism.MainNotions.DIV.Align.PrinLev XD} {T : Loc D XD}
end GlobalTheory.HodgeTateGlobal
end


