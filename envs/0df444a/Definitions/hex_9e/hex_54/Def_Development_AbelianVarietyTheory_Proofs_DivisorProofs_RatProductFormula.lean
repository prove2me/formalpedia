-- Prove2me | Definitions.hex_9e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatProductFormula
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatProductFormula
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:05:07.167292+00:00
-- url     : https://prove2.me/theorems/9e546c15-aa48-572b-a693-7312b5830756
-- title:
--   Rat Product Formula
-- statement:
--   Definitions and structural lemmas for Rat Product Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatProductFormula.lean

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.FixBound
def enorm {R : Type} [NormedRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : ℝ := ∑ i, ∑ j, ‖A i j‖
variable {p : ℕ} [Fact p.Prime]
def mulMap (K : IntermediateField ℚ_[p] (PadicAlgCl p)) : KQ p K 1 →+* PadicAlgCl p :=
  (Algebra.TensorProduct.productMap K.val (Qr p 1).val : K ⊗[ℚ_[p]] Qr p 1 →ₐ[ℚ_[p]] PadicAlgCl p).toRingHom
def E (G : HTGroup p) (g : Gr G 1) : ℝ :=
  enorm ((g.1 : Matrix (Fin 1) (Fin 1) (Qr p 1)).map (algebraMap (Qr p 1) (PadicAlgCl p))) +
    ∑ w, enorm ((g.2 w : Matrix (Fin G.n) (Fin G.n) (KQ p (G.Fw w) 1)).map (mulMap (G.Fw w)))
def Rw (G : HTGroup p) (w : Fin G.m) (c : G.C) : Matrix (Fin G.n) (Fin G.n) (PadicAlgCl p) :=
  (G.rho w c).map (algebraMap (G.Fw w) (PadicAlgCl p))
end GlobalTheory.FixBound


