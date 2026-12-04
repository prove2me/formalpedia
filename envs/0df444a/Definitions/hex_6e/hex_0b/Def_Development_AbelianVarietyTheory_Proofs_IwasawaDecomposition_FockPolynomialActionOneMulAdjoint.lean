-- Prove2me | Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:35:57.261982+00:00
-- url     : https://prove2.me/theorems/6e0b5df3-eb13-563c-8716-c687bde6a8a7
-- title:
--   Fock Polynomial Action One Mul Adjoint
-- statement:
--   Definitions and structural lemmas for Fock Polynomial Action One Mul Adjoint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockPolynomialActionOneMulAdjoint.lean

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.JointHarm.FMul
open MvPolynomial Matrix Formalism.L2.DIV
section Lin
variable {σ : Type} [Fintype σ]
def lsub (M : Matrix σ σ ℂ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun v => ∑ w, C (M w v) * X w
end Lin
section Blocks
variable {m n : ℕ}
def blk (J k : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  (1 / 2 : ℂ) • (1 + J) * k + (1 / 2 : ℂ) • (1 - J)
variable {ι : Type} [DecidableEq ι]
def fmat (ε : ι → Fin m → Bool) (k : ι → Matrix (Fin m) (Fin m) ℂ) (u : ι → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (ι × Fin m × Fin n) (ι × Fin m × Fin n) ℂ :=
  Matrix.of fun w v => if w.1 = v.1 then
    (if ε v.1 v.2.1 = true then k v.1 w.2.1 v.2.1 * (u v.1)⁻¹ v.2.2 w.2.2
      else (k v.1)⁻¹ v.2.1 w.2.1 * u v.1 w.2.2 v.2.2) else 0
end Blocks
end GlobalTheory.JointHarm.FMul
namespace GlobalTheory.JointHarm
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section
variable {D : D7} {m n : ℕ}
end
end GlobalTheory.JointHarm
end


