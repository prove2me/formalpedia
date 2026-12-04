-- Prove2me | Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
-- name    : Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T11:29:39.931403+00:00
-- url     : https://prove2.me/theorems/dc591ecb-1119-5bd3-9c22-4a04dec0e507
-- title:
--   Lower Tie Chain
-- statement:
--   Definitions and structural lemmas for Lower Tie Chain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL
section LcOne
open Formalism.BranchingDeterminantCap
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
end LcOne
end Formalism.L2.Ker
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL
section LcTen
open Formalism.BranchingDeterminantCap
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def tSpan {n : ℕ} (V : ι → Submodule ℂ (MvPolynomial (Fin n × Fin n) ℂ)) :
    Submodule ℂ (MvPolynomial (ι × Fin n × Fin n) ℂ) :=
  Submodule.span ℂ {p | ∃ f : ι → MvPolynomial (Fin n × Fin n) ℂ, (∀ τ, f τ ∈ V τ) ∧ p = Formalism.MainNotions.product_first_zeroth_parts.ten f}
end LcTen
end Formalism.L2.Ker
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL
section LcBr
open Formalism.BranchingDeterminantCap
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
def lcA : ℝ := ((cBr hN l s : ℤ) : ℝ) * kapBr ℝ hN l s / ((bFac (fun _ : Unit => nmB hN l s) : ℕ) : ℝ)
def lcB : ℝ := (fockF (nmJ hN l (nmB hN l s) (extremal ℂ n s)) (nmJ hN l (nmB hN l s) (extremal ℂ n s))).re /
  (fockF (extremal ℂ n s) (extremal ℂ n s)).re
end LcBr
section LcBrTen
open Formalism.BranchingDeterminantCap
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N n : ℕ} (hN : N = n + 1) (l : ι → DomWeight N) (s : ι → DomWeight n)
end LcBrTen
section LcFrame
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
end LcFrame
end Formalism.L2.Ker
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL
section LcFrameTen
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N n : ℕ} (hN : N = n + 1) (l : ι → DomWeight N) (s : ι → DomWeight n)
end LcFrameTen
section LcRec
open Formalism.MainNotions.product_first_zeroth_parts
variable {D : Formalism.BasicNotions.D7} {u : D.what₂.Word}
def lowerNormConst (D : Formalism.BasicNotions.D7) (u : D.what₂.Word) : ℝ :=
  ∏ τ, ((D.mem u).A.T : ℝ) ^ (-(Formalism.MainNotions.PrimeDegreeVariant.degZ (lamTr D u τ) (sgTr D u τ))) *
    (((cBr (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ) : ℤ) : ℝ) ^ 2 *
      kapBr ℝ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ))
def valNormAt (D : Formalism.BasicNotions.D7) (u : D.what₂.Word) (φ : Fn D u D.R.m) : ℝ :=
  ∑ c, ((Nat.card ((D.fm u).stabilizer₂ c) : ℝ))⁻¹ *
    ((D.fm u).ipV D.R.m ((D.fm u).til c) (φ ((D.fm u).til c)) (φ ((D.fm u).til c))).re
end LcRec
end Formalism.L2.Ker
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL
section LcLog
open Formalism.MainNotions.product_first_zeroth_parts
variable {D : Formalism.BasicNotions.D7} {u : D.what₂.Word}
end LcLog
end Formalism.L2.Ker


