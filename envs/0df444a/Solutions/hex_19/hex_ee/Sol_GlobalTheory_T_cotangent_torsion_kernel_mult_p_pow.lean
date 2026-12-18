-- Prove2me | solution 1 for GlobalTheory.T.cotangent_torsion_kernel_mult_p_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T23:56:30.28748+00:00
-- url     : https://prove2.me/submissions/cbfd8d67-7d53-47f1-bda0-94e5a02a972c

import Mathlib
import Definitions.hex_fd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentTorsionKernelMultPPow
import Mathlib
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpOverFstComp
import Definitions.hex_37.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSqZeroNaturality
import Definitions.hex_4f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityFamily
import Definitions.hex_e0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentTorsionKernelMultPPowStatement
import Theorems.hex_2c.hex_7d.Thm_P2M_GlobalTheory_OpenOmega_ker_cn__le_496fa3f9fb32


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory.SqZeroPt
open scoped GlobalTheory.SqZeroPt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.OpenOmega
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] (GG : PDivGroup p R) (θ : TorsionMap G GG) (n : ℕ) (hs : PtSurj θ n), Module.Finite R (Wmod G) → Module.Projective R (Wmod G) → (∀ l : Wmod G →ₗ[R] R, ∃ (v : TM R R ⟶ G) (h : zeroSec R R ≫ v = η[G]), ∀ w, Phi v h w = l w) → SpecProp θ n hs → ∀ w : Wmod G, cnθ θ n hs w = 0 → w ∈ (Ideal.span {(p : R) ^ n} • ⊤ : Submodule R (Wmod G)) := by
  first | exact @GlobalTheory.OpenOmega.ker_cnθ_le | exact GlobalTheory.OpenOmega.ker_cnθ_le | (intros; apply GlobalTheory.OpenOmega.ker_cnθ_le <;> assumption)
end _root_.GlobalTheory.T
