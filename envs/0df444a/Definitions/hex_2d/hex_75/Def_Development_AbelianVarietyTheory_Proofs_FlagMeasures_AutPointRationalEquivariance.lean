-- Prove2me | Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T03:57:23.992049+00:00
-- url     : https://prove2.me/theorems/2d758699-c125-40bb-bc41-7499beba0939
-- title:
--   Aut Point Rational Equivariance
-- statement:
--   Definitions and structural lemmas for Aut Point Rational Equivariance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutPointRationalEquivariance.lean

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
namespace GlobalTheory.PointEquivariance
section Transfer
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι K V) (X X' : InfinitePlace K → Matrix ι ι ℂ)
  (Φ : Submodule (𝓞 K) V ≃o Submodule (𝓞 K) V)
end Transfer
section Points
variable (I : AutInst) (x x' : I.GA)
  (Φ : Submodule (𝓞 I.E) (Fin I.n → I.E) ≃o Submodule (𝓞 I.E) (Fin I.n → I.E))
end Points
section Rational
variable (I : AutInst) (x a : I.GA) (γ : GL (Fin I.n) I.E)
def ratEquiv : (Fin I.n → I.E) ≃ₗ[I.E] (Fin I.n → I.E) :=
  LinearEquiv.ofLinear (Matrix.toLin' (γ : Matrix (Fin I.n) (Fin I.n) I.E))
    (Matrix.toLin' ((γ⁻¹ : GL (Fin I.n) I.E) : Matrix (Fin I.n) (Fin I.n) I.E))
    (by rw [← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one])
def ratIso : Submodule (𝓞 I.E) (Fin I.n → I.E) ≃o Submodule (𝓞 I.E) (Fin I.n → I.E) :=
  Submodule.orderIsoMapComap ((ratEquiv I γ).restrictScalars (𝓞 I.E))
end Rational
end GlobalTheory.PointEquivariance


