-- Prove2me | solution 1 for GlobalTheory.JointHarm.DeltaEig.map_prod_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:18:58.471789+00:00
-- url     : https://prove2.me/submissions/fca23e85-1fef-451a-a57c-f10967ee8806

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.DeltaEig
variable {D : D7} {m n : ℕ}
namespace GlobalTheory.JointHarm.DeltaEig
theorem _root_.solution {R : Type} [CommRing R] [Algebra ℂ R] (φ : R →ₐ[ℂ] R) (S : Finset ℕ) (x : ℕ → R) (c : ℕ → ℂ)
    (d : ℕ → ℕ) (h : ∀ i ∈ S, φ (x i) = c i • x i) :
    φ (∏ i ∈ S, x i ^ d i) = (∏ i ∈ S, c i ^ d i) • ∏ i ∈ S, x i ^ d i := by
  rw [map_prod, ← Finset.prod_smul]
  exact Finset.prod_congr rfl fun i hi => by rw [map_pow, h i hi, smul_pow]
end GlobalTheory.JointHarm.DeltaEig
