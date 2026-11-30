-- Prove2me | Definitions.hex_50.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmallTracesDvdSpanImage
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmallTracesDvdSpanImage
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T22:33:22.302375+00:00
-- url     : https://prove2.me/theorems/50a17fe1-8128-5c22-bc71-46cb95f08e52
-- title:
--   Small Traces Dvd Span Image
-- statement:
--   Definitions and structural lemmas for Small Traces Dvd Span Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmallTracesDvdSpanImage.lean

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_2c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteSemisimple
import Definitions.hex_d2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlSpanImageContinuousRepFiniteStatement
import Definitions.hex_16.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfTraceMulEqZeroSemisimpleRepStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N GlobalTheory.Cong GlobalTheory.PsChar
namespace GlobalTheory.SmallTrace
variable {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] {a : ℕ}
noncomputable def matOf (r : Γ →* GL (Fin a) (PadicAlgCl l)) (f : Γ →₀ ℤ_[l]) :
    Matrix (Fin a) (Fin a) (PadicAlgCl l) :=
  f.sum fun h c => ((algebraMap ℚ_[l] (PadicAlgCl l)) (c : ℚ_[l])) •
    ((r h : GL (Fin a) (PadicAlgCl l)) : Matrix (Fin a) (Fin a) (PadicAlgCl l))
end GlobalTheory.SmallTrace
namespace GlobalTheory.SmallTrace
variable {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] {a : ℕ}
end GlobalTheory.SmallTrace
namespace GlobalTheory.SmallTrace
variable {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] {a : ℕ}
end GlobalTheory.SmallTrace


