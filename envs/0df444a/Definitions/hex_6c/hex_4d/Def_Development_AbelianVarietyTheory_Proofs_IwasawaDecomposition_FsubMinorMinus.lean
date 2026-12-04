-- Prove2me | Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:36:10.124656+00:00
-- url     : https://prove2.me/theorems/6c4d1af2-f757-5d1b-8a5d-26bb0b14ddc1
-- title:
--   Fsub Minor Minus
-- statement:
--   Definitions and structural lemmas for Fsub Minor Minus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FsubMinorMinus.lean

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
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
namespace GlobalTheory.JointHarm.DeltaEig
noncomputable def dg {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (a : ℕ) : ℂ :=
  if h : a < m then M ⟨a, h⟩ ⟨a, h⟩ else 1
variable {D : D7} {m n : ℕ}
end GlobalTheory.JointHarm.DeltaEig


