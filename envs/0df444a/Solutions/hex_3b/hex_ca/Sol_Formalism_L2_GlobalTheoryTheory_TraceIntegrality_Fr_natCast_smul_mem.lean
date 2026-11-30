-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.natCast_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:09:47.483507+00:00
-- url     : https://prove2.me/submissions/77ab857e-d289-4203-a94c-be1fc359123a

import Definitions.hex_7e.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrCore
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions Formalism.L2.GlobalTheoryTheory.Comp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
variable (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
theorem _root_.solution {Λ : Submodule (𝓞 E) (n → E)} (N : ℕ) {z : n → E ⊗[F] v.adicCompletion F}
    (hz : z ∈ lv v Λ) : (N : E ⊗[F] v.adicCompletion F) • z ∈ lv v Λ := by
  have := Submodule.smul_mem (lv v Λ) (N : intV E v) hz
  rwa [Subring.smul_def, Subring.coe_natCast] at this
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
