-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.Comp.cT_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:55:13.133728+00:00
-- url     : https://prove2.me/submissions/d473b25b-fcf2-4cac-9f31-6417c12849cd

import Definitions.hex_0b.hex_95.Def_Formalism_LocalToGlobal_GlobalTheory_MemHatMapGlob
import Definitions.hex_0d.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_ExistsUnitaryOneDetEq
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Comp
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
theorem solution (σ : E →ₐ[F] E) {p q : Type} (Q : Matrix p q E) :
    cT (sigR σ (FiniteAdeleRing (𝓞 F) F)) (Q.map ιA) = (cT (σ : E →+* E) Q).map ιA := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
