-- Prove2me | Definitions.hex_f3.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalOf
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ScalOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:01:58.008823+00:00
-- url     : https://prove2.me/theorems/f3cc0678-8c0f-5afd-a819-0c9c83e80f75
-- title:
--   Scal Of
-- statement:
--   Definitions and structural lemmas for Scal Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ScalOf.lean

import Mathlib
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
namespace GlobalTheory.BigOn
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
section Any
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def scalOf (R : RealDat D A Ks) (F : Face D A) : (type_of% R.lam) × ℝ :=
  haveI : Nonempty ((type_of% R.lam) × ℝ) := ⟨(R.lam, 0)⟩
  Classical.epsilon fun q => (reScal R q.1 q.2).Char F
def charOf (R : RealDat D A Ks) (F : Face D A) : RealDat D A Ks := reScal R (scalOf R F).1 (scalOf R F).2
end Any
variable {J : CoreJ D} [Algebra J.Q.c.F D.what₂.LL] {R : RealDat D A J.Q.c.F}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
set_option maxHeartbeats 1000000 in

def reFw (fw : FWTie J R κ v₀) (F : Face D A) : FWTie J (charOf R F) κ v₀ := { fw with }
set_option maxHeartbeats 1000000 in

def reOM {i : Fin D.R.m} (O : OMDat J.toCore R i Unit (fun _ => A.μ0)) (F : Face D A) :
    OMDat J.toCore (charOf R F) i Unit (fun _ => A.μ0) := { O with }
end GlobalTheory.BigOn
end


