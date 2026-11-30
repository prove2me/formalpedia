-- Prove2me | Definitions.hex_e8.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_LocTypeOfSerParamLe
-- name    : Development_DiscreteGroups_GlobalIrreducibility_LocTypeOfSerParamLe
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:04:59.150219+00:00
-- url     : https://prove2.me/theorems/e8082698-9605-590a-b9fe-4c2dd0b5b208
-- title:
--   Loc Type Of Ser Param Le
-- statement:
--   Definitions and structural lemmas for Loc Type Of Ser Param Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LocTypeOfSerParamLe.lean

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace DiscreteGroups.sglob.DzType.Rt
open Polynomial GlobalTheory.GLq GlobalTheory.GLp Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders GlobalTheory.SerSys
open scoped Classical
attribute [local instance] GlobalTheory.SerSys.factTypePrime
variable {g : ℕ} [Fact g.Prime]
def SerParamLe (b : ℕ) (e : ∀ n : ℕ, (ZMod g)[X] → MonoidAlgebra ℂ (Gn g n)) (τ : Formalism.CyclotomicNorms.Fbar g →* ℂ)
    (ine : ∀ n, QRep g n → ℂ[X]) : Prop :=
  ∀ n, n ≤ b → ∀ (π : QRep g n), IrrSm π → ∀ f, (∃ v ∈ fixK1 π.ρ, actK π.ρ (e n f) v ≠ 0) →
    ine n π = ((Formalism.CyclotomicNorms.rootsBar f).map fun x => X - C (τ x)).prod
def LabParamLe (b : ℕ) (D : D7) (L : ∀ k, LabelDatum (D.host.g k)) (rc : Corr D) : Prop :=
  ∀ k v, SerParamLe b (eSerC (L k)) (L k).teich fun n π => D.naut.inePol (rc k v n π) (D.ntypes.tg k v)
end DiscreteGroups.sglob.DzType.Rt
end


