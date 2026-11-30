-- Prove2me | Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffOneRealOfIdem
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffOneRealOfIdem
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T05:02:05.421147+00:00
-- url     : https://prove2.me/theorems/ba3e25df-b8ac-5d11-89f9-cccacd2976fa
-- title:
--   Coeff One Real Of Idem
-- statement:
--   Definitions and structural lemmas for Coeff One Real Of Idem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffOneRealOfIdem.lean

import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeMulLeftIdempotentGroupAlgebra
import Definitions.hex_ec.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriSubOnePow
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
noncomputable section
namespace GlobalTheory.BadCount
section Gen
variable {K : Type} [Field K] {G : Type} [Group G] [Fintype G]
end Gen
variable (D : D7)
end GlobalTheory.BadCount
namespace GlobalTheory.BadCount
abbrev sdg {A : Type} [AddCommMonoid A] {N : ℕ} (M : Matrix (Fin N) (Fin N) A) : A :=
  ∑ i ∈ Finset.range (N - 1), entN M i (i + 1)
variable (D : D7)
def extAt (k : Fin 2) (z : ∀ v : D.nd.PlG k, GL (Fin D.R.r) (ZMod (D.host.g k))) : G0g D.nd :=
  fun kv => if h : kv.1 = k then
    (Eq.rec (motive := fun k' _ => ∀ v : D.nd.PlG k', GL (Fin D.R.r) (ZMod (D.host.g k'))) z h.symm) kv.2 else 1
end GlobalTheory.BadCount
namespace GlobalTheory.BadCount
open Polynomial
variable (D : D7)
def phiAt (k : Fin 2) (ψ₀ : AddChar (ZMod (D.host.g k)) ℂ) (f : (ZMod (D.host.g k))[X])
    (u : GL (Fin D.R.r) (ZMod (D.host.g k))) : ℂ := by
  classical
  exact if IsUniUp (u : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g k))) then
    (ψ₀ (sdg (u : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g k)))))⁻¹ * (D.ntypes.eSer k f).coeff u⁻¹ else 0
open Classical in

def cardU (k : Fin 2) : ℂ :=
  haveI : NeZero (D.host.g k) := ⟨(D.host.g_prime k).ne_zero⟩
  ((Finset.univ.filter fun u : GL (Fin D.R.r) (ZMod (D.host.g k)) =>
    IsUniUp (u : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g k)))).card : ℂ)
end GlobalTheory.BadCount
namespace GlobalTheory.BadCount
open Polynomial
variable (D : D7)
end GlobalTheory.BadCount


