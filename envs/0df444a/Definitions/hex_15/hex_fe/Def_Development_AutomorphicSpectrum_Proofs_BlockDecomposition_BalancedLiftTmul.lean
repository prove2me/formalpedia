-- Prove2me | Definitions.hex_15.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BalancedLiftTmul
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BalancedLiftTmul
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:35:05.641902+00:00
-- url     : https://prove2.me/theorems/15fe58ad-2b54-5a78-89f8-a1bfc3fe1399
-- title:
--   Balanced Lift Tmul
-- statement:
--   Definitions and structural lemmas for Balanced Lift Tmul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BalancedLiftTmul.lean

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_a4.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
universe w w'
namespace GlobalTheory.CompanionTheory.CosieveBC
section Pairing
variable (R : Type) [CommRing R] {ι : Type} {N : ι → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
def Bal {M : ι → Type w} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {P : Type w'} [AddCommGroup P]
    (p : ∀ i, N i → M i → P) : Prop :=
  (∀ i n n' x, p i (n + n') x = p i n x + p i n' x) ∧ (∀ i n x x', p i n (x + x') = p i n x + p i n x') ∧
    ∀ i (r : R) n x, p i (r • n) x = p i n (r • x)
variable {R}
variable {M : ι → Type w} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {P : Type w'} [AddCommGroup P]
def lift1 {p : ∀ i, N i → M i → P} (hp : Bal R p) (i : ι) : N i ⊗[R] M i →+ P :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun n => AddMonoidHom.mk' (p i n) (hp.2.1 i n))
      fun a b => AddMonoidHom.ext fun x => hp.1 i a b x)
    fun r n x => hp.2.2 i r n x
variable [Fintype ι] [DecidableEq ι]
def gmap {p : ∀ i, N i → M i → P} (hp : Bal R p) : (∀ i, N i ⊗[R] M i) →+ P :=
  ∑ i, (lift1 hp i).comp (Pi.evalAddMonoidHom _ i)
def tmap {M₂ : ι → Type w} [∀ i, AddCommGroup (M₂ i)] [∀ i, Module R (M₂ i)] (a : ∀ i, M i →ₗ[R] M₂ i) :
    (∀ i, N i ⊗[R] M i) →+ ∀ i, N i ⊗[R] M₂ i :=
  AddMonoidHom.mk' (fun t i => (a i).lTensor (N i) (t i)) fun s t => funext fun i => map_add _ _ _
end Pairing
end GlobalTheory.CompanionTheory.CosieveBC


