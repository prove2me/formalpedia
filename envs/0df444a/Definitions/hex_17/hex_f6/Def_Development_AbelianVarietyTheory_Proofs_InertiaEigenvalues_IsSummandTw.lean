-- Prove2me | Definitions.hex_17.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSummandTw
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSummandTw
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:32:48.234139+00:00
-- url     : https://prove2.me/theorems/17f6260e-e071-4e89-a874-83ce2ff411e5
-- title:
--   Is Summand Tw
-- statement:
--   Definitions and structural lemmas for Is Summand Tw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSummandTw.lean

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_db.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDual1Dot
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodORingOfIntegers
import Theorems.hex_96.hex_95.Thm_GlobalTheory_JumpDual_loc_cont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition
noncomputable section
namespace GlobalTheory.Pass.LocDual
variable {D : D7} (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
def locU {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) (hM : Continuous fun g => M g) :
    GRep (Br.G D.nbr i w hw) ℚ_[D.nd.l i] (Br.LL D.nbr i w hw) (Br.OLL D.nbr i w hw) :=
  GlobalTheory.JumpDual.matG ℚ_[D.nd.l i] (Br.OLL D.nbr i w hw) (Br.loc D.nbr i w hw M)
    (GlobalTheory.JumpDual.loc_cont D i w hw M hM)
def IsSummandTw (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (Xs : Set (D.nd.X i))
    (X : GRep (Br.G D.nbr i w hw) ℚ_[D.nd.l i] (Br.LL D.nbr i w hw) (Br.OLL D.nbr i w hw)) : Prop :=
  ∃ (a : ℕ) (x : Fin a → ↥Xs) (j : X.V →ₗ[Br.LL D.nbr i w hw] (Fin a → Fin D.R.nV → Br.LL D.nbr i w hw)),
    Function.Injective j ∧
    (∀ g v, j (X.ρ g v) = fun b => (Br.loc D.nbr i w hw (rTwO D.nd i r (x b)) g).mulVec (j v b)) ∧
    ∃ C : Submodule (Br.LL D.nbr i w hw) (Fin a → Fin D.R.nV → Br.LL D.nbr i w hw),
      (∀ g, ∀ u ∈ C, (fun b => (Br.loc D.nbr i w hw (rTwO D.nd i r (x b)) g).mulVec (u b)) ∈ C) ∧
      IsCompl (LinearMap.range j) C
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL]
def DualLatLe (U U' : GRep G Qp LL O) (LT : Lattice (O := O) U.ρ) (P : U.V →ₗ[LL] U'.V →ₗ[LL] LL) (b : ℕ) : Prop :=
  ∃ LT' : Lattice (O := O) U'.ρ, IsDualLat1 PD LT LT' P ∧ finrank O ↥(latticeFiniteCohomology PD LT') + finrank O ↥LT.T ≤ b
end Gen
end GlobalTheory.Pass.LocDual
end


