-- Prove2me | Definitions.hex_ac.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_RedGalBase
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_RedGalBase
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T05:49:04.006483+00:00
-- url     : https://prove2.me/theorems/ac1f02a6-5ae3-50b2-b9c3-9588dd1203d9
-- title:
--   Red Gal Base
-- statement:
--   Definitions and structural lemmas for Red Gal Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/RedGalBase.lean

import Mathlib
import Definitions.hex_80.hex_8c.Def_P2M_SchFnPtTw_f300f6c82fe8
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison
namespace SH
open B PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l)
section
variable {k₁ k₂ k₃ k₄ : Type} [CommRing k₁] [CommRing k₂] [CommRing k₃] [CommRing k₄] {κ₁ : O →+* k₁} {κ₂ : O →+* k₂} {κ₃ : O →+* k₃}
  {κ₄ : O →+* k₄}
end
def redM (k : Bool) (n : ℕ) : Mor (Lc F κ k (n + 1)) (Lc F κ k n) ((base l).red n.le_succ) :=
  B.crMor (F := F) (F' := F) (b := bs l k (n + 1)) (b' := bs l k n) (ht := rfl) (ht' := rfl) ((base l).red n.le_succ) rfl
    (dd_red k _ n.le_succ) (basePt F _ (red_κb κ k n.le_succ)) fun _ _ _ => rfl
def galM (σ : Gal(PadicAlgCl l/K)) (hσ : ∀ x, galOC σ (κ x) = κ x) (k : Bool) (n : ℕ) : Mor (Lc F κ k n) (Lc F κ k n) (galBase σ n) :=
  B.crMor (F := F) (F' := F) (b := bs l k n) (b' := bs l k n) (ht := rfl) (ht' := rfl) (galBase σ n) rfl (dd_gal k σ n)
    (basePt F _ (gal_κb κ σ hσ k n)) fun _ _ _ => rfl
def phiM (n : ℕ) : Mor (Lc F κ true n) (Lc F κ true n) ((base l).phi n) :=
  B.crMor (F := F) (F' := F) (b := bs l true n) (b' := bs l true n) (ht := rfl) (ht' := rfl) ((base l).phi n) rfl
    ((base l).dpP_phi n) (phiPt F κ n) fun _ y r => ((congrArg y.1.1 (phi_mk (base l) n r)).trans (map_pow y.1.1 _ l)).symm
variable {F} {F' : Fn O}
def pullM (u : Fn.Map F F') (k : Bool) (n : ℕ) : Mor (Lc F' κ k n) (Lc F κ k n) (RingHom.id _) :=
  B.crMor (F := F') (F' := F) (b := bs l k n) (b' := bs l k n) (ht := rfl) (ht' := rfl) (RingHom.id _) rfl
    (DPMorphism.id _).isDPMorphism (u.ptK _) fun _ _ _ => rfl
end SH
end CrystallineSemistableComparison


