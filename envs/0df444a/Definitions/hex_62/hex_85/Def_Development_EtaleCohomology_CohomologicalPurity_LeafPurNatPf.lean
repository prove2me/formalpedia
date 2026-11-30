-- Prove2me | Definitions.hex_62.hex_85.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurNatPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafPurNatPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:35:47.338541+00:00
-- url     : https://prove2.me/theorems/6285a7e8-b178-55ce-b3a5-d30345e6122f
-- title:
--   Leaf Pur Nat Pf
-- statement:
--   Definitions and structural lemmas for Leaf Pur Nat Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurNatPf.lean

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
namespace LateralTheory.CohomologicalPurity
namespace PurNatPf
open PurPf
def purOf {d : ℕ} {P : SP d} (t : Tube P) (q : ℕ) [NeZero q] (hq : IsUnit (q : Γ(P.X, ⊤))) (n i : ℤ)
    (x : Ht q (sch.obj P.Z) n i) : Hs q (opn P.U) (n + 2 * d) (i + d) :=
  (AddEquiv.ofBijective _ ((t.ok q hq).2.2.1 (n + 2 * d) (i + d))).symm
    (Hs.act q (P := abv P.U t.π) ((AddEquiv.ofBijective _ ((t.ok q hq).1 i n)).symm
      (pull _ (pullback.snd t.π (sch.map P.ι)) (tw q i) n x)) (Hs.pull q (abvMap P.U t.π) _ _ (fcl d q P)))
theorem unit_of {d : ℕ} {P' P : SP d} (φ : P'.Hom P) (q : ℕ) (hq : IsUnit (q : Γ(P.X, ⊤))) :
    IsUnit (q : Γ(P'.X, ⊤)) := by
  have := hq.map φ.f.appTop.hom
  simpa using this
def idHom {d : ℕ} (P : SP d) : P.Hom P where
  f := 𝟙 _
  g := 𝟙 _
  cart := by
    first
      | exact IsPullback.of_vert_isIso ⟨by simp⟩
      | exact IsPullback.of_horiz_isIso ⟨by simp⟩
  le := fun x hx => hx
end PurNatPf
open PurNatPf PurPf
end LateralTheory.CohomologicalPurity


