-- Prove2me | Definitions.hex_00.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGenerated
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGenerated
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:29:12.119245+00:00
-- url     : https://prove2.me/theorems/005eb2e7-6414-4eec-ad78-9b45807af952
-- title:
--   Tate Twist Sections Locally Generated
-- statement:
--   Definitions and structural lemmas for Tate Twist Sections Locally Generated, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistSectionsLocallyGenerated.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCover
import Definitions.hex_43.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLift
import Definitions.hex_23.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistModuleFreeAndGeneratorSummand
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
noncomputable section
namespace GlobalTheory.TwSec
abbrev twP (q : ℕ) (i : ℤ) : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} (ZMod q)) := Scheme.Γ ⋙ twF q i
abbrev fsec (q : ℕ) (i : ℤ) {U : Scheme.{0}} (f : Prim q Γ(U, ⊤) →₀ ULift.{1} (ZMod q)) : Sec (tw q i) U :=
  ofRings.sec (twF q i) U (Submodule.Quotient.mk f)
theorem ulift_smul {q : ℕ} [NeZero q] {M : Type*} [AddCommGroup M] [Module (ULift.{1} (ZMod q)) M] (r : ZMod q) (m : M) :
    (ULift.up r : ULift.{1} (ZMod q)) • m = r.val • m := by
  have h : (ULift.up r : ULift.{1} (ZMod q)) = ((r.val : ℕ) : ULift.{1} (ZMod q)) := by
    ext; rw [ULift.down_natCast, ZMod.natCast_zmod_val]
  rw [h, Nat.cast_smul_eq_nsmul]
end GlobalTheory.TwSec
end
noncomputable section
namespace GlobalTheory.TwSec
end GlobalTheory.TwSec
end
noncomputable section
namespace GlobalTheory.TwSec
def liftU {q : ℕ} [NeZero q] (i : ℤ) (M : Shv (ZMod q)) (U : Scheme.{0}) (e : Prim q Γ(U, ⊤) → Sec M U)
    (hr : ∀ (ζ ξ : Prim q Γ(U, ⊤)) (a : (ZMod q)ˣ), ξ.1 = ζ.1 ^ (a : ZMod q).val →
      e ξ = ((a ^ i : (ZMod q)ˣ) : ZMod q).val • e ζ) :
    ((Prim q Γ(U, ⊤) →₀ ULift.{1} (ZMod q)) ⧸ twRel q i Γ(U, ⊤)) →ₗ[ULift.{1} (ZMod q)] Sec M U :=
  (twRel q i Γ(U, ⊤)).liftQ (Finsupp.linearCombination _ e) (by
    refine Submodule.span_le.2 ?_
    rintro x ⟨ζ, ξ, a, h, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single, one_smul]
    rw [hr ζ ξ a h, ulift_smul, sub_self])
end GlobalTheory.TwSec
namespace GlobalTheory.EtC
end GlobalTheory.EtC
end


