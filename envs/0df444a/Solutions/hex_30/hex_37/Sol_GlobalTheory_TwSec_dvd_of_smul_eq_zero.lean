-- Prove2me | solution 1 for GlobalTheory.TwSec.dvd_of_smul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:33:52.880133+00:00
-- url     : https://prove2.me/submissions/c3cf46e7-8001-4a29-b96d-4f40da6c41c7

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCover
import Definitions.hex_43.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLift
import Definitions.hex_23.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistModuleFreeAndGeneratorSummand
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_00.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGenerated
import Theorems.hex_ee.hex_43.Thm_GlobalTheory_TwSec_fsec_nsmul
import Theorems.hex_1d.hex_5c.Thm_GlobalTheory_EtC_loc_iff_etale_affine_points
import Theorems.hex_a2.hex_ef.Thm_GlobalTheory_EtC_toSheafify_loc_bij_lift
import Theorems.hex_f7.hex_bf.Thm_GlobalTheory_TwFree_twist_free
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
open GlobalTheory GlobalTheory.TwSec
namespace GlobalTheory.TwSec
theorem _root_.solution {q : ℕ} [NeZero q] (i : ℤ) (U : Scheme.{0}) [Nonempty U] (ζ : Prim q Γ(U, ⊤)) (c : ℕ)
    (h : c • twGen i ζ = 0) : q ∣ c := by
  have h0 : fsec q i (c • Finsupp.single ζ 1) = 0 := by
    rw [fsec_nsmul]
    exact h
  have hl := (GlobalTheory.EtC.toSheafify_loc_bij_lift (ZMod q) (twP q i)).2.1 U _ h0
  rw [GlobalTheory.EtC.loc_iff_etale_affine_points] at hl
  · obtain ⟨x⟩ := ‹Nonempty U›
    obtain ⟨V, g, -, -, ⟨v, -⟩, hg⟩ := hl x
    haveI : Nontrivial Γ(V, ⊤) := @Scheme.component_nontrivial V ⊤ ⟨⟨v, trivial⟩⟩
    obtain ⟨φ, hφ⟩ := (GlobalTheory.TwFree.twist_free q i Γ(V, ⊤)).2 (ζ.map g.appTop.hom)
    have hg' : c • (Submodule.Quotient.mk (Finsupp.single (ζ.map g.appTop.hom) 1) :
        (Prim q Γ(V, ⊤) →₀ ULift.{1} (ZMod q)) ⧸ twRel q i Γ(V, ⊤)) = 0 := by
      refine Eq.trans ?_ hg
      show _ = Submodule.Quotient.mk (Finsupp.mapDomain (Prim.map g.appTop.hom) (c • Finsupp.single ζ 1))
      rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single, Submodule.Quotient.mk_smul]
    have h1 := congrArg φ hg'
    rw [map_nsmul, hφ, map_zero] at h1
    have h2 := congrArg ULift.down h1
    rw [← ZMod.natCast_eq_zero_iff]
    simpa using h2
  · intro V W g k hk
    have h3 := congrArg ((twP q i).map k.op).hom hk
    rw [map_zero] at h3
    refine Eq.trans ?_ h3
    rw [op_comp, Functor.map_comp]
    rfl
end GlobalTheory.TwSec
