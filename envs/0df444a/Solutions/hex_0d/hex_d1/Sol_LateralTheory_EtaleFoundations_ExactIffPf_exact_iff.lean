-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.ExactIffPf.exact_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:58:52.718013+00:00
-- url     : https://prove2.me/submissions/92fd7525-3759-4322-96a1-72c14b2e0e94

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_3a.hex_d2.Def_Development_EtaleCohomology_TateTwists_EtaleSheafShortComplexExactIffLocallyLifts
import Definitions.hex_28.hex_6d.Def_Development_EtaleCohomology_TateTwists_EtaleSheafShortComplexExactIffLocalLiftsHolds
import Theorems.hex_50.hex_9f.Thm_LateralTheory_EtaleFoundations_ExactIffPf_inj_of_mono
import Theorems.hex_d0.hex_aa.Thm_LateralTheory_EtaleFoundations_ExactIffPf_ker_sec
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
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.ExactIffPf
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.ExactIffPf
theorem _root_.solution (S : ShortComplex (Shv R)) : S.Exact ↔ ∀ U (b : Sec S.X₂ U), Sec.map S.g b = 0 →
    Loc U fun V g => ∃ a : Sec S.X₁ V, Sec.map S.f a = Sec.res g b := by
  rw [S.exact_iff_epi_kernel_lift, ← Sheaf.isLocallySurjective_iff_epi' (φ := kernel.lift S.g S.f S.zero)]
  set φ := kernel.lift S.g S.f S.zero with hφ
  have hfac : ∀ V (a : Sec S.X₁ V), Sec.map (kernel.ι S.g) (Sec.map φ a) = Sec.map S.f a := by
    intro V a
    show ((φ ≫ kernel.ι S.g).hom.app (op V)).hom a = _
    rw [hφ, kernel.lift_ι]
  have hnat : ∀ {V U : Scheme.{0}} (g : V ⟶ U) (k : Sec (kernel S.g) U),
      Sec.map (kernel.ι S.g) (Sec.res g k) = Sec.res g (Sec.map (kernel.ι S.g) k) := by
    intro V U g k
    have := congrArg (fun m => m.hom k) ((kernel.ι S.g).hom.naturality g.op)
    simp [Sec.map, Sec.res] at this ⊢
  constructor
  · intro h U b hb
    obtain ⟨k, rfl⟩ := ker_sec S.g U b hb
    refine ⟨_, Presheaf.imageSieve_mem Scheme.etaleTopology.{0} φ.hom k, ?_⟩
    rintro V g ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [← hfac]
    rw [show Sec.map φ t = Sec.res g k from ht, hnat]
  · intro h
    constructor
    intro U k
    obtain ⟨T, hT, hTk⟩ := h U (Sec.map (kernel.ι S.g) k) (by
      show ((kernel.ι S.g ≫ S.g).hom.app (op U)).hom k = 0
      rw [kernel.condition]; rfl)
    refine Scheme.etaleTopology.superset_covering ?_ hT
    intro V g hg
    obtain ⟨a, ha⟩ := hTk V g hg
    refine ⟨a, ?_⟩
    apply inj_of_mono (kernel.ι S.g) V
    change Sec.map (kernel.ι S.g) (Sec.map φ a) = Sec.map (kernel.ι S.g) (Sec.res g k)
    rw [hfac, hnat, ha]
end LateralTheory.EtaleFoundations.ExactIffPf
