-- Prove2me | solution 1 for GlobalTheory.MarkCoset.half_marked
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:38:35.709577+00:00
-- url     : https://prove2.me/submissions/e0f8c830-3e39-49ff-b78e-3f44d6f1956f

import Mathlib
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_MarkSpec
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_60.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ComponentWModel
import Definitions.hex_2a.hex_85.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormLaws
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_9a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsPeriodCompIsometry
import Definitions.hex_9c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingSecond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct Topology
open GlobalTheory.RecDict
open GlobalTheory GlobalTheory.MarkCoset
open scoped Matrix nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.MarkCoset
theorem _root_.solution {R A B : Type} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (I : Ideal R) (t : A →ₗ[R] B) (N N' : ℕ) (hN : N ∣ N') (ht : ∀ b, ∃ a e, b = t a + N' • e) :
    ∀ b ∈ I • (⊤ : Submodule R B), ∃ a ∈ I • (⊤ : Submodule R A), ∃ e, b = t a + N • e := by
  intro b hb
  obtain ⟨c, rfl⟩ := hN
  refine Submodule.smul_induction_on hb (fun m hm b _ => ?_) (fun x y hx hy => ?_)
  · obtain ⟨a, e, rfl⟩ := ht b
    refine ⟨m • a, Submodule.smul_mem_smul hm trivial, m • c • e, ?_⟩
    rw [smul_add, map_smul, mul_smul, smul_comm m N]
  · obtain ⟨a, ha, e, rfl⟩ := hx
    obtain ⟨a', ha', e', rfl⟩ := hy
    exact ⟨a + a', add_mem ha ha', e + e', by rw [map_add, smul_add]; abel⟩
end GlobalTheory.MarkCoset
