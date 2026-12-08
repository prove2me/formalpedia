-- Prove2me | solution 1 for GlobalTheory.Published.SiegelSectionIwasawa.mem_span_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T02:45:05.781154+00:00
-- url     : https://prove2.me/submissions/fa010d18-a95f-43cb-bebc-9c561b1323fd

import Mathlib
import Definitions.hex_bb.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinResidue_55541319c20c5c51
import Definitions.hex_fd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDecompositionWittIsotropicStabilize
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionAdeleRealComponentsCmType
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsParamFunOne
import Definitions.hex_13.hex_27.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SphericalSectionOfMemCompact
import Definitions.hex_71.hex_d2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelSectionLeviMulEqAbsDetPow_457a9cbf5f122710
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_0c.hex_ee.Thm_GlobalTheory_DualFamily_span_eq_top
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical ComplexOrder
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RegSch
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SiegelSectionIwasawa
variable {D : D7}
variable {V V₀ : HSp D} {r : ℕ} (d : HypDec V V₀ r)
variable {L₀ : Submodule (𝓞 D.host.E) (Fin V₀.rank → D.host.E)}
namespace GlobalTheory.Published.SiegelSectionIwasawa
theorem _root_.solution {a b : ℕ} (A : Matrix (Fin a) (Fin b) D.host.E) {M : Submodule (𝓞 D.host.E) (Fin b → D.host.E)}
    {L : Submodule (𝓞 D.host.E) (Fin a → D.host.E)} (hM : Submodule.IsLattice D.host.E M) (h : ∀ x ∈ M, A *ᵥ x ∈ L)
    (x : Fin b → D.host.E) : A *ᵥ x ∈ Submodule.span D.host.E (L : Set (Fin a → D.host.E)) := by
  have : Submodule.span D.host.E (M : Set (Fin b → D.host.E)) ≤
      (Submodule.span D.host.E (L : Set (Fin a → D.host.E))).comap A.mulVecLin :=
    Submodule.span_le.2 fun x hx => Submodule.subset_span (h x hx)
  exact this (hM.span_eq_top ▸ Submodule.mem_top)
end GlobalTheory.Published.SiegelSectionIwasawa
