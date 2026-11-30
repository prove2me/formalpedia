-- Prove2me | solution 1 for GlobalTheory.SelAssemble.selF_obs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:09:25.968254+00:00
-- url     : https://prove2.me/submissions/b85efc16-3a7b-4398-9e63-679f038127b4

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerIffSelmerMatrixAtPrimes
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_33.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteOfFinite
import Definitions.hex_b6.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerTheoremOfLocalComponents
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelAssemble
open CategoryTheory
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {bkP : BKPh X}
  {i : X.Tw} {s : X.Sig i} {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra (X.O0 i) Λ] {κ : GE N →* Λˣ}
  {Q : Finset (PlE D.host)} (hM : SelMaps bkP i s κ Q)
namespace GlobalTheory.SelAssemble
theorem _root_.solution (h : SelObs bkP i s κ Q) (K B B'' : ModuleCat.{0} Λ) (hK : IsSimpleModule Λ K) (hB : Tors Λ B)
    (f : K ⟶ B) (g : B ⟶ B'') (hf : Function.Injective f.hom) (hfg : Function.Exact f.hom g.hom)
    (hg : Function.Surjective g.hom) :
    Finite ((selF hM).obj K) ∧ Finite ((selF hM).obj B'' ⧸ LinearMap.range ((selF hM).map g).hom) ∧
      Nat.card ((selF hM).obj B'' ⧸ LinearMap.range ((selF hM).map g).hom) ≤ Nat.card ((selF hM).obj K) := by
  have h1 := h (Dsc K) (Dsc B) (Dsc B'') (show IsSimpleModule Λ (Dsc K) from hK) (show Tors Λ (Dsc B) from hB)
    (dscMap f.hom) (dscMap g.hom) hf hfg hg
  have e : ((selOn bkP i (Tgl i s) κ (Dsc B) Q).map (h1Map (Tgl i s) κ (dscMap g.hom))).comap
      (selOn bkP i (Tgl i s) κ (Dsc B'') Q).subtype = LinearMap.range (selMap hM (dscMap g.hom)) := by
    ext y
    constructor
    · rintro ⟨x, hx, e⟩
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩
    · rintro ⟨x, e⟩
      exact ⟨x.1, x.2, congrArg Subtype.val e⟩
  rw [e] at h1
  exact h1
end GlobalTheory.SelAssemble
