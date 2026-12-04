-- Prove2me | solution 1 for GlobalTheory.RowGood.exists_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:28:49.099788+00:00
-- url     : https://prove2.me/submissions/10159516-53ce-4d47-ae62-3f792a388653

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLiftAt
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Definitions.hex_9a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorEqGoodIdempotentTypePlaces
import Theorems.hex_f9.hex_52.Thm_GlobalTheory_RowGood_pi_induction
import Theorems.hex_d9.hex_4f.Thm_GlobalTheory_GLp_Model_red_surjective
import Theorems.hex_a6.hex_be.Thm_GlobalTheory_GLp_red_surjective
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_4c.hex_f2.Thm_GlobalTheory_SplitLift_exists_trivOutside_loc_eq
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.TypeRec GlobalTheory.TypeVec
attribute [local instance] GlobalTheory.TypeRec.factG Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.RowGood
open scoped Classical
namespace GlobalTheory.RowGood
theorem _root_.solution {D : D7} {s : ∀ k : Fin 2, D.nd.PlG k → SplitPlace D.host.E}
    {j : ∀ k v, ℚ_[D.host.g k] ≃+* (s k v).v.adicCompletion (maximalRealSubfield D.host.E)}
    {A : Type} [AddCommGroup A] [Module ℂ A] (ρA : GAf D.host.E D.R.r →* Module.End ℂ A)
    (ρ : Representation ℂ (G0g D.nd) (KFix D s j ρA))
    (hρ : ∀ k v y x, IsLiftAt (s k v) (j k v) y x → ∀ z,
      ((ρ (GlobalTheory.GoodTypes.facHom D k v (GlobalTheory.GLp.red (D.host.g k) D.R.r y)) z : KFix D s j ρA) : A) = ρA x z)
    (q : G0g D.nd → GAf D.host.E D.R.r → Prop) (q1 : q 1 1) (qm : ∀ a x b y, q a x → q b y → q (a * b) (x * y))
    (ql : ∀ k v y x, IsLiftAt (s k v) (j k v) y x → q (GlobalTheory.GoodTypes.facHom D k v (GlobalTheory.GLp.red (D.host.g k) D.R.r y)) x)
    (a : G0g D.nd) : ∃ x, q a x ∧ ∀ z, ((ρ a z : KFix D s j ρA) : A) = ρA x z := by
  refine pi_induction (fun a : G0g D.nd => ∃ x, q a x ∧ ∀ z, ((ρ a z : KFix D s j ρA) : A) = ρA x z) ?_ ?_ ?_ a
  · exact ⟨1, q1, fun z => by rw [map_one, map_one]; rfl⟩
  · rintro a b ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
    exact ⟨x * y, qm _ _ _ _ hx hy, fun z => by rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hx', hy']⟩
  · rintro ⟨k, v⟩ h
    obtain ⟨y, rfl⟩ := GlobalTheory.GLp.Model.red_surjective (g := D.host.g k) D.R.r h
    obtain ⟨x, hx⟩ : ∃ x, IsLiftAt (s k v) (j k v) y x := GlobalTheory.SplitLift.exists_trivOutside_loc_eq D.R.r (s k v) _
    exact ⟨x, ql k v y x hx, hρ k v y x hx⟩
end GlobalTheory.RowGood
