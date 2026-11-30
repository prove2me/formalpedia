-- Prove2me | solution 1 for GlobalTheory.Growth.exists_computes_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:30:25.929682+00:00
-- url     : https://prove2.me/submissions/45bce70e-85b4-4952-88aa-6076b1e95bbb

import Mathlib
import Definitions.hex_f2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepresentsOfComputes
import Definitions.hex_71.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetMemSpanAdjugate
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfMemProKer
import Definitions.hex_fc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokEquivOfExact
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfPowMul
import Definitions.hex_99.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfToLamMem
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevInductionGrowBoundOfPresentation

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
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet
open GlobalTheory GlobalTheory.Growth
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {bkP : BKPh X}
  {i : X.Tw}
namespace GlobalTheory.Growth
theorem _root_.solution {s : X.Sig i} {M : ℕ} {ι : Type} {d : ι → (GE N →* Multiplicative (ZMod (X.l i ^ M)))}
    {Q : Finset (PlE D.host)} {a : ℕ} {Φ : Matrix (Fin a) (Fin a) (abelian₂ X i M ι)} (hΦ : Computes bkP i s M d Q Φ) :
    ∃ (a : ℕ) (Φ : Matrix (Fin a) (Fin a) (abelian₂ X i M ι)), a ≠ 0 ∧ Computes bkP i s M d Q Φ := by
  by_cases ha : a = 0
  swap
  · exact ⟨a, Φ, ha, hΦ⟩
  subst ha
  obtain ⟨e, he⟩ := hΦ
  have hs : ∀ (B : Type) [AddCommGroup B] [Module (abelian₂ X i M ι) B],
      Subsingleton ↥(LinearMap.ker (matAct (M := B) (1 : Matrix (Fin 1) (Fin 1) (abelian₂ X i M ι)))) := fun B _ _ => by
    rw [matAct_one, Submodule.subsingleton_iff_eq_bot]
    exact LinearMap.ker_id
  refine ⟨1, 1, one_ne_zero, fun B _ _ _ _ hB => (haveI := hs B; LinearEquiv.ofSubsingleton _ _).trans (e B hB), ?_⟩
  intro B B' _ _ _ _ _ _ _ _ hB hB' f x x' z z' _ hz hx
  exact he B B' hB hB' f _ _ z z' (fun c => c.elim0) hz hx
end GlobalTheory.Growth
