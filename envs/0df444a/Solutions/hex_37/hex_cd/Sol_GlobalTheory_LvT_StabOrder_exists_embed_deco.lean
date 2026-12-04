-- Prove2me | solution 1 for GlobalTheory.LvT.StabOrder.exists_embed_deco
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:21:25.903421+00:00
-- url     : https://prove2.me/submissions/6394a10a-ca10-455d-883e-0237e530ae72

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_4b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdCardStabilizerForm
import Theorems.hex_d0.hex_27.Thm_Formalism_L2_Col_GSD_stab_inj
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_FramedForms_incl_injective
import Theorems.hex_8a.hex_44.Thm_GlobalTheory_FramedForms_stab_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.StabOrder
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2
variable {F : Fields} {Pr : Primes F} {R : Ranks} {W : Wts F Pr.Word R} {a : ℝ}
variable {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 F.E))}
namespace GlobalTheory.LvT.StabOrder
theorem _root_.solution (Λ : LevFam F.E F.K n SG) (Θ : LevQFam F.E F.K n Q) (p : DecoF F.E n ST SG Q)
    {G : Type} [Group G] (j : G →* FrmG Λ Θ) (hj : Function.Injective j) (hfix : ∀ g, j g • p = p) :
    ∃ φ : G →* MulAction.stabilizer (UF F.E n × GLG F.E n SG) p.deco, Function.Injective φ :=
  ⟨{ toFun := fun g => ⟨((j g).1, ((j g).2.1 : GLG F.E n SG)), congrArg DecoF.deco (hfix g)⟩
     map_one' := Subtype.ext (by
       show (((j 1).1, ((j 1).2.1 : GLG F.E n SG)) : UF F.E n × GLG F.E n SG) = 1
       rw [map_one]; rfl)
     map_mul' := fun x y => Subtype.ext (by
       show (((j (x * y)).1, ((j (x * y)).2.1 : GLG F.E n SG)) : UF F.E n × GLG F.E n SG) = _
       rw [map_mul]; rfl) }, fun x y h => by
    have h1 : (((j x).1, ((j x).2.1 : GLG F.E n SG)) : UF F.E n × GLG F.E n SG) = ((j y).1, ((j y).2.1 : GLG F.E n SG)) :=
      congrArg Subtype.val h
    exact hj (FramedForms.incl_injective Λ Θ
      (FramedForms.stab_inj p (hfix x) (hfix y) (Prod.mk.inj h1).1 (Prod.mk.inj h1).2))⟩
end GlobalTheory.LvT.StabOrder
