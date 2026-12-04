-- Prove2me | solution 1 for UpperTheory.V.Loc.Thick.smulD_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:57:57.245388+00:00
-- url     : https://prove2.me/submissions/5ec33d26-2dea-4ccd-9603-b78aed91acde

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg
import Definitions.hex_49.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrIff
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_fe.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformPer
import Theorems.hex_e4.hex_02.Thm_UpperTheory_V_Loc_Thick_mem_Ddr
import Theorems.hex_ab.hex_80.Thm_GlobalTheory_DRFil_act_sm
import Theorems.hex_a8.hex_3e.Thm_UpperTheory_V_Loc_Thick_act_sm
import Theorems.hex_1f.hex_f0.Thm_UpperTheory_V_Loc_Thick_sm_mem_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module UpperTheory.V.Loc
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick
variable {l : ℕ} [Fact l.Prime]
variable {G A V : Type} [Group G] [CommRing A] [Algebra ℚ_[l] A] [AddCommGroup V] [Module A V] [Module ℚ_[l] V]
  [IsScalarTower ℚ_[l] A V]
namespace UpperTheory.V.Loc.Thick
theorem _root_.solution (K : FinExt l) (ρ : Representation A ↥(GK K) V) (c : A ⊗[ℚ_[l]] ↥K.1) (a : ℤ)
    {y : V ⊗[ℚ_[l]] Bdr l} (hy : y ∈ FilD (GK K).subtype ρ a) : smulD V K c y ∈ FilD (GK K).subtype ρ a := by
  refine ⟨(mem_Ddr _ _ _).2 fun g => ?_, sm_mem_range _ (fun k b hb => ?_) c hy.2⟩
  · refine (act_sm (ρ g) _ (fun k b => ?_) c y).trans (congrArg _ ((mem_Ddr _ _ _).1 hy.1 g))
    exact ((PP l).PD_actdR K g _).symm.trans
      ((map_smul (((PP l).PD K).actdR g) k b).trans (congrArg _ ((PP l).PD_actdR K g _)))
  · have e : ∀ b, b ∈ ((PP l).PD (botExt l)).Fil a ↔ b ∈ ((PP l).PD K).Fil a :=
      Set.ext_iff.1 ((PP l).PD_Fil _ _ a)
    exact (e _).2 (Submodule.smul_mem _ k ((e _).1 hb))
end UpperTheory.V.Loc.Thick
