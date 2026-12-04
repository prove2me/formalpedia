-- Prove2me | solution 1 for UpperTheory.V.Loc.Thick.smulC_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:04:00.982749+00:00
-- url     : https://prove2.me/submissions/6360fe90-441c-441e-a2a9-9314cec0ba12

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg
import Definitions.hex_49.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrIff
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_fe.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformPer
import Theorems.hex_77.hex_f4.Thm_UpperTheory_V_Loc_Thick_mem_Dcr
import Theorems.hex_ee.hex_8c.Thm_UpperTheory_V_Loc_Thick_actC_smulC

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
theorem _root_.solution (L : FinExt l) (ρ : Representation A ↥(GK L) V) (c : A ⊗[ℚ_[l]] ↥(K0 L))
    {y : V ⊗[ℚ_[l]] Bcr l} (hy : y ∈ Dcr (GK L).subtype ρ) : smulC V L c y ∈ Dcr (GK L).subtype ρ := by
  rw [mem_Dcr] at hy ⊢
  intro g
  rw [actC_smulC _ _ _ _ (Or.inl g.2), hy]
end UpperTheory.V.Loc.Thick
