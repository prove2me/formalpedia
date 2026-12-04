-- Prove2me | solution 1 for GlobalTheory.HerrNatural.clNat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:05:33.054897+00:00
-- url     : https://prove2.me/submissions/7a4eb841-3a7d-4b18-bfda-692bbbcdc8f8

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_f1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HausdorffOfModuleTopologyFiniteDimensional
import Theorems.hex_5f.hex_6a.Thm_GlobalTheory_HerrNatural_hausdorff_of_module_topology_finite_dimensional
import Theorems.hex_6b.hex_11.Thm_GlobalTheory_HerrNatural_clNat_of_tie
import Theorems.hex_b9.hex_14.Thm_GlobalTheory_HerrNatural_ol_rw_injective
import Theorems.hex_5e.hex_66.Thm_GlobalTheory_HerrNatural_exists_lift_dense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HerrNatural
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
set_option maxHeartbeats 1000000
namespace GlobalTheory.HerrNatural
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), adm9 D HW F →
    ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL),
    let S := sit D.loc HW l (D.locA l) K s LL h
    let _E : S.Comparison₂ := ((F l).E K s LL h).tie
    S.W.ClNat := by
  intro D HW F h9 l _ K s LL h S E
  obtain ⟨γ, hγ, hd⟩ := exists_lift_dense (D.loc l) K s LL h (D.locA l).actC
    ⟨(D.locA l).actC_ext, (D.locA l).actC_norm⟩ ((HW l).W K s LL h) ((HW l).W_s K s LL h)
  change ((HW l).W K s LL h).ClNat
  refine clNat_of_tie ((F l).E K s LL h).tie (ol_rw_injective LL)
    (fun T => hausdorff_of_module_topology_finite_dimensional ↥LL.1 T.V) (fun T x => ?_) γ hγ hd
  obtain ⟨b, -, hb⟩ := ((h9 l K s LL h).1 T).1 x trivial
  exact ⟨b, hb⟩
end GlobalTheory.HerrNatural
