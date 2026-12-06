-- Prove2me | solution 2 for GlobalTheory.RootExch.Mirror.fix_of_ExGe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:45:10.128214+00:00
-- url     : https://prove2.me/submissions/3e0ade51-8131-4323-a8c6-961b8cff5eb0

import Mathlib
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Definitions.hex_02.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAdelicVectorDecompositionStatement
import Definitions.hex_00.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBesselExchangeGroupIffRootExchangeStatement
import Definitions.hex_9d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryRootExchangeMirrorIdentity
import Theorems.hex_29.hex_6e.Thm_GlobalTheory_RootExch_Mirror_fix_of_isK
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_BesselCompare_cA_inc
import Theorems.hex_9b.hex_26.Thm_GlobalTheory_BesselCompare_hA_add
import Theorems.hex_80.hex_70.Thm_GlobalTheory_BesselCompare_hA_smul
import Theorems.hex_e3.hex_fb.Thm_GlobalTheory_BesselCompare_hA_smul_right
import Theorems.hex_4b.hex_35.Thm_GlobalTheory_BesselCompare_hA_vec
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_de.hex_39.Thm_GlobalTheory_T_mem_besselExchangeGroup_iff_rootExchange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RootExch GlobalTheory.RootExch.Mirror
open GlobalTheory.BesselCompare (mt_mul mt_one hA_add hA_smul hA_smul_right hA_vec cA_inc hD_swap_zero)
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
namespace GlobalTheory.RootExch.Mirror
theorem _root_.solution (d : BesselDatum A B ι) {ε : AE D} (he : IsSplitIdem D ε) {p : ℕ} {l : Fin (d.ρ + 1)} (h : l.1 < p)
    {g : GA D B} (hg : g ∈ ExGe d ε p) : g ∈ fixGrp B (vecA B (d.aux l)) := by
  refine (Subgroup.closure_le _).2 (Set.iUnion_subset fun i => Set.iUnion_subset fun hi u hu => ?_) hg
  obtain ⟨t, -, ht⟩ := (GlobalTheory.T.mem_besselExchangeGroup_iff_rootExchange D A B ι d ε he i u).1 (Subgroup.subset_closure hu)
  exact fix_of_isK d (fun e => by rw [e] at h; omega) ht
end GlobalTheory.RootExch.Mirror
