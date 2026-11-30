-- Prove2me | solution 1 for GlobalTheory.Cusp.IsoFlag.unip_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:20:30.08084+00:00
-- url     : https://prove2.me/submissions/527702ec-c23c-41a5-bb7f-5f8873715137

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
open GlobalTheory.Cusp.IsoFlag
variable {V : HSpace E} (𝔉 : IsoFlag V)
variable (hc : CMData F E) (R : Type) [CommRing R] [Algebra F R]
variable {𝔉 hc R} {g : HA R hc.sig V.gram}
variable (𝔉 hc R)
variable {W : Submodule E V.V} (hW : IsIsotropic V W)
namespace GlobalTheory.Cusp.IsoFlag
theorem _root_.solution : (single hW).unip hc R = unipRad hc V R W :=
  Subgroup.ext fun g => mem_unip.trans (and_congr (Fin.forall_fin_one.trans ((mem_trivOn_iff_maps bot_le).trans
    (forall₂_congr fun y _ => by rw [extSub_bot, Submodule.mem_bot, sub_eq_zero]))) (mem_trivOn_iff_maps hW.2))
end GlobalTheory.Cusp.IsoFlag
