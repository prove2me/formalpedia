-- Prove2me | Definitions.hex_4c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGAtAllPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGAtAllPlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T21:52:35.099088+00:00
-- url     : https://prove2.me/theorems/4ca957b3-1f22-5605-b43f-376302facf02
-- title:
--   Exists GAt All Places
-- statement:
--   Definitions and structural lemmas for Exists GAt All Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsGAtAllPlaces.lean

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_11.hex_08.Thm_GlobalTheory_BesselChar_mt_one
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ec.hex_d7.Thm_GlobalTheory_Mem_AnisoQuotient_mt_mul
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_d7.hex_68.Thm_GlobalTheory_RatSubst_mt_mul
import Theorems.hex_98.hex_5f.Thm_GlobalTheory_RatSubst_mt_one
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_b9.hex_00.Thm_GlobalTheory_SplitPlace_mt_mul
import Theorems.hex_d5.hex_7e.Thm_GlobalTheory_SplitPlace_mt_one
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_WeilVacMove_mt_mul
import Theorems.hex_3e.hex_f0.Thm_GlobalTheory_WeilVacMove_mt_one
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.mt_one


set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SeeSaw ValuativeRel GlobalTheory.LocMod
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LocMod.SevPl
open GlobalTheory.IdemSupport
def locHom {D : D7} {k : Type} [Field k] (π : Formalism.L2.Theta.AE D →+* k) (V : HSp D) :
    GA D V →* Matrix (Fin V.rank) (Fin V.rank) k where
  toFun g := (mt V g).map π
  map_one' := by rw [GlobalTheory.IdemSupport.mt_one]; exact Matrix.map_one π π.map_zero π.map_one
  map_mul' g h := by rw [GlobalTheory.IdemSupport.mt_mul, Matrix.map_mul]
end GlobalTheory.LocMod.SevPl
end


